"""Source-side dependency paths from installed Rocq declarations."""

from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path

from .native_protocol import MAX_TERM
from .native_protocol import canonical, digest


CLASSIC = "Stdlib.Logic.Classical_Prop.classic"


def read_dependency_graph(log: str) -> dict:
    prefix = "DECLASSICA_NATIVE_DEPENDENCIES "
    rows = [line.removeprefix(prefix) for line in log.splitlines() if line.startswith(prefix)]
    if len(rows) != 1 or len(rows[0]) > MAX_TERM:
        raise ValueError("NATIVE_DEPENDENCY_GRAPH_RECORD")

    def name(s):
        result = bytes.fromhex(s).decode()
        if not result or not result.isprintable():
            raise ValueError("NATIVE_DEPENDENCY_GRAPH_IDENTITY")
        return result

    schema, root, budget_complete, nodes, edges = json.loads(rows[0])
    if schema != "native-dependencies-v1" or type(budget_complete) is not bool:
        raise ValueError("NATIVE_DEPENDENCY_GRAPH_SCHEMA")
    root = name(root)
    decoded = [(name(identity), status) for status, identity in nodes]
    if len({identity for identity, _ in decoded}) != len(decoded):
        raise ValueError("NATIVE_DEPENDENCY_GRAPH_DUPLICATE")
    nodes = dict(decoded)
    if nodes.get(root) is None:
        raise ValueError("NATIVE_DEPENDENCY_GRAPH_ROOT")
    if any(status not in {"opaque", "transparent", "assumption", "inductive",
                          "constructor", "primitive", "section_variable", "unavailable"}
           for status in nodes.values()):
        raise ValueError("NATIVE_DEPENDENCY_GRAPH_SCHEMA")
    if budget_complete and {"unavailable", "primitive", "section_variable"} & set(nodes.values()):
        raise ValueError("NATIVE_DEPENDENCY_GRAPH_INCOMPLETE")
    edges = sorted({(kind, name(src), name(dst)) for kind, src, dst in edges})
    if any(kind not in {"public_type", "body_term"} or src not in nodes
           or (budget_complete and dst not in nodes) for kind, src, dst in edges):
        raise ValueError("NATIVE_DEPENDENCY_GRAPH_EDGE")
    result = {"root": root, "budget_complete": budget_complete, "nodes": nodes, "edges": edges}
    result["classical_paths"] = assumption_paths(result, {CLASSIC})
    result["other_assumption_paths"] = assumption_paths(
        result, {node for node, status in nodes.items() if status == "assumption" and node != CLASSIC})
    return result


def dependency_graph_diagnostics(graph: dict) -> dict:
    """Describe observed graph gaps without treating the partial closure as complete."""
    nodes = graph["nodes"]
    pending = sorted({dst for _, _, dst in graph["edges"] if dst not in nodes})
    unresolved = sorted(name for name, status in nodes.items()
                        if status in {"unavailable", "primitive", "section_variable"})
    return {
        "complete": graph["budget_complete"] and not pending and not unresolved,
        "visited_nodes": len(nodes),
        "pending_nodes": len(pending),
        "pending_sample": pending[:16],
        "unresolved_nodes": unresolved,
        "observed_assumptions": sorted(name for name, status in nodes.items()
                                       if status == "assumption"),
    }


def bind_declaration_evidence(declaration, graph: dict, *, artifact: Path,
                              artifact_key: str, checked_origins: dict[str, str],
                              generation: str, module_loads: list[str],
                              basis_axioms: set[str],
                              expected_root_status: str = "opaque") -> dict:
    """Bind a complete kernel graph to one checked source artifact.

    Module loads and artifact origins remain separate from term edges.
    This record describes evidence; it does not certify a replacement.
    """
    if expected_root_status not in {"opaque", "transparent"}:
        raise ValueError("INCOMPLETE_DEPENDENCY_GRAPH")
    if (graph.get("root") != declaration.canonical
            or not graph.get("budget_complete")
            or graph.get("nodes", {}).get(declaration.canonical) != expected_root_status
            or {"unavailable", "primitive", "section_variable"} & set(graph.get("nodes", {}).values())
            or any(dst not in graph["nodes"] for _, _, dst in graph.get("edges", ()) )):
        raise ValueError("INCOMPLETE_DEPENDENCY_GRAPH")
    artifact = Path(artifact)
    if (not artifact.is_file() or artifact.is_symlink()
            or checked_origins.get(artifact_key) != hashlib.sha256(artifact.read_bytes()).hexdigest()):
        raise ValueError("DEPENDENCY_ARTIFACT_ORIGIN")
    if (not generation or any(not item for item in module_loads)
            or len(set(module_loads)) != len(module_loads)):
        raise ValueError("DEPENDENCY_GENERATION_OR_LOADS")
    assumptions = {name for name, status in graph["nodes"].items()
                   if status == "assumption"}
    classical = graph.get("classical_paths")
    if classical is None:
        classical = assumption_paths(graph, {CLASSIC})
    direct = any(source == declaration.canonical and target == CLASSIC
                 for _, source, target in graph["edges"])
    classification = ("DIRECT_CLASSICAL" if direct else
                      "INHERITED_CLASSICAL" if classical else "NO_CLASSICAL_PATH")
    return {
        "schema": "declassica.declaration-dependencies.v1",
        "canonical": declaration.canonical, "user": declaration.user,
        "public_type_sha256": declaration.public_type.sha256,
        "body_sha256": declaration.body.sha256,
        "universe_context_sha256": digest(canonical(declaration.constraints)),
        "generation": generation,
        "artifact_key": artifact_key, "artifact_sha256": checked_origins[artifact_key],
        "module_loads": sorted(module_loads),
        "type_edges": [edge for edge in graph["edges"] if edge[0] == "public_type"],
        "body_edges": [edge for edge in graph["edges"] if edge[0] == "body_term"],
        "classical_dependency": classification,
        "classical_paths": classical,
        "basis_assumptions": sorted(assumptions & basis_axioms),
        "other_assumptions": sorted(assumptions - basis_axioms - {CLASSIC}),
        "graph_complete": True,
    }


def assumption_paths(graph: dict, endpoints: set[str], *, stop=()) -> list:
    """Return one shortest witness per first edge and endpoint, with edge kinds."""
    root = graph["root"]
    stop = set(stop)
    incoming = defaultdict(list)
    first = []
    for edge in graph["edges"]:
        _, src, dst = edge
        if src in stop or dst in stop:
            continue
        if src == root:
            first.append(edge)
        elif dst != root:
            incoming[dst].append(edge)
    paths = []
    for sink in sorted(endpoints):
        if graph["nodes"].get(sink) != "assumption" or sink in stop:
            continue
        queue = deque([sink])
        next_edge = {sink: None}
        while queue:
            for edge in incoming[queue.popleft()]:
                _, parent, _ = edge
                if parent not in next_edge:
                    next_edge[parent] = edge
                    queue.append(parent)
        for edge in first:
            node = edge[2]
            if node not in next_edge:
                continue
            witness = [edge]
            while next_edge[node] is not None:
                step = next_edge[node]
                witness.append(step)
                node = step[2]
            paths.append(witness)
    return paths


def reconstruction_frontier(declaration, graph: dict | None, assumption_rows: list,
                            verified_sources: dict | None = None) -> dict:
    """Identify typed classical obligations without treating them as proofs.

    Direct references come from the quoted kernel term. The source-side
    assumption audit marks transitive classical dependencies. A bounded graph
    supplies witness paths and declaration kinds, but truncation never turns
    an absent path into an absence of classical dependency.
    """
    if graph is not None and graph.get("root") != declaration.canonical:
        raise ValueError("NATIVE_RECONSTRUCTION_ROOT")
    audited = {name for name, _kind, dependency in assumption_rows
               if dependency == CLASSIC}
    lanes = (("public_type", declaration.public_type),
             ("body_type", declaration.body_type),
             ("body_term", declaration.body))
    obligations = {}
    for lane, term in lanes:
        for ref in sorted(term.references, key=lambda item: (item.canonical, item.kind)):
            if ref.kind != "const" or (ref.canonical != CLASSIC and ref.user not in audited):
                continue
            if ref.canonical == CLASSIC and lane == "public_type":
                kind, target = "PUBLIC_CLASSICAL_REFERENCE", declaration.canonical
            elif ref.canonical == CLASSIC:
                kind, target = "LOCAL_CONSTRUCTIVE_PROOF", declaration.canonical
            else:
                kind, target = "OPAQUE_DEPENDENCY", ref.canonical
            key = kind, target
            if key in obligations:
                obligations[key]["lanes"].append(lane)
                continue
            source = (verified_sources or {}).get(target)
            if not (isinstance(source, dict)
                    and isinstance(source.get("path"), str)
                    and isinstance(source.get("sha256"), str)
                    and len(source["sha256"]) == 64
                    and Path(source["path"]).is_file()
                    and hashlib.sha256(Path(source["path"]).read_bytes()).hexdigest()
                    == source["sha256"]):
                source = None
            obligations[key] = {
                "declaration": target, "kind": kind, "lanes": [lane],
                "direct_reference": ref.canonical,
                "graph_status": graph["nodes"].get(target) if graph else None,
                "verified_source": source,
            }
    obligations = list(obligations.values())
    graph_complete = bool(graph and graph.get("budget_complete"))
    return {
        "schema": "declassica.native-reconstruction-frontier.v1",
        "root": declaration.canonical,
        "graph_complete": graph_complete,
        "observed_classical_paths": graph.get("classical_paths", []) if graph else [],
        "obligations": obligations,
        "frontier_sources_verified": (graph_complete and bool(obligations)
                                      and all(row["kind"] != "PUBLIC_CLASSICAL_REFERENCE"
                                              and row["verified_source"] is not None
                                              for row in obligations)),
    }
