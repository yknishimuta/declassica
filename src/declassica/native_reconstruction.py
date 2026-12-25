"""Bounded, non-authoritative planning for native inter-theorem reconstruction.

These functions describe proof structure and prepare a generated source copy.
They never certify a candidate; Rocq compilation and the native seven gates
remain the authority for any replacement.
"""

from __future__ import annotations

from collections import defaultdict
import hashlib
from pathlib import Path

from .native_materialize import NATIVE_CODEC, NativeDeclaration, replace_proofs
from .native_dependencies import assumption_paths
from .native_protocol import canonical, digest


CLASSIC = "Stdlib.Logic.Classical_Prop.classic"
EXTENSIONALITY = "Stdlib.Sets.Ensembles.Extensionality_Ensembles"


class ReconstructionError(ValueError):
    pass


def verify_actual_declaration(actual: NativeDeclaration,
                              candidate: NativeDeclaration) -> None:
    """Reject any v2 declaration drift after generated-copy compilation."""
    if (actual.user != candidate.user or actual.canonical != candidate.canonical
            or actual.constraints != candidate.constraints):
        raise ReconstructionError("NATIVE_RECONSTRUCTION_ACTUAL_DECLARATION_DRIFT")
    for actual_term, candidate_term in (
            (actual.public_type, candidate.public_type),
            (actual.body_type, candidate.body_type),
            (actual.body, candidate.body)):
        if (actual_term.codec != NATIVE_CODEC or candidate_term.codec != NATIVE_CODEC
                or actual_term.tree != candidate_term.tree):
            raise ReconstructionError("NATIVE_RECONSTRUCTION_ACTUAL_DECLARATION_DRIFT")


def verify_target_dependency_origins(ledger: dict, target_edges: list,
                                     loaded_origins: dict[str, str], *,
                                     expected_edges: list | None = None) -> None:
    """Require every local proof edge to point to the checked target object.

    Source and target generations can share logical names. A name alone
    therefore cannot establish which body the consumer loaded.
    """
    def local_edges(rows):
        return {(row["source"], row["target"], str(row["kind"]))
                for row in rows if row["source"] in ledger and row["target"] in ledger}

    actual = local_edges(target_edges)
    if expected_edges is not None and actual != local_edges(expected_edges):
        raise ReconstructionError("TARGET_DEPENDENCY_EDGE")
    for name, row in ledger.items():
        key = row.get("target_artifact_key")
        if (not isinstance(key, str) or not key.startswith("target/theories/")
                or loaded_origins.get(key) != row.get("target_vo_sha256")):
            raise ReconstructionError("TARGET_DEPENDENCY_ORIGIN")
        dependencies = {target for source, target, _ in actual if source == name}
        recorded = row.get("target_dependency_vo_sha256")
        if not isinstance(recorded, dict) or set(recorded) != dependencies:
            raise ReconstructionError("TARGET_DEPENDENCY_EDGE")
        for target in dependencies:
            if recorded[target] != ledger[target]["target_vo_sha256"]:
                raise ReconstructionError("TARGET_DEPENDENCY_ORIGIN")


def _tree_hash(tree: tuple) -> str:
    return digest(canonical([NATIVE_CODEC, tree]))


def typed_reference_uses(declaration: NativeDeclaration, references: set[str],
                         *, limit: int = 18000) -> list[dict]:
    """Trace quoted occurrences of selected kernel constants with binder origins.

    Binder types are exact quoted trees. Case branch binder types are not in
    the portable case node, and are explicitly marked as unavailable. Kernel
    probes must fill those before a proof rewrite is attempted.
    """
    if declaration.body.codec != NATIVE_CODEC:
        raise ReconstructionError("NATIVE_RECONSTRUCTION_CODEC")
    if not references or any(not isinstance(name, str) or not name for name in references):
        raise ReconstructionError("NATIVE_RECONSTRUCTION_REFERENCES")
    uses = []
    remaining = limit

    def record_use(path, context, apps, cases, proposition, identity, instance, annotation):
        helper = next((frame for frame in reversed(apps)
                       if frame["head"] not in (None, identity)), None)
        motive = cases[-1] if cases else None
        uses.append({
            "path": list(path), "proposition_sha256": _tree_hash(proposition)
            if proposition is not None else None,
            "reference": identity, "universe_instance": instance,
            "helper": helper["head"] if helper else None,
            "argument_index": helper["argument_index"] if helper else None,
            "helper_application_path": helper["path"] if helper else None,
            "binder_context": list(context),
            "case_motive_sha256": motive["motive_sha256"] if motive else None,
            "position": motive["position"] if motive else "ordinary_term",
            "term_role": "type_annotation" if annotation else "proof_term",
        })

    def visit(node, path, context, apps, cases, annotation=False):
        nonlocal remaining
        remaining -= 1
        if remaining < 0:
            raise ReconstructionError("NATIVE_RECONSTRUCTION_BUDGET")
        if not isinstance(node, tuple) or not node or not isinstance(node[0], str):
            raise ReconstructionError("NATIVE_RECONSTRUCTION_NODE")
        tag = node[0]
        if tag == "const" and node[2] in references:
            record_use(path, context, apps, cases, None, node[2], node[3], annotation)
            return
        if tag in {"rel", "prop", "set", "type", "const", "ind", "ctor"}:
            return
        if tag in {"prod", "lambda"}:
            frame = {"kind": tag, "path": list(path), "type_sha256": _tree_hash(node[2]),
                     "type_tree": node[2]}
            visit(node[2], (*path, 2), context, apps, cases, True)
            visit(node[3], (*path, 3), (*context, frame), apps, cases,
                  annotation or tag == "prod")
            return
        if tag == "let":
            frame = {"kind": tag, "path": list(path), "type_sha256": _tree_hash(node[3]),
                     "type_tree": node[3], "value_sha256": _tree_hash(node[2])}
            first_use = len(uses)
            visit(node[2], (*path, 2), context, apps, cases, annotation)
            frame["classical_use_indexes"] = tuple(range(first_use, len(uses)))
            visit(node[3], (*path, 3), context, apps, cases, True)
            visit(node[4], (*path, 4), (*context, frame), apps, cases, annotation)
            return
        if tag == "cast":
            visit(node[2], (*path, 2), context, apps, cases, annotation)
            visit(node[3], (*path, 3), context, apps, cases, True)
            return
        if tag == "app":
            head, arguments = node[1:]
            identity = head[2] if head[0] == "const" else None
            if identity in references:
                record_use(path, context, apps, cases,
                           arguments[0] if len(arguments) == 1 else None,
                           identity, head[3], annotation)
            else:
                visit(head, (*path, 1), context, apps, cases, annotation)
            for i, argument in enumerate(arguments):
                frame = {"head": identity, "argument_index": i, "path": list(path)}
                visit(argument, (*path, 2, i), context, (*apps, frame), cases, annotation)
            return
        if tag == "case":
            motive = _tree_hash(node[8])
            if node[9][0] == "rel" and 0 < node[9][1] <= len(context):
                origin = context[-node[9][1]]
                for index in origin.get("classical_use_indexes", ()):
                    uses[index]["position"] = "let_case_scrutinee"
                    uses[index]["case_motive_sha256"] = motive
            for i, parameter in enumerate(node[5]):
                visit(parameter, (*path, 5, i), context, apps, cases, True)
            pred_context = (*context, *({"kind": "case_predicate", "path": list(path),
                                         "type_sha256": None, "type_tree": None} for _ in node[6]))
            visit(node[8], (*path, 8), pred_context, apps,
                  (*cases, {"motive_sha256": motive, "position": "case_motive"}), True)
            visit(node[9], (*path, 9), context, apps,
                  (*cases, {"motive_sha256": motive, "position": "case_scrutinee"}), annotation)
            for i, row in enumerate(node[10]):
                branch_context = (*context, *({"kind": "case_branch", "path": [*path, 10, i],
                                               "type_sha256": None, "type_tree": None} for _ in row[1]))
                visit(row[2], (*path, 10, i, 2), branch_context, apps,
                      (*cases, {"motive_sha256": motive, "position": "case_branch"}), annotation)
            return
        if tag == "fix":
            visit(node[3], (*path, 3), context, apps, cases, True)
            frame = {"kind": "fix", "path": list(path), "type_sha256": _tree_hash(node[3]),
                     "type_tree": node[3]}
            visit(node[4], (*path, 4), (*context, frame), apps, cases, annotation)
            return
        raise ReconstructionError("NATIVE_RECONSTRUCTION_UNSUPPORTED_NODE")

    visit(declaration.body.tree, (), (), (), ())
    for use in uses:
        cursor = declaration.body.tree
        ancestors = []
        for index in use["path"]:
            if isinstance(cursor, tuple) and cursor and cursor[0] in {
                    "prod", "lambda", "let", "cast", "app", "case", "fix"}:
                ancestors.append(cursor[0])
            cursor = cursor[index]
        barriers = [tag for tag in ancestors if tag in {"prod", "cast", "case", "fix"}]
        if use["position"] == "case_scrutinee" and "case" in barriers:
            barriers.pop(len(barriers) - 1 - barriers[::-1].index("case"))
        use["traversal_barriers"] = barriers
    return uses


def classical_uses(declaration: NativeDeclaration) -> list[dict]:
    """Trace exact v2 direct `classic` uses without inferring missing types."""
    return typed_reference_uses(declaration, {CLASSIC}, limit=120000)


def typed_reconstruction_scopes(declaration: NativeDeclaration, graph: dict,
                                forbidden: set[str], *, node_limit: int = 120000,
                                scope_limit: int = 64) -> dict:
    """Enumerate bounded source-derived proof regions, without claiming a proof.

    An opaque first hop is kept as a dependency obligation.  A region is only
    eligible for reconstruction after Rocq has checked its type in its exact
    telescope; the portable tree alone cannot establish a case branch type.
    """
    if (graph.get("root") != declaration.canonical or not graph.get("budget_complete")
            or {"unavailable", "primitive", "section_variable"}
            & set(graph.get("nodes", {}).values())):
        raise ReconstructionError("INCOMPLETE_DEPENDENCY_GRAPH")
    if not forbidden or forbidden - graph["nodes"].keys() or node_limit < 1 or scope_limit < 1:
        raise ReconstructionError("NATIVE_RECONSTRUCTION_SCOPE_INPUT")
    paths = assumption_paths(graph, forbidden)
    edges = set(map(tuple, graph.get("edges", ())))
    if any(not path or path[0][1] != declaration.canonical
           or path[-1][2] not in forbidden
           or any(tuple(edge) not in edges for edge in path)
           or any(left[2] != right[1] for left, right in zip(path, path[1:]))
           for path in paths):
        raise ReconstructionError("NATIVE_RECONSTRUCTION_SCOPE_PATH")
    direct = {path[0][2] for path in paths if path and path[0][0] == "body_term"
              and path[0][1] == declaration.canonical}
    uses = typed_reference_uses(declaration, direct, limit=node_limit) if direct else []
    if direct != {use["reference"] for use in uses}:
        raise ReconstructionError("NATIVE_RECONSTRUCTION_SCOPE_INCOMPLETE")

    def ancestors(path):
        node = declaration.body.tree
        result = []
        for depth, index in enumerate(path):
            if not isinstance(node, tuple) or not node:
                raise ReconstructionError("NATIVE_RECONSTRUCTION_SCOPE_PATH")
            if node[0] in {"app", "case", "let", "fix", "cast", "lambda"}:
                result.append((tuple(path[:depth]), node[0], _tree_hash(node)))
            node = node[index]
        if isinstance(node, tuple) and node and node[0] in {"app", "case", "let", "fix", "cast", "lambda"}:
            result.append((tuple(path), node[0], _tree_hash(node)))
        return result

    regions = {}
    for site_index, use in enumerate(uses):
        if use["term_role"] != "proof_term":
            continue
        for path, kind, identity in ancestors(use["path"]):
            row = regions.setdefault(path, {"path": list(path), "kind": kind,
                                            "source_tree_sha256": identity,
                                            "site_indexes": [],
                                            "type_status": "KERNEL_PROBE_REQUIRED"})
            row["site_indexes"].append(site_index)
    if any(use["term_role"] == "proof_term" for use in uses):
        root = regions.setdefault((), {"path": [], "kind": declaration.body.tree[0],
                                       "source_tree_sha256": _tree_hash(declaration.body.tree),
                                       "site_indexes": [],
                                       "type_status": "SOURCE_BODY_READBACK"})
        root["site_indexes"] = [i for i, use in enumerate(uses)
                                if use["term_role"] == "proof_term"]
    ordered = sorted(regions.values(), key=lambda row: (-len(row["path"]), row["path"]))
    for row in ordered:
        row["reconstruction_tier"] = ("GOAL_DIRECTED" if not row["path"] else
                                      "LOCAL" if len(row["site_indexes"]) == 1 and
                                      any(len(use["path"]) - len(row["path"]) <= 2
                                          for i, use in enumerate(uses)
                                          if i in row["site_indexes"]) else "PARTIAL_PROOF")
    truncated = len(ordered) > scope_limit
    return {"root": declaration.canonical, "body_sha256": declaration.body.sha256,
            "public_type_sha256": declaration.public_type.sha256,
            "universe_context_sha256": digest(canonical(declaration.constraints)),
            "forbidden": sorted(forbidden), "sites": uses, "regions": ordered[:scope_limit],
            "complete": not truncated, "node_limit": node_limit,
            "scope_limit": scope_limit,
            "status": "KERNEL_PROBE_REQUIRED" if not truncated else "SCOPE_BUDGET_EXHAUSTED"}


def classical_dependency_sites(declaration: NativeDeclaration, graph: dict,
                               *, limit: int = 18000) -> dict:
    """Join actual body occurrences to complete kernel dependency witnesses.

    This is discovery evidence, not a candidate. An opaque hop is reported as
    a separate reconstruction obligation; its body is never inlined here.
    """
    if (graph.get("root") != declaration.canonical or not graph.get("budget_complete")
            or {"unavailable", "primitive", "section_variable"}
            & set(graph.get("nodes", {}).values())):
        raise ReconstructionError("INCOMPLETE_DEPENDENCY_GRAPH")
    paths = graph.get("classical_paths", ())
    if paths != assumption_paths(graph, {CLASSIC}):
        raise ReconstructionError("NATIVE_CLASSICAL_PATH_MISMATCH")
    edges = set(map(tuple, graph.get("edges", ())))
    direct = sorted({path[0][2] for path in paths if path and path[0][0] == "body_term"
                     and path[0][1] == declaration.canonical})
    if any(not path or path[0][1] != declaration.canonical
           or path[-1][2] != CLASSIC or any(
               left[2] != right[1] for left, right in zip(path, path[1:]))
           or any(tuple(edge) not in edges for edge in path)
           or any(src not in graph["nodes"] or dst not in graph["nodes"]
                  for _, src, dst in path) for path in paths):
        raise ReconstructionError("NATIVE_CLASSICAL_PATH_MISMATCH")
    uses = typed_reference_uses(declaration, set(direct), limit=limit) if direct else []
    if set(direct) != {use["reference"] for use in uses}:
        raise ReconstructionError("NATIVE_CLASSICAL_SITE_INCOMPLETE")
    by_ref = {name: [path for path in paths if path[0][2] == name] for name in direct}
    public_paths = [p for p in paths if p[0][0] == "public_type"]
    rows = []
    for use in uses:
        name = use["reference"]
        rows.append({**use, "dependency_paths": by_ref[name],
                     "route": "PUBLIC_TYPE_DEPENDENCY" if use["term_role"] == "type_annotation"
                     and any(path[0][2] == name for path in public_paths) else
                     "TYPE_ANNOTATION_DEPENDENCY" if use["term_role"] == "type_annotation" else
                     "LOCAL_TYPED_RECONSTRUCTION" if name == CLASSIC else
                     "DEPENDENCY_RECONSTRUCTION" if graph["nodes"][name] == "opaque" else
                     "UNSUPPORTED_DEPENDENCY_STATUS",
                     "status": "DISCOVERED_NOT_SOLVED"})
    return {"root": declaration.canonical, "body_sha256": declaration.body.sha256,
            "public_type_sha256": declaration.public_type.sha256,
            "graph_complete": True, "sites": rows,
            "public_classical_paths": public_paths,
            "unmatched_body_paths": [p for p in paths if p[0][0] == "body_term"
                                     and p[0][2] not in {row["reference"] for row in rows}],
            "search_limit": limit}


def classify_attempt(row: dict, declaration: NativeDeclaration, frontier: dict,
                     search_budget: dict) -> dict:
    if not row.get("readback") or row.get("declaration") != declaration.canonical:
        raise ReconstructionError("NATIVE_RECONSTRUCTION_SOURCE_MISMATCH")
    uses = classical_uses(declaration)
    obligations = frontier.get("obligations", [])
    inherited = any(item.get("kind") == "OPAQUE_DEPENDENCY" for item in obligations)
    reason = row.get("candidate_reason", "NOT_REACHED")
    if uses:
        structure = "DIRECT_CLASSICAL_USE"
    elif inherited:
        structure = "OPAQUE_CLASSICAL_DEPENDENCY"
    else:
        structure = "NO_CLASSICAL_SITE_OBSERVED"
    if "BUDGET_NATIVE_TREE" in reason:
        stop, source_reason = "TYPED_TREE_BUDGET", "BUDGET_NATIVE_TREE"
    elif "REGISTERED_NO_SOURCE_SITE" in reason:
        stop, source_reason = "NO_ELIGIBLE_REGISTERED_SITE", "REGISTERED_NO_SOURCE_SITE"
    elif "DISCOVERY_UNVISITED_CASE" in reason:
        stop, source_reason = "DISCOVERY_TRAVERSAL_INCOMPLETE", "DISCOVERY_UNVISITED_CASE"
    elif "EVIDENCE_SEARCH_NO_WITNESS" in reason:
        stop, source_reason = "STABILITY_WITNESS_NOT_FOUND", "EVIDENCE_SEARCH_NO_WITNESS"
    else:
        stop, source_reason = "OTHER_OR_NOT_REACHED", "UNCLASSIFIED"
    return {"version": row["version"], "declaration": declaration.canonical,
            "source_body_sha256": declaration.body.sha256,
            "source_type_sha256": declaration.public_type.sha256,
            "readback": "PASS", "candidate": bool(row.get("candidate")),
            "stop": stop, "raw_reason": source_reason,
            "structure": structure, "classical_uses": uses,
            "opaque_obligations": [item["declaration"] for item in obligations
                                   if item.get("kind") == "OPAQUE_DEPENDENCY"],
            "dependency_graph_complete": bool(frontier.get("graph_complete")),
            "search_budget": search_budget,
            "derivability": "UNKNOWN"}


def dependency_order(graph: dict, selected: set[str]) -> tuple[str, ...]:
    if not graph.get("budget_complete"):
        raise ReconstructionError("INCOMPLETE_DEPENDENCY_GRAPH")
    nodes = graph.get("nodes", {})
    if not selected or selected - nodes.keys():
        raise ReconstructionError("MISSING_DEPENDENCY_NODE")
    if any(nodes[name] != "opaque" for name in selected):
        raise ReconstructionError("NON_OPAQUE_RECONSTRUCTION_NODE")
    dependencies = defaultdict(set)
    for kind, source, target in graph.get("edges", ()):
        if source in selected and target in selected:
            dependencies[source].add(target)
    result, active, complete = [], set(), set()

    def visit(node):
        if node in active:
            raise ReconstructionError("CYCLIC_DEPENDENCY")
        if node in complete:
            return
        active.add(node)
        for child in sorted(dependencies[node]):
            visit(child)
        active.remove(node)
        complete.add(node)
        result.append(node)

    for name in sorted(selected):
        visit(name)
    return tuple(result)


def reconstruction_routes(frontier: dict, candidates: dict) -> dict:
    """List proof strategies without treating candidate presence as acceptance."""
    rows = []
    for obligation in frontier.get("obligations", ()):
        kind = obligation["kind"]
        typed_sites = [site for site in frontier.get("typed_sites", ())
                       if ((kind == "OPAQUE_DEPENDENCY"
                            and site.get("reference") == obligation["declaration"])
                           or (kind == "LOCAL_CONSTRUCTIVE_PROOF"
                               and site.get("reference") == CLASSIC))]
        if kind == "OPAQUE_DEPENDENCY":
            routes = ["SAME_STATEMENT_DEPENDENCY", "CONSTRUCTIVE_HELPER_CALLER"]
        elif kind == "LOCAL_CONSTRUCTIVE_PROOF":
            routes = ["SAME_STATEMENT_DECLARATION", "CONSTRUCTIVE_HELPER_CALLER"]
        else:
            routes = []
        source = obligation.get("verified_source")
        source_ok = (isinstance(source, dict) and isinstance(source.get("path"), str)
                     and isinstance(source.get("sha256"), str)
                     and Path(source["path"]).is_file()
                     and hashlib.sha256(Path(source["path"]).read_bytes()).hexdigest()
                     == source["sha256"])
        candidate = candidates.get(obligation["declaration"])
        status = ("PUBLIC_INTERFACE_OBSTRUCTION" if not routes else
                  "SOURCE_NOT_VERIFIED" if not source_ok else
                  "NO_CANDIDATE" if candidate is None else
                  "CANDIDATE_REQUIRES_KERNEL_CERTIFICATION")
        rows.append({"declaration": obligation["declaration"], "kind": kind,
                     "routes": routes, "status": status,
                     "typed_sites": typed_sites,
                     "typed_site_status": "KERNEL_CHECKED_DISCOVERY" if typed_sites
                     and all(site.get("typed_obligation_status") == "KERNEL_CHECKED_DISCOVERY"
                             for site in typed_sites) else "NOT_KERNEL_BOUND"})
    overall = ("INCOMPLETE_DEPENDENCY_GRAPH" if not frontier.get("graph_complete") else
               "FRONTIER_INCOMPLETE" if not rows and frontier.get("observed_classical_paths") else
               "NO_CLASSICAL_OBLIGATION" if not rows else
               "PUBLIC_INTERFACE_OBSTRUCTION" if any(not row["routes"] for row in rows) else
               "SOURCE_NOT_VERIFIED" if any(row["status"] == "SOURCE_NOT_VERIFIED" for row in rows) else
               "CANDIDATE_SEARCH_OPEN" if any(row["status"] == "NO_CANDIDATE" for row in rows) else
               "KERNEL_CERTIFICATION_REQUIRED")
    return {"root": frontier["root"], "status": overall, "obligations": rows,
            "derivability": "UNKNOWN"}


def prepare_generated_copy(records: dict, output: Path, graph: dict) -> tuple[Path, ...]:
    """Stage candidate proofs only; caller must compile and run seven gates.

    Every source/hash/span/candidate is checked before any destination write.
    This does not classify an uncompiled proof as valid.
    """
    output = Path(output).resolve()
    if output.exists():
        raise ReconstructionError("GENERATED_COPY_DESTINATION_OR_ORDER")
    order = dependency_order(graph, set(records))
    grouped = {}
    for name in order:
        record = records[name]
        raw_source = Path(record["source"])
        source, relative = raw_source.resolve(), Path(record["relative"])
        if (relative.is_absolute() or ".." in relative.parts or not relative.parts
                or source == output or output in source.parents or raw_source.is_symlink()
                or not source.is_file()):
            raise ReconstructionError("GENERATED_COPY_SOURCE_PATH")
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != record["sha256"]:
            raise ReconstructionError("SOURCE_HASH_DRIFT")
        original, candidate = record["original"], record["candidate"]
        if (not isinstance(original, NativeDeclaration)
                or not isinstance(candidate, NativeDeclaration)
                or original.canonical != name or candidate.canonical != name
                or original.user != candidate.user):
            raise ReconstructionError("GENERATED_COPY_DECLARATION_IDENTITY")
        if (candidate.public_type.tree != original.public_type.tree
                or candidate.body_type.tree != original.body_type.tree
                or candidate.constraints != original.constraints):
            raise ReconstructionError("PUBLIC_TYPE_DRIFT")
        if any(item.codec != NATIVE_CODEC for item in
               (original.public_type, original.body_type, original.body,
                candidate.public_type, candidate.body_type, candidate.body)):
            raise ReconstructionError("GENERATED_COPY_CODEC")
        if record["span"].declaration != name.rsplit(".", 1)[-1]:
            raise ReconstructionError("GENERATED_COPY_SPAN_IDENTITY")
        if relative in grouped and grouped[relative][0:2] != (source, data):
            raise ReconstructionError("GENERATED_COPY_DUPLICATE_PATH")
        if relative not in grouped:
            grouped[relative] = (source, data, [])
        grouped[relative][2].append((record["span"], candidate.body))
    prepared = {relative: replace_proofs(data, updates)
                for relative, (_, data, updates) in grouped.items()}
    for relative, data in prepared.items():
        target = output / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    return tuple(output / relative for relative in prepared)
