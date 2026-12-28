"""Read-only, generation-bound index of actual native target declarations.

Shape matching only proposes names. Every later application still requires
Rocq typing and the ordinary candidate/artifact checks.
"""
from __future__ import annotations

from .native_protocol import canonical, digest


def _head(tree: tuple) -> tuple:
    while tree[0] == "app":
        tree = tree[1]
    return tree[0], tree[1] if len(tree) > 1 else ""


def _shape(tree: tuple) -> tuple[tuple, tuple]:
    domains = []
    while tree[0] == "prod":
        domains.append(_head(tree[2]))
        tree = tree[3]
    return _head(tree), tuple(domains)


def build_index(actuals: dict, graphs: dict, ledger: dict,
                loaded_origins: dict[str, str]) -> dict:
    if not actuals or set(actuals) != set(graphs) or set(actuals) != set(ledger):
        raise ValueError("NATIVE_LEMMA_INDEX_INVENTORY")
    rows = []
    skipped = {}
    for name in sorted(actuals):
        actual, graph, evidence = actuals[name], graphs[name], ledger[name]
        key, sha = evidence["target_artifact_key"], evidence["target_vo_sha256"]
        if (actual.canonical != name or graph["root"] != name
                or not key.startswith("target/theories/") or loaded_origins.get(key) != sha
                or actual.public_type.sha256 != evidence["actual"]["public_type_sha256"]
                or actual.body.sha256 != evidence["actual"]["body_sha256"]):
            raise ValueError("NATIVE_LEMMA_INDEX_ORIGIN")
        if (not graph["budget_complete"] or graph["nodes"].get(name) != "opaque"
                or any(dst not in graph["nodes"] for _, _, dst in graph["edges"])):
            skipped[name] = "INCOMPLETE_GRAPH"
            continue
        if any(status in {"assumption", "unavailable", "primitive", "section_variable"}
               for status in graph["nodes"].values()):
            skipped[name] = "ASSUMPTION_OR_UNKNOWN_DEPENDENCY"
            continue
        conclusion, domains = _shape(actual.public_type.tree)
        rows.append({"name": name, "public_type_sha256": actual.public_type.sha256,
                     "universe_sha256": digest(canonical(actual.constraints)),
                     "body_sha256": actual.body.sha256,
                     "artifact_key": key, "artifact_sha256": sha,
                     "conclusion_head": conclusion, "domain_heads": domains,
                     "dependency_graph_sha256": digest(canonical({
                         "nodes": graph["nodes"], "edges": graph["edges"]}))})
    return {"schema": "declassica.native-lemma-index.v1",
            "generation_content_sha256": digest(canonical(sorted(loaded_origins.items()))),
            "entries": rows, "skipped": skipped,
            "application_verified": False, "formal_acceptance_extended": False}


def find(index: dict, goal, *, loaded_origins: dict[str, str],
         generation_content_sha256: str) -> list[str]:
    if (index.get("schema") != "declassica.native-lemma-index.v1"
            or index.get("generation_content_sha256") != generation_content_sha256
            or digest(canonical(sorted(loaded_origins.items()))) != generation_content_sha256):
        raise ValueError("NATIVE_LEMMA_INDEX_GENERATION")
    goal_head, goal_domains = _shape(goal.public_type.tree)
    def pair(value):
        return tuple(value)
    universe = digest(canonical(goal.constraints))
    matches = []
    for row in index["entries"]:
        if loaded_origins.get(row["artifact_key"]) != row["artifact_sha256"]:
            raise ValueError("NATIVE_LEMMA_INDEX_ORIGIN")
        domains = tuple(pair(shape) for shape in row["domain_heads"])
        if (row["name"] != goal.canonical
                and row["universe_sha256"] == universe
                and pair(row["conclusion_head"]) == goal_head
                and all(domains.count(shape) >= goal_domains.count(shape)
                        for shape in set(goal_domains) if shape[0] == "ind")):
            matches.append(row["name"])
    return matches
