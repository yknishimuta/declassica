"""Fail-closed declaration ordering for a fixed, inspected source generation.

This plans work only. It never certifies a generated proof or artifact.
"""

from __future__ import annotations

import re


_HASH = re.compile(r"[0-9a-f]{64}\Z")


def plan_declarations(rows: list[dict], *, source_vo_sha256: str,
                      source_generation: str, blocked: set[str] = frozenset()) -> dict:
    if not _HASH.fullmatch(source_vo_sha256) or not source_generation:
        raise ValueError("B58_SOURCE_GENERATION")
    by_name = {}
    for row in rows:
        name = row.get("canonical")
        if (row.get("status") != "COMPLETE" or not isinstance(name, str)
                or name in by_name or not _HASH.fullmatch(row.get("public_type_sha256", ""))
                or not _HASH.fullmatch(row.get("body_sha256", ""))
                or not _HASH.fullmatch(row.get("universe_sha256", ""))
                or row.get("source_vo_sha256") != source_vo_sha256
                or row.get("source_generation") != source_generation):
            raise ValueError("B58_INCOMPLETE_DECLARATION")
        deps = row.get("local_dependencies")
        if (not isinstance(deps, list) or len(deps) != len(set(deps))
                or not all(isinstance(item, str) for item in deps)):
            raise ValueError("B58_INVALID_DEPENDENCIES")
        by_name[name] = row
    if not by_name or blocked - by_name.keys():
        raise ValueError("B58_UNKNOWN_DECLARATION")
    for row in rows:
        if set(row["local_dependencies"]) - by_name.keys():
            raise ValueError("B58_MISSING_DECLARATION")
    remaining = set(by_name)
    order = []
    while remaining:
        ready = next((row["canonical"] for row in rows
                      if row["canonical"] in remaining
                      and not (set(row["local_dependencies"]) & remaining)), None)
        if ready is None:
            raise ValueError("B58_DECLARATION_CYCLE")
        order.append(ready)
        remaining.remove(ready)
    affected = set(blocked)
    frontier = list(blocked)
    while frontier:
        upstream = frontier.pop()
        for name, row in by_name.items():
            if upstream in row["local_dependencies"] and name not in affected:
                affected.add(name)
                frontier.append(name)
    return {"source_vo_sha256": source_vo_sha256,
            "source_generation": source_generation,
            "declaration_count": len(order), "order": order,
            "blocked": sorted(blocked), "reverse_affected": sorted(affected),
            "ready_before_blocker": [name for name in order if name not in affected]}
