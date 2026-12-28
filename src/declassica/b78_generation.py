"""Bounded module-generation planning from an inspected build-dependency graph.

This plans source recompilation only. Declaration proof safety and artifact
origins still require kernel-object and loaded-artifact audits.
"""

from __future__ import annotations

from dataclasses import dataclass
import re


_HASH = re.compile(r"[0-9a-f]{64}\Z")


@dataclass(frozen=True)
class Module:
    name: str
    dependencies: tuple[str, ...]
    source_available: bool
    artifact_sha256: str
    generation: str
    forbidden_assumptions: bool = False


def plan(modules: tuple[Module, ...], *, roots: tuple[str, ...],
         replaced: frozenset[str], limit: int = 128) -> dict:
    """Return the minimal reverse closure needed by these consumers.

    The graph must already reflect real Rocq build edges. Replaced modules
    supply a checked new artifact; other reverse-affected modules need source.
    """
    if limit < 1 or len(modules) > limit or not roots or not replaced:
        raise ValueError("B78_PLAN_BUDGET_OR_ROOTS")
    by_name: dict[str, Module] = {}
    for item in modules:
        if (not item.name or item.name in by_name or not item.generation
                or not _HASH.fullmatch(item.artifact_sha256)
                or len(item.dependencies) != len(set(item.dependencies))):
            raise ValueError("B78_PLAN_INVALID_MODULE")
        by_name[item.name] = item
    if set(roots + tuple(replaced)) - by_name.keys():
        raise ValueError("B78_PLAN_MISSING_MODULE")
    for item in modules:
        if set(item.dependencies) - by_name.keys():
            raise ValueError("B78_PLAN_MISSING_DEPENDENCY")
    closure: set[str] = set()
    order: list[str] = []
    active: set[str] = set()

    def visit(name: str) -> None:
        if name in active:
            raise ValueError("B78_PLAN_CYCLE")
        if name in closure:
            return
        active.add(name)
        for dependency in by_name[name].dependencies:
            visit(dependency)
        active.remove(name)
        closure.add(name)
        order.append(name)

    for root in roots:
        visit(root)
    if not replaced <= closure:
        raise ValueError("B78_PLAN_REPLACEMENT_OUTSIDE_CLOSURE")
    affected = set(replaced)
    for name in order:
        if set(by_name[name].dependencies) & affected:
            affected.add(name)
    rebuild = [name for name in order if name in affected and name not in replaced]
    if any(not by_name[name].source_available for name in rebuild):
        raise ValueError("B78_PLAN_SOURCE_MISSING")
    if any(by_name[name].forbidden_assumptions for name in affected):
        raise ValueError("B78_PLAN_FORBIDDEN_ASSUMPTION")
    return {"order": order, "required": sorted(closure), "provided": sorted(replaced),
            "rebuild": rebuild, "reuse": [name for name in order if name not in affected]}


def verify_loaded(plan_result: dict, loaded: dict[str, tuple[str, str]],
                  expected: dict[str, tuple[str, str]]) -> None:
    """Reject a missing or old-generation artifact in a completed local run."""
    required = set(plan_result["required"])
    if set(loaded) != required or set(expected) != required:
        raise ValueError("B78_LOADED_SET")
    for name in required:
        sha, generation = loaded[name]
        if not _HASH.fullmatch(sha) or (sha, generation) != expected[name]:
            raise ValueError("B78_LOADED_GENERATION")
