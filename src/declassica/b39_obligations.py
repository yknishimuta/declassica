"""Research-only scheduling of typed reconstruction obligations.

This module compares metadata and orders work. It neither constructs proof
terms nor certifies Rocq types; the native candidate checker remains the
sole authority for those claims.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence


@dataclass(frozen=True)
class Evidence:
    term: str
    goal: str
    context: str
    universe: str
    global_assumptions: tuple[str, ...]


@dataclass(frozen=True)
class Obligation:
    site: str
    goal: str
    context: str
    universe: str
    dependencies: tuple[str, ...]
    candidates: tuple[Evidence, ...]
    source_position: int


@dataclass(frozen=True)
class Plan:
    order: tuple[str, ...]
    selected: tuple[tuple[str, str], ...]


class PlanningStop(ValueError):
    def __init__(self, code: str, site: str):
        super().__init__(f"B39_{code}: {site}")
        self.code = code
        self.site = site


def plan(obligations: Sequence[Obligation], *, budget: int) -> Plan:
    """Order dependent sites, reusing only identical typed metadata.

    One budget unit is charged for each site and each inspected candidate.
    A stop is a bounded planning outcome, never a logical impossibility.
    """
    by_site: dict[str, Obligation] = {}
    by_position: set[int] = set()
    for item in obligations:
        if item.site in by_site:
            raise PlanningStop("DUPLICATE_SITE", item.site)
        if item.source_position in by_position:
            raise PlanningStop("DUPLICATE_SOURCE_POSITION", item.site)
        by_site[item.site] = item
        by_position.add(item.source_position)
    remaining = budget
    active: set[str] = set()
    complete: set[str] = set()
    order: list[str] = []
    selected: list[tuple[str, str]] = []
    reusable: dict[tuple[str, str, str], str] = {}

    def charge(site: str) -> None:
        nonlocal remaining
        if remaining <= 0:
            raise PlanningStop("BUDGET", site)
        remaining -= 1

    def visit(site: str) -> None:
        if site in active:
            raise PlanningStop("CYCLE", site)
        if site in complete:
            return
        item = by_site.get(site)
        if item is None:
            raise PlanningStop("MISSING_DEPENDENCY", site)
        charge(site)
        active.add(site)
        for dependency in item.dependencies:
            visit(dependency)
        key = (item.goal, item.context, item.universe)
        terms: set[str] = set()
        for candidate in item.candidates:
            charge(site)
            if ((candidate.goal, candidate.context, candidate.universe) != key):
                raise PlanningStop("TYPE_CONTEXT_DRIFT", site)
            if candidate.global_assumptions:
                raise PlanningStop("GLOBAL_ASSUMPTION", site)
            terms.add(candidate.term)
        if existing := reusable.get(key):
            terms.add(existing)
        if not terms:
            raise PlanningStop("NO_CANDIDATE", site)
        if len(terms) != 1:
            raise PlanningStop("AMBIGUOUS", site)
        term = next(iter(terms))
        reusable[key] = term
        selected.append((site, term))
        order.append(site)
        active.remove(site)
        complete.add(site)

    for item in sorted(obligations, key=lambda item: item.source_position):
        visit(item.site)
    return Plan(tuple(order), tuple(selected))
