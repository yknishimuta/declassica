"""Research-only typed metadata guard for composite local proof obligations.

This checks origins and dependency order. Rocq remains responsible for typing
actual generated proof terms and for checking their axioms and universes.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json

from .b39_obligations import Evidence as B39Evidence
from .b39_obligations import Obligation as B39Obligation
from .b39_obligations import Plan, PlanningStop, plan as b39_plan


@dataclass(frozen=True)
class Witness:
    identity: str
    owner: str
    type_sha256: str
    binder_origin: str


@dataclass(frozen=True)
class TypedObligation:
    identity: str
    expected_type_sha256: str
    context_origins: tuple[str, ...]
    binder_type_sha256: tuple[tuple[str, str], ...]
    context_sha256: str
    universe_sha256: str
    dependencies: tuple[str, ...]
    uses_witnesses: tuple[str, ...]
    produces_witnesses: tuple[str, ...]
    source_position: int


@dataclass(frozen=True)
class FutureConstraint:
    source: str
    witness: str
    required_origins: tuple[str, ...]
    type_sha256: str


class CompositeStop(ValueError):
    def __init__(self, code: str, subject: str):
        super().__init__(f"B76_{code}: {subject}")
        self.code = code


def _digest(value: str, subject: str) -> None:
    if len(value) != 64 or any(character not in "0123456789abcdef" for character in value):
        raise CompositeStop("UNTYPED_METADATA", subject)


def context_digest(rows: tuple[tuple[str, str], ...]) -> str:
    """Deterministic identity for an ordered, typed binder provenance list."""
    raw = json.dumps(rows, separators=(",", ":"), ensure_ascii=False).encode()
    return hashlib.sha256(raw).hexdigest()


def schedule(obligations: tuple[TypedObligation, ...],
             witnesses: tuple[Witness, ...],
             constraints: tuple[FutureConstraint, ...] = (), *, budget: int = 64) -> Plan:
    """Check witness scope and future constraints, then reuse B39 ordering.

    A future constraint may refine an earlier witness search only when all
    referenced binders already existed at that witness's introduction. It
    never imports a proof term from an unsolved future obligation.
    """
    if budget <= 0 or len(obligations) + len(witnesses) + len(constraints) > budget:
        raise CompositeStop("BUDGET", "composite")
    by_id = {row.identity: row for row in obligations}
    if len(by_id) != len(obligations):
        raise CompositeStop("DUPLICATE_OBLIGATION", "composite")
    by_witness = {row.identity: row for row in witnesses}
    if len(by_witness) != len(witnesses):
        raise CompositeStop("DUPLICATE_WITNESS", "composite")
    binder_types: dict[str, str] = {}
    for row in obligations:
        for value in (row.expected_type_sha256, row.context_sha256, row.universe_sha256):
            _digest(value, row.identity)
        if len(set(row.context_origins)) != len(row.context_origins):
            raise CompositeStop("DUPLICATE_BINDER", row.identity)
        if (tuple(name for name, _ in row.binder_type_sha256) != row.context_origins
                or context_digest(row.binder_type_sha256) != row.context_sha256):
            raise CompositeStop("CONTEXT_TYPE_DRIFT", row.identity)
        for origin, type_sha in row.binder_type_sha256:
            _digest(type_sha, origin)
            prior = binder_types.setdefault(origin, type_sha)
            if prior != type_sha:
                raise CompositeStop("BINDER_TYPE_DRIFT", origin)
        if row.identity in row.dependencies or len(set(row.dependencies)) != len(row.dependencies):
            raise CompositeStop("INVALID_DEPENDENCY", row.identity)
        if len(set(row.uses_witnesses)) != len(row.uses_witnesses):
            raise CompositeStop("DUPLICATE_WITNESS_USE", row.identity)
        for name in row.produces_witnesses:
            witness = by_witness.get(name)
            if witness is None or witness.owner != row.identity:
                raise CompositeStop("WITNESS_ORIGIN", name)
    for witness in witnesses:
        _digest(witness.type_sha256, witness.identity)
        owner = by_id.get(witness.owner)
        if (owner is None or witness.identity not in owner.produces_witnesses
                or witness.binder_origin in owner.context_origins):
            raise CompositeStop("WITNESS_ORIGIN", witness.identity)

    # B39 handles missing dependencies, cycles, bounded topological order and
    # ambiguous evidence. It deliberately does not claim kernel type checking.
    lowered = tuple(B39Obligation(
        site=row.identity, goal=row.expected_type_sha256,
        context=row.context_sha256, universe=row.universe_sha256,
        dependencies=row.dependencies,
        candidates=(B39Evidence(term=row.identity,
                                goal=row.expected_type_sha256,
                                context=row.context_sha256,
                                universe=row.universe_sha256,
                                global_assumptions=()),),
        source_position=row.source_position,
    ) for row in obligations)
    try:
        ordered = b39_plan(lowered, budget=budget * 2)
    except PlanningStop as error:
        raise CompositeStop(error.code, error.site) from error
    ancestors: dict[str, set[str]] = {}
    for identity in ordered.order:
        row = by_id[identity]
        closure = set(row.dependencies)
        for dependency in row.dependencies:
            closure.update(ancestors[dependency])
        ancestors[identity] = closure
        for name in row.uses_witnesses:
            witness = by_witness.get(name)
            if witness is None or witness.owner not in closure:
                raise CompositeStop("WITNESS_NOT_AVAILABLE", name)
            owner = by_id[witness.owner]
            if (not set(owner.context_origins).issubset(row.context_origins)
                    or witness.binder_origin not in row.context_origins):
                raise CompositeStop("WITNESS_SCOPE", name)
            if row.universe_sha256 != owner.universe_sha256:
                raise CompositeStop("UNIVERSE_DRIFT", name)
    for constraint in constraints:
        _digest(constraint.type_sha256, constraint.source)
        source = by_id.get(constraint.source)
        witness = by_witness.get(constraint.witness)
        if source is None or witness is None or witness.owner not in ancestors[source.identity]:
            raise CompositeStop("FUTURE_CONSTRAINT_ORIGIN", constraint.source)
        owner = by_id[witness.owner]
        if (not set(constraint.required_origins).issubset(owner.context_origins)
                or not set(constraint.required_origins).issubset(source.context_origins)
                or source.universe_sha256 != owner.universe_sha256):
            raise CompositeStop("FUTURE_CONSTRAINT_SCOPE", constraint.source)
    return ordered
