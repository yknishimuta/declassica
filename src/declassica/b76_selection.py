"""Bounded, structure-first selection of locally checked research candidates.

This module orders candidate *selection*. It neither generates proof terms nor
certifies artifacts. The final checker and kernel obligations are unchanged.
"""

from __future__ import annotations

from dataclasses import dataclass
from time import monotonic
from typing import Callable, Iterable, MutableMapping


@dataclass(frozen=True)
class Candidate:
    identity: str
    fingerprint: str
    tier: int
    changed_declarations: int | None
    region_bytes: int | None


@dataclass(frozen=True)
class LocalResult:
    typechecked: bool
    public_type_same: bool
    universe_same: bool
    axiom_free: bool
    complete: bool
    actual_changed_declarations: int | None
    actual_region_bytes: int | None
    reason: str
    local_typechecks: int = 0
    elapsed_seconds: float | None = None
    peak_memory_bytes: int | None = None

    @property
    def admissible(self) -> bool:
        return all((self.typechecked, self.public_type_same,
                    self.universe_same, self.axiom_free, self.complete))


@dataclass(frozen=True)
class Details:
    dependency_edge_changes: int
    new_helper_declarations: int
    proof_term_nodes: int


@dataclass(frozen=True)
class Limits:
    candidate_attempts: int
    tier_depth: int
    search_seconds: float


@dataclass(frozen=True)
class Selection:
    status: str
    candidate: str | None
    stage: int | None
    rank: tuple[int, int, int | None, int | None, int | None] | None
    candidate_attempts: int
    candidate_descriptors: int
    local_typechecks: int
    cache_hits: int
    detail_evaluations: int
    elapsed_seconds: float
    peak_memory_bytes: int | None
    trace: tuple[dict, ...]
    skipped: str | None
    global_minimality_claim: bool = False


class SelectionStop(ValueError):
    pass


def _exact_prefix(candidate: Candidate, result: LocalResult) -> tuple[int, int]:
    first, second = result.actual_changed_declarations, result.actual_region_bytes
    if (type(first) is not int or first < 0 or type(second) is not int or second < 0):
        raise SelectionStop("B76_SELECTION_EXACT_METRICS_MISSING")
    if ((candidate.changed_declarations is not None
         and candidate.changed_declarations != first)
            or (candidate.region_bytes is not None and candidate.region_bytes != second)):
        raise SelectionStop("B76_SELECTION_AST_METRIC_DRIFT")
    return first, second


def choose(candidates: Iterable[Candidate],
           local_check: Callable[[Candidate], LocalResult],
           details: Callable[[Candidate], Details], *, limits: Limits,
           cache: MutableMapping[str, LocalResult] | None = None,
           clock: Callable[[], float] = monotonic) -> Selection:
    """Choose within bounded tiers; prune only on exact higher-priority data.

    The input stream is ordered by tier, then exact AST metrics, then ID.
    Unknown AST metrics are allowed and never justify an early stop. Lower
    priority metrics are computed only for candidates tied on earlier ones.
    """
    if (limits.candidate_attempts < 1 or limits.tier_depth < 1
            or limits.search_seconds <= 0):
        raise SelectionStop("B76_SELECTION_LIMITS")
    started = clock()
    attempts = descriptors = typechecks = hits = detail_count = 0
    peak = None
    trace: list[dict] = []
    visited: set[str] = set()
    prior_key: tuple | None = None
    best: tuple[Candidate, LocalResult] | None = None
    best_details: Details | None = None
    best_prefix: tuple[int, int] | None = None
    selected_tier: int | None = None
    cache = {} if cache is None else cache
    status = "NO_ADMISSIBLE_CANDIDATE"
    skipped = None

    def finish() -> Selection:
        rank = None
        if best is not None and best_prefix is not None:
            # No lower-priority detail work is needed when an exact prefix
            # alone established the winner.
            rank = (*best_prefix,
                    *(tuple(vars(best_details).values()) if best_details else (None, None, None)))
        return Selection(status, best[0].identity if best else None,
                         selected_tier, rank, attempts, descriptors, typechecks, hits,
                         detail_count, max(0.0, clock() - started), peak,
                         tuple(trace), skipped)

    for candidate in candidates:
        if (descriptors >= limits.candidate_attempts
                or clock() - started >= limits.search_seconds):
            skipped = "descriptor or time budget reached before remaining candidates"
            status = "PROVISIONAL_BUDGET" if best else "BUDGET_EXHAUSTED"
            break
        descriptors += 1
        if (not candidate.identity or not candidate.fingerprint
                or type(candidate.tier) is not int or candidate.tier < 0
                or any(value is not None and (type(value) is not int or value < 0)
                       for value in (candidate.changed_declarations, candidate.region_bytes))):
            raise SelectionStop("B76_SELECTION_CANDIDATE")
        if candidate.fingerprint in visited:
            raise SelectionStop("B76_SELECTION_DUPLICATE_FINGERPRINT")
        visited.add(candidate.fingerprint)
        key = (candidate.tier,
               (candidate.changed_declarations is None,
                candidate.changed_declarations if candidate.changed_declarations is not None else 0),
               (candidate.region_bytes is None,
                candidate.region_bytes if candidate.region_bytes is not None else 0),
               candidate.identity)
        if prior_key is not None and key < prior_key:
            raise SelectionStop("B76_SELECTION_INPUT_ORDER")
        prior_key = key
        if candidate.tier >= limits.tier_depth:
            skipped = "tier depth reached; later descriptors were not generated"
            status = "SELECTED_LOCAL" if best else "DEPTH_LIMIT"
            break
        if best is not None and selected_tier is not None:
            if candidate.tier > selected_tier:
                skipped = "wider stages were not tried after a local success"
                status = "SELECTED_LOCAL"
                break
            higher_exact = candidate.changed_declarations is not None and (
                candidate.changed_declarations > best_prefix[0] or
                (candidate.changed_declarations == best_prefix[0]
                 and candidate.region_bytes is not None
                 and candidate.region_bytes > best_prefix[1]))
            if higher_exact:
                trace.append({"candidate": candidate.identity, "tier": candidate.tier,
                              "cache_hit": False, "local_admissible": None,
                              "reason": "PRUNED_BY_EXACT_AST_PREFIX"})
                skipped = "exactly worse AST prefix candidates were not locally checked"
                # A later descriptor may have unknown estimates. Consume only
                # cheap descriptors until the stage ends rather than assuming
                # an unknown candidate is worse.
                continue
        if attempts >= limits.candidate_attempts or clock() - started >= limits.search_seconds:
            skipped = "budget reached before all potentially competitive candidates"
            status = "PROVISIONAL_BUDGET" if best else "BUDGET_EXHAUSTED"
            break
        cached = candidate.fingerprint in cache
        result = cache[candidate.fingerprint] if cached else local_check(candidate)
        if not isinstance(result, LocalResult):
            raise SelectionStop("B76_SELECTION_LOCAL_RESULT")
        if cached:
            hits += 1
        else:
            attempts += 1
            typechecks += result.local_typechecks
            cache[candidate.fingerprint] = result
        if result.peak_memory_bytes is not None:
            peak = max(peak or 0, result.peak_memory_bytes)
        trace.append({"candidate": candidate.identity, "tier": candidate.tier,
                      "cache_hit": cached, "local_admissible": result.admissible,
                      "reason": result.reason})
        if clock() - started >= limits.search_seconds:
            skipped = "search deadline reached after local check; result not selected"
            status = "PROVISIONAL_BUDGET" if best else "BUDGET_EXHAUSTED"
            break
        if not result.admissible:
            continue
        prefix = _exact_prefix(candidate, result)
        if best is None:
            best, best_prefix, selected_tier = (candidate, result), prefix, candidate.tier
            status = "SELECTED_LOCAL"
            continue
        if selected_tier != candidate.tier:
            raise SelectionStop("B76_SELECTION_TIER_DRIFT")
        if prefix > best_prefix:
            continue
        if prefix < best_prefix:
            # Possible only when an earlier descriptor had unknown AST data.
            best, best_prefix, best_details = (candidate, result), prefix, None
            continue
        if best_details is None:
            best_details = details(best[0])
            detail_count += 1
            if any(type(value) is not int or value < 0
                   for value in vars(best_details).values()):
                raise SelectionStop("B76_SELECTION_DETAIL_METRIC")
        other = details(candidate)
        detail_count += 1
        if any(type(value) is not int or value < 0 for value in vars(other).values()):
            raise SelectionStop("B76_SELECTION_DETAIL_METRIC")
        if (other.dependency_edge_changes, other.new_helper_declarations,
                other.proof_term_nodes, candidate.identity) < (
                best_details.dependency_edge_changes, best_details.new_helper_declarations,
                best_details.proof_term_nodes, best[0].identity):
            best, best_details = (candidate, result), other
    return finish()
