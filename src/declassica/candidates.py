from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Callable


class CandidateStatus(str, Enum):
    ACCEPTED = "ACCEPTED"
    REJECTED = "REJECTED"
    UNKNOWN = "UNKNOWN"
    UNSUPPORTED = "UNSUPPORTED"


@dataclass(frozen=True)
class Candidate:
    candidate_id: str
    attempt: Callable[[], object | None]
    requires: frozenset[str] = frozenset()


@dataclass(frozen=True)
class CandidateResult:
    candidate_id: str
    status: CandidateStatus
    value: object | None = None
    reason: str | None = None


class CandidatePlanner:
    """A bounded planner that never turns local failure into infeasibility."""

    def __init__(
        self, *, max_attempts: int, capabilities: set[str] | None = None
    ) -> None:
        if max_attempts < 0:
            raise ValueError("max_attempts must be non-negative")
        self.max_attempts = max_attempts
        self.capabilities = capabilities or set()

    def run(self, candidates: list[Candidate]) -> tuple[CandidateResult, ...]:
        attempts = 0
        results = []
        for candidate in candidates:
            missing = candidate.requires - self.capabilities
            if missing:
                results.append(
                    CandidateResult(
                        candidate.candidate_id,
                        CandidateStatus.UNSUPPORTED,
                        reason=f"missing capabilities: {', '.join(sorted(missing))}",
                    )
                )
                continue
            if attempts >= self.max_attempts:
                results.append(
                    CandidateResult(
                        candidate.candidate_id,
                        CandidateStatus.UNKNOWN,
                        reason="candidate budget exhausted",
                    )
                )
                continue
            attempts += 1
            value = candidate.attempt()
            if value is None:
                results.append(
                    CandidateResult(
                        candidate.candidate_id,
                        CandidateStatus.REJECTED,
                        reason="candidate prerequisites or validation failed",
                    )
                )
            else:
                results.append(
                    CandidateResult(
                        candidate.candidate_id, CandidateStatus.ACCEPTED, value=value
                    )
                )
        return tuple(results)

