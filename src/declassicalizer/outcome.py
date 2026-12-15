"""Evidence admission boundary and quarantined conflict records."""
from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
import shutil

from .budget import CancelToken
from .checkpoint import atomic_json
from .evidence import EvidenceBinding, EvidencePolicy, EvidenceRecord, EvidenceRegistry


@dataclass(frozen=True)
class OutcomeScope:
    snapshot: str
    contract: str
    profile: str


def _quarantine_conflict(
    directory: Path, scope: OutcomeScope, verified: dict, obstruction: dict,
    *, candidate: Path | None = None,
) -> dict:
    """Persist two already-admitted outcomes before either is published."""
    expected = asdict(scope)
    if verified.get("scope") != expected or obstruction.get("scope") != expected:
        raise ValueError("cannot reconcile outcomes from different scopes")
    directory.mkdir(parents=True, exist_ok=False)
    if candidate is not None:
        shutil.copytree(candidate, directory / "candidate")
    result = {
        "status": "ERROR", "diagnostic_kind": "EVIDENCE_CONFLICT",
        "scope": expected, "verified": verified, "obstruction": obstruction,
    }
    atomic_json(directory / "conflict.json", result)
    return result


class StopController:
    def __init__(self, token: CancelToken):
        self.token = token
        self.reason = None
        self._obstruction = None
        self.pending: list[str] = []
        self.submitted = 0
        self.completed: list[str] = []

    def prepare(self, jobs: list[str]) -> None:
        self.pending = list(jobs)

    def begin(self) -> None:
        self.submitted += 1

    def finish(self) -> None:
        self.completed.append(self.pending.pop(0))

    def report(self) -> dict:
        return {"submitted": self.submitted, "compiled": self.completed,
                "remaining_in_current_build": self.pending}

    def admit_obstruction(
        self, record: EvidenceRecord, *, expected: EvidenceBinding, policy: EvidencePolicy,
        scope: OutcomeScope,
    ) -> bool:
        """Only an exact-profile production verifier may trigger this event."""
        if (scope.contract != expected.contract_digest or scope.profile != expected.target_profile
                or scope.snapshot != expected.dependency_digest):
            raise ValueError("obstruction must bind the full run scope")
        decision = EvidenceRegistry(expected).decide(record, policy)
        if decision.status not in {
            "INFEASIBLE_SUPPORTED", "INFEASIBLE_CERTIFIED",
        }:
            return False
        self._obstruction = {
            "scope": asdict(scope), "receipt": asdict(record),
            "decision": asdict(decision), "policy": policy.value,
        }
        self.reason = "OBSTRUCTION_ADMITTED"
        self.token.cancel()
        return True

    def guard_publication(
        self, directory: Path, scope: OutcomeScope, candidate: Path, verified: dict,
    ) -> None:
        if self._obstruction is not None:
            _quarantine_conflict(directory, scope, {"scope": asdict(scope), **verified},
                                 self._obstruction, candidate=candidate)
            raise EvidenceConflict("both outcomes are quarantined")


class EvidenceConflict(RuntimeError):
    pass
