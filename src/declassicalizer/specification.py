from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class FeasibilityStatus(str, Enum):
    SUPPORTED = "SUPPORTED"
    UNKNOWN = "UNKNOWN"
    INFEASIBLE = "INFEASIBLE"


@dataclass(frozen=True)
class MandatoryCore:
    """Public facts that every accepted projection must preserve."""

    declarations: tuple[str, ...]
    public_settings: tuple[str, ...] = ()
    computation_obligations: tuple[str, ...] = ()


@dataclass(frozen=True)
class ProjectionObligation:
    """A source/target declaration correspondence within a shared core."""

    source_declaration: str
    target_declaration: str
    shared_definitions: tuple[str, ...] = ()


@dataclass(frozen=True)
class BridgeObligation:
    """The target foundation in which a projection must be justified."""

    projection: str
    target_profile: str
    permitted_foundation: tuple[str, ...] = ()


@dataclass(frozen=True)
class NonderivabilityEvidence:
    target_profile: str
    basis: str
    claim: str
    checked: bool


@dataclass(frozen=True)
class FeasibilityResult:
    status: FeasibilityStatus
    reason: str
    evidence: str | None = None


@dataclass(frozen=True)
class SpecificationModel:
    core: MandatoryCore
    projections: tuple[ProjectionObligation, ...]
    bridges: tuple[BridgeObligation, ...]

    def classify(
        self,
        *,
        verified_constructive_artifact: str | None = None,
        nonderivability: NonderivabilityEvidence | None = None,
    ) -> FeasibilityResult:
        return FeasibilityResult(
            FeasibilityStatus.UNKNOWN,
            "evidence verification is not connected; classification remains unknown",
            nonderivability.basis if nonderivability is not None else None,
        )
