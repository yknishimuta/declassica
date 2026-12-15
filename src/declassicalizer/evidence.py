from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from enum import Enum


class EvidenceLevel(str, Enum):
    CANDIDATE = "CANDIDATE"
    BRIDGE_CHECKED = "BRIDGE_CHECKED"
    SUPPORTED = "SUPPORTED"
    CERTIFIED = "CERTIFIED"


class EvidenceState(str, Enum):
    DRAFT = "DRAFT"
    ACTIVE = "ACTIVE"
    REVOKED = "REVOKED"


class EvidencePolicy(str, Enum):
    CERTIFIED_OR_SUPPORTED = "certified_or_supported"
    CERTIFIED_ONLY = "certified_only"


@dataclass(frozen=True)
class EvidenceBinding:
    contract_digest: str
    target_profile: str
    kernel_foundation: str
    target_type_digest: str
    universes: tuple[str, ...]
    declaration_ids: tuple[str, ...]
    shared_references: tuple[str, ...]
    dependency_digest: str
    principle: str
    checker: str


@dataclass(frozen=True)
class EvidenceRecord:
    level: EvidenceLevel
    state: EvidenceState
    binding: EvidenceBinding
    evidence_digest: str
    record_id: str
    producer: str = "EvidenceVerifier"

    @classmethod
    def from_external_json(cls, data: dict[str, object], binding: EvidenceBinding):
        raise ValueError(
            "external checked/PASS fields cannot mint verifier-produced evidence"
        )


@dataclass(frozen=True)
class EvidenceDecision:
    status: str
    level: EvidenceLevel
    reason: str


def _record_digest(
    level: EvidenceLevel, binding: EvidenceBinding, evidence_digest: str
) -> str:
    payload = {
        "schema_version": 1,
        "level": level.value,
        "binding": asdict(binding),
        "evidence_digest": evidence_digest,
        "producer": "EvidenceVerifier",
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


class EvidenceVerifier:
    """The only constructor for active evidence accepted by the registry."""

    def issue(
        self, level: EvidenceLevel, binding: EvidenceBinding, evidence_digest: str
    ) -> EvidenceRecord:
        if level not in {EvidenceLevel.CANDIDATE, EvidenceLevel.BRIDGE_CHECKED}:
            raise ValueError(
                "SUPPORTED/CERTIFIED issuance requires an unimplemented "
                "nonderivability applicability verifier"
            )
        required_strings = (
            binding.contract_digest,
            binding.target_profile,
            binding.kernel_foundation,
            binding.target_type_digest,
            binding.dependency_digest,
            binding.principle,
            binding.checker,
        )
        if (
            not evidence_digest
            or not all(required_strings)
            or not binding.declaration_ids
        ):
            raise ValueError("evidence and every required exact binding are required")
        return EvidenceRecord(
            level=level,
            state=EvidenceState.ACTIVE,
            binding=binding,
            evidence_digest=evidence_digest,
            record_id=_record_digest(level, binding, evidence_digest),
        )


class EvidenceRegistry:
    def __init__(self, expected_binding: EvidenceBinding | None = None):
        self.expected_binding = expected_binding
        self._records: dict[str, EvidenceRecord] = {}

    @property
    def records(self) -> tuple[EvidenceRecord, ...]:
        return tuple(self._records.values())

    def _validate(self, record: EvidenceRecord) -> None:
        if record.level in {EvidenceLevel.SUPPORTED, EvidenceLevel.CERTIFIED}:
            raise ValueError("no native nonderivability applicability verifier is registered")
        if record.state is not EvidenceState.ACTIVE:
            raise ValueError("draft or revoked evidence is not active")
        if record.producer != "EvidenceVerifier":
            raise ValueError("evidence was not produced by the verifier")
        expected_id = _record_digest(
            record.level, record.binding, record.evidence_digest
        )
        if record.record_id != expected_id:
            raise ValueError("evidence record digest does not match its contents")
        if self.expected_binding is not None and record.binding != self.expected_binding:
            raise ValueError("evidence is bound to a different contract or foundation")

    def register(self, record: EvidenceRecord) -> None:
        self._validate(record)
        self._records[record.record_id] = record

    def get(self, record_id: str) -> EvidenceRecord:
        return self._records[record_id]

    def decide(
        self, record: EvidenceRecord, policy: EvidencePolicy
    ) -> EvidenceDecision:
        self._validate(record)
        return EvidenceDecision(
            "UNKNOWN", record.level,
            f"no applicable nonderivability evidence under {policy.value}",
        )
