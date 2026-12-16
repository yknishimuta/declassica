from __future__ import annotations

import argparse
import hashlib
import json
from dataclasses import asdict, dataclass
from pathlib import Path

from .budget import BudgetFailure, RunBudget
from .evidence import (
    EvidenceBinding, EvidenceLevel, EvidencePolicy, EvidenceRecord, EvidenceState,
    EvidenceRegistry, EvidenceVerifier,
)
from .rocq import RocqCliAdapter, Toolchain


class ReductionError(ValueError):
    pass


@dataclass(frozen=True)
class CoreComponent:
    declaration_id: str
    type_text: str
    universe: str
    mandatory: bool
    shared_definition: str | None = None
    forbidden_assumptions: tuple[str, ...] = ()


@dataclass(frozen=True)
class ReductionResult:
    status: str
    evidence: EvidenceRecord | None
    kernel_check: bool
    assumptions: str = ""
    diagnostics: str = ""


BRIDGE_SOURCE = r"""Theorem prop_bool_core_implies_em
  (d : Prop -> bool)
  (sound : forall P : Prop, d P = true -> P)
  (complete : forall P : Prop, P -> d P = true) :
  forall P : Prop, P \/ ~ P.
Proof.
  intro P.
  destruct (d P) eqn:Hd.
  - left. apply sound. exact Hd.
  - right. intro HP.
    pose proof (complete P HP) as Htrue.
    rewrite Hd in Htrue. discriminate.
Qed.

Definition always_false (_ : Prop) : bool := false.
Lemma always_false_not_complete :
  ~ (forall P : Prop, P -> always_false P = true).
Proof. intro H. specialize (H True I). discriminate. Qed.

Definition always_true (_ : Prop) : bool := true.
Lemma always_true_not_sound :
  ~ (forall P : Prop, always_true P = true -> P).
Proof. intro H. apply (H False eq_refl). Qed.
"""


def core_contract_digest(components: tuple[CoreComponent, ...]) -> str:
    payload = [asdict(component) for component in components]
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def _json_digest(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def load_reduction_receipt(path: Path) -> tuple[dict[str, object], EvidenceRecord]:
    value = json.loads(path.read_text())
    claimed = value.pop("receipt_sha256", None)
    if claimed != _json_digest(value):
        raise ReductionError("reduction receipt digest mismatch")
    raw = value["evidence"]
    binding = EvidenceBinding(**raw["binding"])
    record = EvidenceRecord(
        level=EvidenceLevel(raw["level"]),
        state=EvidenceState(raw["state"]),
        binding=binding,
        evidence_digest=raw["evidence_digest"],
        record_id=raw["record_id"],
        producer=raw["producer"],
    )
    EvidenceRegistry(expected_binding=binding).register(record)
    return value, record


class PropBoolReductionVerifier:
    REQUIRED_IDS = (
        "DecisionCore.d",
        "DecisionSound.sound",
        "DecisionComplete.complete",
    )

    def __init__(self, adapter: RocqCliAdapter):
        self.adapter = adapter

    def _validate_projection(self, components: tuple[CoreComponent, ...]) -> None:
        if tuple(component.declaration_id for component in components) != self.REQUIRED_IDS:
            raise ReductionError("projection must contain the three exact fully-qualified IDs")
        if not all(component.mandatory for component in components):
            raise ReductionError("optional components cannot discharge the mandatory core")
        if len({component.universe for component in components}) != 1:
            raise ReductionError("projection universe contexts do not match")
        if components[1].shared_definition != self.REQUIRED_IDS[0] or components[2].shared_definition != self.REQUIRED_IDS[0]:
            raise ReductionError("soundness and completeness do not share the exact d ID")
        if any(component.forbidden_assumptions for component in components):
            raise ReductionError("projection reaches a forbidden assumption")
        expected_types = (
            "Prop -> bool",
            "forall P, DecisionCore.d P = true -> P",
            "forall P, P -> DecisionCore.d P = true",
        )
        if tuple(component.type_text for component in components) != expected_types:
            raise ReductionError("typed projection does not match the fixed core")

    def verify(
        self,
        components: tuple[CoreComponent, ...],
        output: Path,
        *,
        contract_digest: str,
        budget: RunBudget | None = None,
    ) -> ReductionResult:
        try:
            if budget is not None:
                budget.check()
            self._validate_projection(components)
            observed_contract = core_contract_digest(components)
            if contract_digest != observed_contract:
                raise ReductionError(
                    "contract digest does not match the projected component contents"
                )
        except BudgetFailure as error:
            return ReductionResult("UNKNOWN", None, False, diagnostics=str(error))
        output.mkdir(parents=True, exist_ok=True)
        source = output / "Bridge.v"
        source.write_text(BRIDGE_SOURCE)
        adapter = RocqCliAdapter(self.adapter.toolchain, budget=budget)
        try:
            compiled = adapter.compile(source, output, "Reduction")
            if compiled.returncode:
                raise ReductionError((compiled.stderr or compiled.stdout).strip())
            inspection = adapter.inspect_declaration(
                output, "Reduction", module="Reduction.Bridge",
                declaration="Reduction.Bridge.prop_bool_core_implies_em",
            )
            if "Closed under the global context" not in inspection.assumptions:
                raise ReductionError("bridge has unexpected assumptions")
            checked = adapter.check(output, "Reduction", "Reduction.Bridge")
            if checked.returncode:
                raise ReductionError((checked.stderr or checked.stdout).strip())
        except BudgetFailure as error:
            return ReductionResult("UNKNOWN", None, False, diagnostics=str(error))

        component_payload = [asdict(component) for component in components]
        dependency_digest = hashlib.sha256(
            json.dumps(component_payload, sort_keys=True).encode()
        ).hexdigest()
        type_digest = hashlib.sha256(BRIDGE_SOURCE.encode()).hexdigest()
        binding = EvidenceBinding(
            contract_digest=contract_digest,
            target_profile="NATIVE_CIC_STRICT",
            kernel_foundation="rocq-9.3.0+stdlib-9.2.0",
            target_type_digest=type_digest,
            universes=(components[0].universe,),
            declaration_ids=self.REQUIRED_IDS,
            shared_references=(self.REQUIRED_IDS[0],),
            dependency_digest=dependency_digest,
            principle=r"forall P : Prop, P \/ ~ P",
            checker="declassicalizer-reduction-v1+rocq-check-9.3.0",
        )
        evidence = EvidenceVerifier().issue(
            EvidenceLevel.BRIDGE_CHECKED,
            binding,
            hashlib.sha256(inspection.assumptions.encode()).hexdigest(),
        )
        return ReductionResult(
            "UNKNOWN", evidence, True, assumptions=inspection.assumptions
        )



def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--contract", type=Path, required=True)
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    contract = json.loads(args.contract.read_text())
    components = tuple(CoreComponent(**item) for item in contract["components"])
    adapter = RocqCliAdapter(Toolchain.from_lock(args.toolchain))
    result = PropBoolReductionVerifier(adapter).verify(
        components, args.output, contract_digest=contract["contract_digest"]
    )
    if result.evidence is None:
        receipt = {"status": result.status, "diagnostics": result.diagnostics}
    else:
        registry = EvidenceRegistry()
        policy_results = {
            policy.value: registry.decide(result.evidence, policy).status
            for policy in EvidencePolicy
        }
        receipt = {
            "schema_version": 1,
            "status": result.status,
            "evidence_level": result.evidence.level.value,
            "evidence": {
                "level": result.evidence.level.value,
                "state": result.evidence.state.value,
                "binding": asdict(result.evidence.binding),
                "evidence_digest": result.evidence.evidence_digest,
                "record_id": result.evidence.record_id,
                "producer": result.evidence.producer,
            },
            "record_id": result.evidence.record_id,
            "binding": asdict(result.evidence.binding),
            "kernel_check": result.kernel_check,
            "assumptions": result.assumptions,
            "policy_results": policy_results,
            "infeasible_claim": False,
        }
        receipt["receipt_sha256"] = _json_digest(receipt)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    )
    print(json.dumps({"status": result.status, "receipt": str(args.output / "receipt.json")}))
    return 0 if result.evidence is not None else 2


if __name__ == "__main__":
    raise SystemExit(main())
