"""WP-25 verifier for the fixed three-module prop/bool contract."""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import tempfile
from dataclasses import asdict
from pathlib import Path

from .budget import RunBudget
from .evidence import EvidenceBinding, EvidenceLevel, EvidenceVerifier
from .reduction import BRIDGE_SOURCE, ReductionError, _json_digest
from .rocq import RocqCliAdapter, Toolchain


ROOT = "DecisionFixture"
COMPONENTS = (("Decision", "d"), ("Soundness", "sound"), ("Completeness", "complete"))
IDS = tuple(f"{ROOT}.{module}.{name}" for module, name in COMPONENTS)
CONTRACT = {"profile": "NATIVE_CIC_STRICT", "required": list(IDS), "universes": []}
PRINTED_TYPES = (
    "Decision.d : forall _ : Prop, bool",
    "Soundness.sound : forall (P : Prop) (_ : @eq bool (Decision.d P) true), P",
    "Completeness.complete : forall (P : Prop) (_ : P), @eq bool (Decision.d P) true",
)

SIGNATURE = """Record FullContract : Type := {
  decision : Prop -> bool;
  soundness : forall P : Prop, decision P = true -> P;
  completeness : forall P : Prop, P -> decision P = true
}.
"""

PROJECTION = """Require Import Reduction.Signature.
Definition Core : Type :=
  { d : Prop -> bool &
    ((forall P : Prop, d P = true -> P) *
     (forall P : Prop, P -> d P = true))%type }.

Definition project (realization : FullContract) : Core :=
  existT _ (decision realization)
    (soundness realization, completeness realization).
"""

THEOREM = r"""
Theorem contract_implies_em (realization : FullContract) :
  forall P : Prop, P \/ ~ P.
Proof.
  destruct (project realization) as [d [sound complete]].
  exact (prop_bool_core_implies_em d sound complete).
Qed.

Lemma core_distinguishes_truth (realization : FullContract) :
  decision realization True = true /\ decision realization False = false.
Proof.
  split.
  - apply completeness. exact I.
  - destruct (decision realization False) eqn:H.
    + exfalso. exact (soundness realization False H).
    + reflexivity.
Qed.
"""


def _checked(result):
    if result.returncode:
        raise ReductionError(f"{result.args}\n{result.stdout}\n{result.stderr}")
    return result.stdout


def _hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_receipt(path: Path, fixture: Path, expected_receipt_digest: str) -> None:
    receipt = json.loads(path.read_text())
    claimed = receipt.pop("receipt_sha256", None)
    if claimed != expected_receipt_digest or claimed != _json_digest(receipt):
        raise ReductionError("compiled projection receipt digest mismatch")
    current_inputs = {f"{module}.v": _hash(fixture / f"{module}.v")
                      for module, _ in COMPONENTS}
    if receipt["contract"] != json.loads((fixture / "contract.json").read_text()) or (
        receipt["inputs"] != current_inputs
    ):
        raise ReductionError("compiled projection receipt belongs to a different fixture")
    observed = {item.name: _hash(item) for item in (path.parent / "isolated").iterdir()
                if item.suffix in {".v", ".vo", ".glob"}}
    if observed != receipt["artifacts"]:
        raise ReductionError("compiled projection artifacts differ")


def verify(fixture: Path, output: Path, toolchain: Toolchain) -> dict:
    contract = json.loads((fixture / "contract.json").read_text())
    if contract != CONTRACT:
        raise ReductionError("required IDs, universe context or profile differ")
    adapter = RocqCliAdapter(toolchain, RunBudget(60, 20, 0))
    versions = adapter.versions()
    output.mkdir(parents=True, exist_ok=False)
    isolated = output / "isolated"
    isolated.mkdir()
    commands = []

    def compile_file(path, root, logical, extra=()):
        result = adapter.compile(path, root, logical, extra_load_paths=extra)
        commands.append(result.args)
        _checked(result)

    for name, source in (("Signature", SIGNATURE), ("Projection", PROJECTION)):
        path = isolated / f"{name}.v"
        path.write_text(source)
        compile_file(path, isolated, "Reduction")

    inspections = {}
    inputs = {}
    # The classical artifacts live only in this disposable source environment.
    with tempfile.TemporaryDirectory(prefix="declassicalizer-source-") as tmp:
        root = Path(tmp)
        ext = ((toolchain.stdlib, "Stdlib"),)
        for (module, name), qualified, expected_type in zip(
            COMPONENTS, IDS, PRINTED_TYPES, strict=True
        ):
            filename = f"{module}.v"
            path = root / filename
            shutil.copyfile(fixture / filename, path)
            inputs[filename] = _hash(path)
            compile_file(path, root, ROOT, ext)
            about = adapter.inspect_declaration(
                root, ROOT, module=f"{ROOT}.{module}", declaration=qualified,
                extra_load_paths=ext,
            )
            # Core has no universe parameters. In particular, reject newly
            # introduced named universe instances even if they can instantiate.
            if f"Expands to: Constant {qualified}\n" not in about.about:
                raise ReductionError(f"compiled ID mismatch for {qualified}")
            if "is not universe polymorphic" not in about.about:
                raise ReductionError(f"unexpected universe context for {qualified}")
            # Additional syntactic identity check alongside the kernel-typed
            # constructor probe. Convertibility alone could accept an alias.
            printed = about.about.split("Skipping rcfile loading.\n", 1)[-1]
            printed = printed.split("\n\n", 1)[0]
            if " ".join(printed.split()) != expected_type:
                raise ReductionError(f"unexpected declaration type for {qualified}")
            refs = adapter.compiled_references(path.with_suffix(".glob"))
            references = sorted({
                ref.target.qualified for ref in refs
                if ref.source is not None and ref.source.qualified == qualified
            })
            # The type probes below give convertibility. Restrict the fixture
            # additionally to a direct reference to the shared constant in
            # each theorem header, rather than an extensionally equal alias.
            if name != "d":
                expected = f"{ROOT}.Decision"
                header = path.read_bytes().split(b"Proof.", 1)[0]
                if not any(
                    ref.target.module == expected and ref.target.name == "d"
                    and ref.start < len(header)
                    and ref.source is not None and ref.source.qualified == qualified
                    for ref in refs
                ):
                    raise ReductionError(f"missing direct shared d reference in {qualified}")
            inspections[qualified] = {
                "about": about.about, "assumptions": about.assumptions,
                "references": references, "artifact_sha256": _hash(path.with_suffix(".vo")),
            }

        probe = root / "Bind.v"
        probe.write_text("Require Reduction.Signature.\n" + "".join(
            f"Require {ROOT}.{module}.\n" for module, _ in COMPONENTS
        ) + f"""Definition source_contract : Reduction.Signature.FullContract :=
  @Reduction.Signature.Build_FullContract {IDS[0]} {IDS[1]} {IDS[2]}.
""")
        compile_file(probe, root, ROOT, (*ext, (isolated, "Reduction")))

    bridge = isolated / "Bridge.v"
    bridge.write_text("Require Import Reduction.Signature Reduction.Projection.\n"
                      + BRIDGE_SOURCE + THEOREM)
    compile_file(bridge, isolated, "Reduction")
    checked = adapter.check_many(
        isolated, "Reduction", ("Reduction.Projection", "Reduction.Bridge"),
    )
    commands.append(checked.args)
    _checked(checked)
    audits = {}
    for module, name in (("Projection", "project"), ("Bridge", "contract_implies_em"),
                         ("Bridge", "core_distinguishes_truth")):
        result = adapter.inspect_declaration(
            isolated, "Reduction", module=f"Reduction.{module}",
            declaration=f"Reduction.{module}.{name}",
        )
        if (result.assumptions.count("Closed under the global context") != 1
                or "Axioms:" in result.assumptions or "Assumptions:" in result.assumptions):
            raise ReductionError(f"unexpected assumptions in {name}")
        audits[name] = {"about": result.about, "assumptions": result.assumptions}

    artifacts = {path.name: _hash(path) for path in isolated.iterdir()
                 if path.suffix in {".v", ".vo", ".glob"}}
    evidence = EvidenceVerifier().issue(EvidenceLevel.BRIDGE_CHECKED, EvidenceBinding(
        contract_digest=_json_digest(contract), target_profile=contract["profile"],
        kernel_foundation=_json_digest(versions), target_type_digest=_json_digest(audits),
        universes=(), declaration_ids=IDS, shared_references=(IDS[0],),
        dependency_digest=_json_digest(inputs), principle=r"forall P : Prop, P \/ ~ P",
        checker="compiled-projection-v1",
    ), _json_digest({"artifacts": artifacts, "source": inspections, "audits": audits}))
    receipt = {
        "status": "UNKNOWN", "contract": contract, "inputs": inputs, "toolchain": versions,
        "source_inspections": inspections, "isolated_audits": audits,
        "kernel_exit_code": checked.returncode, "evidence": asdict(evidence),
        "artifacts": artifacts, "commands": commands,
    }
    receipt["receipt_sha256"] = _json_digest(receipt)
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixture", type=Path, required=True)
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    receipt = verify(args.fixture, args.output.resolve(), Toolchain.from_lock(args.toolchain))
    print(receipt["status"], receipt["evidence"]["level"].value)


if __name__ == "__main__":
    main()
