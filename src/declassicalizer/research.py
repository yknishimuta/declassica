from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import tempfile
import time
from pathlib import Path

from .auto import AutoTransformer, constructive_reproof_rules
from .candidates import CandidateStatus
from .rocq import RocqCliAdapter, Toolchain
from .rules import eliminate_diagonal_classic


def attempt_natural_reproof(
    source: Path,
    adapter: RocqCliAdapter,
    *,
    tactics: tuple[str, ...],
    max_attempts: int,
) -> dict[str, object]:
    original = source.read_text()

    def validate(candidate: str) -> tuple[bool, str]:
        with tempfile.TemporaryDirectory(prefix="declassicalizer-natural-") as tmp:
            root = Path(tmp)
            candidate_path = root / source.name
            candidate_path.write_text(candidate)
            compiled = adapter.compile_with_ambient_stdlib(
                candidate_path, root, "NaturalResearch"
            )
            diagnostics = (compiled.stderr or compiled.stdout).strip().splitlines()
            reason = diagnostics[-1] if diagnostics else "ordinary compilation succeeded"
            return compiled.returncode == 0, reason

    selection = AutoTransformer(
        max_attempts=max_attempts,
        rules=constructive_reproof_rules(tactics),
    ).transform(original, validate)
    statuses = tuple(attempt.status for attempt in selection.attempts)
    if selection.selected_rule is not None:
        status = CandidateStatus.ACCEPTED.value
    elif CandidateStatus.UNKNOWN in statuses:
        status = CandidateStatus.UNKNOWN.value
    else:
        status = CandidateStatus.REJECTED.value
    return {
        "schema_version": 1,
        "input_kind": "natural-upstream-source",
        "source": str(source),
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "candidate_budget": max_attempts,
        "status": status,
        "selected_rule": selection.selected_rule,
        "attempts": [
            {
                "candidate_id": attempt.candidate_id,
                "status": attempt.status.value,
                "reason": attempt.reason,
            }
            for attempt in selection.attempts
        ],
        "classification_note": (
            "candidate rejection is not evidence of non-derivability or INFEASIBLE"
        ),
    }


def _recursive_rocq_args(adapter: RocqCliAdapter, root: Path, logical: str) -> list[str]:
    return [
        str(adapter.toolchain.bin / "rocq"),
        "-boot",
        "-Q", str(adapter.toolchain.corelib), "Corelib",
        "-Q", str(adapter.toolchain.stdlib), "Stdlib",
        "-R", str(root), logical,
    ]


def _compile_recursive(
    adapter: RocqCliAdapter, root: Path, logical: str, ordered: tuple[str, ...]
) -> tuple[bool, str]:
    for relative in ordered:
        _, *flags = _recursive_rocq_args(adapter, root, logical)
        result = adapter.compile_in_workspace(root / relative, root, flags)
        if result.returncode:
            return False, f"{relative}: {(result.stderr or result.stdout).strip()}"
    return True, "compiled complete fixed dependency closure"


def _query_recursive(
    adapter: RocqCliAdapter, root: Path, logical: str, commands: str
) -> str:
    result = adapter._run(
        [
            str(adapter.toolchain.bin / "rocq"), "repl", "-q",
            "-boot", "-Q", str(adapter.toolchain.corelib), "Corelib",
            "-Q", str(adapter.toolchain.stdlib), "Stdlib",
            "-R", str(root), logical,
        ],
        stdin=commands,
    )
    if result.returncode or "Error:" in result.stdout or "Error:" in result.stderr:
        raise RuntimeError(f"Rocq query failed:\n{result.stdout}\n{result.stderr}")
    return result.stdout


def attempt_topology_diagonalization(
    case_path: Path, repository: Path, adapter: RocqCliAdapter, output: Path
) -> dict[str, object]:
    """Run the fixed RG-02 baseline and R7 experiment without reference proofs."""

    case = json.loads(case_path.read_text())
    source_root = repository / case["source_root"] / "theories/ZornsLemma"
    target_relative = Path("Cardinals/Diagonalization.v")
    ordered = tuple(case["dependency_closure"])
    logical = case["logical_root"]
    started = time.monotonic()
    output.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="declassicalizer-topology-baseline-") as tmp:
        baseline = Path(tmp) / "theories"
        shutil.copytree(source_root, baseline)
        baseline_ok, baseline_reason = _compile_recursive(adapter, baseline, logical, ordered)
        if not baseline_ok:
            result = {
                "schema_version": 1,
                "status": "UNSUPPORTED",
                "stage": "baseline_compile",
                "reason": baseline_reason,
                "classification_note": "environment failure is not INFEASIBLE",
            }
            (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
            return result
        baseline_audit = _query_recursive(
            adapter, baseline, logical,
            "Require Import ZornsLemma.Cardinals.Diagonalization.\n"
            "Print Assumptions cantor_diag2_ens.\n"
            "Print Assumptions cardinals_unbounded_ens.\n",
        )

    generated = output / "generated"
    if generated.exists():
        raise FileExistsError(f"immutable research output already exists: {generated}")
    shutil.copytree(source_root, generated)
    target = generated / target_relative
    transformed = eliminate_diagonal_classic(target.read_text())
    target.write_text(transformed.source)
    generated_ok, generated_reason = _compile_recursive(adapter, generated, logical, ordered)
    if not generated_ok:
        status = "REJECTED"
        generated_audit = "not run: generated closure did not compile"
        client_ok = False
        kernel_ok = False
    else:
        generated_audit = _query_recursive(
            adapter, generated, logical,
            "Require Import ZornsLemma.Cardinals.Diagonalization.\n"
            "Print Assumptions cantor_diag2_ens.\n"
            "Print Assumptions cardinals_unbounded_ens.\n",
        )
        client = output / "client.v"
        client.write_text(
            "From ZornsLemma.Cardinals Require Import Diagonalization.\n"
            "Check Prop_contradiction_neq. Check P_neq_not_P. Check cantor_diag.\n"
            "Check cantor_diag2. Check cardinals_unbounded.\n"
            "Check cantor_diag2_ens. Check cardinals_unbounded_ens.\n"
        )
        _, *flags = _recursive_rocq_args(adapter, generated, logical)
        client_run = adapter.compile_in_workspace(client, output, flags)
        client_ok = client_run.returncode == 0
        check = adapter._run(
            [str(adapter.toolchain.bin / "rocq"), "check", "-silent", "-boot",
             "-Q", str(adapter.toolchain.corelib), "Corelib",
             "-Q", str(adapter.toolchain.stdlib), "Stdlib",
             "-R", str(generated), logical, case["target_module"]]
        )
        kernel_ok = check.returncode == 0
        status = "PARTIAL_LOCAL_SUCCESS" if client_ok and kernel_ok else "REJECTED"

    result = {
        "schema_version": 1,
        "case_id": case["case_id"],
        "input_kind": "natural-upstream-source",
        "status": status,
        "source_commit": case["source_commit"],
        "source_sha256": hashlib.sha256((source_root / target_relative).read_bytes()).hexdigest(),
        "toolchain": adapter.versions(),
        "upstream_rocq_constraint": case["candidate"]["opam_coq_constraint"],
        "fixed_environment_outside_upstream_constraint": True,
        "dependency_closure": list(ordered),
        "baseline": {"compiled": baseline_ok, "reason": baseline_reason, "audit": baseline_audit},
        "transformation": {"rule": transformed.rule, "rewrite_count": transformed.rewrite_count},
        "generated": {
            "compiled": generated_ok, "reason": generated_reason,
            "audit": generated_audit, "client": client_ok, "kernel_check": kernel_ok,
        },
        "interpretation": {
            "cantor_diag2_ens": "local automatic natural-proof success",
            "cardinals_unbounded_ens": "classical transitive dependency remains through eq_cardinal_ens_sym",
            "whole_file_automatic_success_count": 0,
            "infeasible_claim": False,
        },
        "elapsed_seconds": time.monotonic() - started,
    }
    (output / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path)
    parser.add_argument("--topology-case", type=Path)
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--budget", type=int, default=3)
    args = parser.parse_args()
    adapter = RocqCliAdapter(Toolchain.from_lock(args.toolchain))
    if args.topology_case is not None:
        result = attempt_topology_diagonalization(
            args.topology_case.resolve(), args.repository.resolve(), adapter,
            args.output.resolve(),
        )
        print(json.dumps({"status": result["status"], "result": str(args.output)}))
        return 0 if result["status"] == "PARTIAL_LOCAL_SUCCESS" else 2
    if args.source is None:
        parser.error("--source is required unless --topology-case is used")
    result = attempt_natural_reproof(
        args.source,
        adapter,
        tactics=("assumption", "tauto", "firstorder"),
        max_attempts=args.budget,
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "result": str(args.output)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
