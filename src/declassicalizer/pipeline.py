from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path

from .contract import validate_contract
from .finalizer import GenerationManifest, atomic_publish
from .isolation import require_run_destination
from .rocq import RocqCliAdapter
from .run import EventJournal, RunWorkspace
from .source_identity import source_commit
from .transform import eliminate_redundant_em, validate_classical_delta


class PipelineError(RuntimeError):
    pass


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def normalize_repl_output(output: str) -> str:
    return "\n".join(
        line
        for line in output.splitlines()
        if not line.startswith("Welcome to Rocq") and line != "Skipping rcfile loading."
    ).strip()


def diagnostic_text(output: str) -> str:
    return "\n".join(line.rstrip() for line in output.splitlines()) + "\n"


class Pipeline:
    def __init__(self, repository: Path, adapter: RocqCliAdapter):
        self.repository = repository.resolve()
        self.adapter = adapter

    def _require_success(self, label: str, result) -> None:
        if result.returncode:
            raise PipelineError(f"{label} failed:\n{result.stdout}\n{result.stderr}")

    def _query_contract(
        self,
        theories: Path,
        declarations: tuple[str, ...],
        *,
        ambient_stdlib: bool = False,
    ) -> tuple[str, str]:
        type_commands = ["From Stdlib.Bool Require Import DecBool.", "Set Printing Universes.", "Set Printing All."]
        type_commands.extend(f"Check @{name}." for name in declarations)
        query = (
            self.adapter.query_with_ambient_stdlib
            if ambient_stdlib
            else self.adapter.query
        )
        types = query(theories, "Stdlib", "\n".join(type_commands) + "\n")
        self._require_success("contract type query", types)
        assumption_commands = ["From Stdlib.Bool Require Import DecBool."]
        assumption_commands.extend(f"Print Assumptions {name}." for name in declarations)
        assumptions = query(theories, "Stdlib", "\n".join(assumption_commands) + "\n")
        self._require_success("assumption query", assumptions)
        return types.stdout, assumptions.stdout

    def run(self, activation_path: Path, run_root: Path, *, strategy: str) -> dict[str, object]:
        if strategy not in {"identity", "redundant-em"}:
            raise PipelineError(f"unsupported strategy: {strategy}")
        activation = json.loads(activation_path.read_text())
        source = (self.repository / activation["source"]["path"]).resolve()
        caller_client = self.repository / activation["client"]
        run_root = require_run_destination(run_root, (self.adapter.toolchain.prefix, self.repository / "artifacts",
                                                     source, caller_client))
        run_root.mkdir(parents=True)
        workspace = RunWorkspace.create(run_root)
        journal = EventJournal(workspace.events)
        journal.append("CREATED", {"case_id": activation["case_id"]})
        expected_source_hash = activation["source"]["sha256"]
        if sha256(source) != expected_source_hash:
            raise PipelineError("source snapshot hash mismatch")
        contract_path = activation_path.with_name("contract.json")
        inventory = validate_contract(contract_path, source)
        journal.append("RUNNING", {"obligation_origin": "REQUIRED_INTERFACE"})

        baseline_theories = run_root / "baseline/theories"
        baseline_source = baseline_theories / "Bool/DecBool.v"
        baseline_source.parent.mkdir(parents=True)
        shutil.copy2(source, baseline_source)
        if strategy == "redundant-em":
            baseline_compile = self.adapter.compile_with_ambient_stdlib(
                baseline_source, baseline_theories, "Stdlib"
            )
        else:
            baseline_compile = self.adapter.compile(baseline_source, baseline_theories, "Stdlib")
        self._require_success("baseline compile", baseline_compile)
        baseline_types, baseline_assumptions = self._query_contract(
            baseline_theories,
            inventory.declarations,
            ambient_stdlib=strategy == "redundant-em",
        )
        (workspace.diagnostics / "baseline.types.txt").write_text(diagnostic_text(baseline_types))
        (workspace.diagnostics / "baseline.assumptions.txt").write_text(
            diagnostic_text(baseline_assumptions)
        )

        target_theories = workspace.staging / "theories"
        generated = target_theories / "Bool/DecBool.v"
        generated.parent.mkdir(parents=True)
        if strategy == "identity":
            shutil.copy2(source, generated)
            rewrite_count = 0
        else:
            transformed, rewrite_count = eliminate_redundant_em(source.read_text())
            generated.write_text(transformed)
        target_compile = self.adapter.compile(generated, target_theories, "Stdlib")
        self._require_success("generated source compile", target_compile)
        target_types, target_assumptions = self._query_contract(target_theories, inventory.declarations)
        (workspace.diagnostics / "target.types.txt").write_text(diagnostic_text(target_types))
        (workspace.diagnostics / "target.assumptions.txt").write_text(
            diagnostic_text(target_assumptions)
        )

        client_root = workspace.staging / "client"
        client = client_root / "Client.v"
        client.parent.mkdir(parents=True)
        shutil.copy2(caller_client, client)
        client_compile = self.adapter.compile(
            client,
            client_root,
            "Client",
            extra_load_paths=((target_theories, "Stdlib"),),
        )
        self._require_success("fixed client replay", client_compile)
        checked = self.adapter._run([str(self.adapter.toolchain.bin / "rocq"), "check", "-o",
                                    *self.adapter._load_path(target_theories, "Stdlib", ((client_root, "Client"),)),
                                    "Stdlib.Bool.DecBool", "Client.Client"], write_root=workspace.staging)
        self._require_success("kernel artifact check", checked)
        from .package_probe import checked_origins, context_clear
        trace = checked.stdout + checked.stderr
        origins = checked_origins(trace, {"candidate": workspace.staging,
                                          "Corelib": self.adapter.toolchain.corelib})
        if not context_clear(trace) or not {"candidate/theories/Bool/DecBool.vo", "candidate/client/Client.vo"} <= origins.keys():
            raise PipelineError("kernel context or compiled artifact origins are incomplete")
        (workspace.diagnostics / "target.kernel.txt").write_text(diagnostic_text(trace))

        if normalize_repl_output(baseline_types) != normalize_repl_output(target_types):
            raise PipelineError("kernel-elaborated public types differ")
        if "Axioms:" in target_assumptions or "Assumptions:" in target_assumptions:
            raise PipelineError("target contains global assumptions")
        forbidden_tokens = ("Admitted.", "admit.", "Axiom ")
        if any(token in generated.read_text() for token in forbidden_tokens):
            raise PipelineError("generated source contains a proof hole or new axiom")
        validate_contract(contract_path, generated)
        removed_classical: list[str] = []
        if strategy == "redundant-em":
            removed_classical = validate_classical_delta(
                baseline_assumptions, target_assumptions
            )

        generated_vo = generated.with_suffix(".vo")
        load_paths = [str(self.adapter.toolchain.corelib), str(target_theories)]
        gates = {
            "G-TYPE": {"status": "PASS", "typed_manifest_sha256": hashlib.sha256(target_types.encode()).hexdigest()},
            "G-ASSUMPTIONS": {"status": "PASS", "audit_sha256": hashlib.sha256(target_assumptions.encode()).hexdigest()},
            "G-COMPLETE": {"status": "PASS", "kernel_check": "rocq check"},
            "G-REPLAY": {"status": "PASS", "client_vo_sha256": sha256(client.with_suffix(".vo"))},
            "G-COVERAGE": {"status": "PASS", "declarations": list(inventory.declarations), "metadata": list(inventory.metadata)},
            "G-CLOSURE": {"status": "PASS", "load_paths": load_paths, "artifact_sha256": sha256(generated_vo),
                          "actual_dependencies": origins},
            "G-COMPUTATION": {"status": "PASS", "obligations": ["ifdec_left_branch_definitional", "ifdec_right_branch_definitional"]},
        }

        toolchain_lock = sha256(self.repository / "toolchains/native-dev.lock.json")
        versions = self.adapter.versions()
        checker = {"pipeline": sha256(Path(__file__))}
        if commit := source_commit(self.repository):
            checker["commit"] = commit
        manifest = GenerationManifest.create(
            case_id=activation["case_id"], contract_sha256=sha256(contract_path),
            profile_sha256=sha256(self.repository / "docs/baseline/references/target_profiles.json"),
            environment={**versions, "lock_sha256": toolchain_lock}, dependencies=origins,
            inputs={"DecBool.v": sha256(source)}, clients={"Client.v": sha256(caller_client)},
            generated={str(p.relative_to(workspace.staging)): sha256(p)
                       for p in workspace.staging.rglob("*") if p.is_file()}, checker=checker,
        )
        atomic_publish(workspace.staging, run_root / "publication", manifest, evidence={"gates": gates})
        workspace.accepted.symlink_to(Path("publication/current/accepted"), target_is_directory=True)
        result = {
            "schema_version": 1,
            "case_id": activation["case_id"],
            "status": "VERIFIED",
            "strategy": strategy,
            "source_sha256": sha256(source),
            "generated_source_sha256": sha256(generated),
            "snapshot": {
                "source": sha256(source),
                "contract": sha256(contract_path),
                "client": sha256(self.repository / activation["client"]),
                "toolchain_lock": toolchain_lock,
                "profile": activation["profile"],
            },
            "toolchain": versions,
            "receipt": "publication/current/receipt.json",
            "generation": manifest.as_dict(),
            "rewrite_count": rewrite_count,
            "reference_solution_accessed": False,
            "classical_dependency_diff": {
                "before_contains_classic": "classic" in baseline_assumptions,
                "after_contains_classic": "classic" in target_assumptions,
                "removed": removed_classical,
            },
            "commands": [
                list(baseline_compile.args),
                list(target_compile.args),
                list(checked.args),
                list(client_compile.args),
            ],
            "gates": gates,
            "verification_scope": "project_verified: activated stdlib-single-decbool case only",
        }
        (run_root / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        journal.append("TERMINAL", {"status": "VERIFIED"})
        return result
