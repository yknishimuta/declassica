"""Frozen external evaluation entry points and the MathComp boot probe."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

from .budget import BudgetFailure, RunBudget
from .checkpoint import atomic_json
from .package_probe import package_probe
from .project import _sha256
from .rocq import RocqCliAdapter, Toolchain
from .toolchain_lock import validate_installation
from .isolation import require_run_destination
from .source_identity import source_commit


def run_fixed(repository: Path, case_id: str, archive: Path, output: Path, strategy: str,
              *, toolchain_lock: Path | None = None) -> dict:
    if case_id not in {"stdpp-package", "mathcomp-boot-core", "mathcomp-boot-hb", "mathcomp-package"}:
        raise ValueError("case has no frozen evaluation entry point")
    plan_path = repository / "cases/evaluation" / f"{case_id}.json"
    plan = json.loads(plan_path.read_text())
    if strategy != plan["strategy"]:
        raise ValueError("strategy differs from the frozen evaluation plan")
    catalog_path = repository / "docs/baseline/references/cases.json"
    source_registry = json.loads((repository / "docs/baseline/references/sources.lock.json").read_text())
    source = next(item for item in source_registry["sources"] if item["id"] == plan["source_id"])
    if _sha256(archive) != source["archive_sha256"] or source["commit"] != plan["source_commit"]:
        raise ValueError("source archive or commit differs from the fixed corpus")
    lock = toolchain_lock or repository / "toolchains/native-dev.lock.json"
    lock_data = json.loads(lock.read_text())
    if toolchain_lock is not None:
        validate_installation(lock_data)
    toolchain = Toolchain.from_lock(lock)
    output = require_run_destination(output, (toolchain.prefix, repository / "artifacts", archive))
    budget = RunBudget(**{key: plan["budget"][key]
                         for key in ("run_seconds", "command_seconds", "candidate_attempts")})
    adapter = RocqCliAdapter(toolchain, budget)
    versions = adapter.versions()
    head = source_commit(repository)
    if head is None:
        raise ValueError("commit the transformer or use a verified release snapshot")
    if (repository / ".git").exists() and subprocess.check_output(
        ["git", "status", "--porcelain", "--", "cases/evaluation", "docs/baseline/references"],
        cwd=repository, text=True,
    ).strip():
        raise ValueError("commit the frozen evaluation plans and metadata before execution")
    output.mkdir(parents=True, exist_ok=False)
    with tarfile.open(archive, "r:gz") as tar:
        def member(name: str) -> bytes:
            stream = tar.extractfile(f"{source['archive_prefix']}/{name}")
            if stream is None:
                raise ValueError(f"missing frozen archive member: {name}")
            return stream.read()

        if case_id in {"stdpp-package", "mathcomp-package"}:
            catalog = json.loads(catalog_path.read_text())
            files = next(item["target_files"] for item in catalog["cases"] if item["id"] == case_id)
            clients = {name: member(name) for name in plan["clients"]}
        else:
            files = plan["files"]
            clients = {"client.v": (repository / plan["client"]).read_bytes()}
        sources = {name: member(name) for name in files}
        if len(sources) != plan["target_file_count"]:
            raise ValueError("target scope differs")
        binding = {
            "case_id": case_id, "strategy": strategy, "classification": plan["split"],
            "toolchain": versions, "toolchain_sha256": _sha256(lock),
            "installation_sha256": lock_data.get("installation_sha256"),
            "profile_sha256": _sha256(repository / "docs/baseline/references/target_profiles.json"),
            "profile": plan["profile"], "transformer_commit": head,
            "project_file_count": len(sources), "plan": plan,
            "snapshot": {
                "contract": _sha256(plan_path), "source_commit": source["commit"],
                "archive": source["archive_sha256"], "catalog": _sha256(catalog_path),
                "sources": _hash_contents(sources), "clients": _hash_contents(clients),
            },
        }
        if case_id == "stdpp-package" and toolchain_lock is not None:
            freeze_path = repository / "cases/evaluation/stdpp-freeze.json"
            previous = json.loads(freeze_path.read_text())
            inputs = {key: value for key, value in binding["snapshot"].items() if key != "catalog"}
            if inputs != previous["snapshot"] or any(
                binding[key] != previous[key] for key in ("profile", "strategy", "plan")
            ):
                raise ValueError("external inputs differ from the original holdout freeze")
            binding["holdout_history"] = {
                "scope_freeze_sha256": _sha256(freeze_path),
                "proof_rule_sources_unchanged": all(
                    _sha256(repository / "src/declassica" / Path(path).relative_to("src/declassicalizer")) == digest
                    for path, digest in previous["proof_rule_sha256"].items()
                ),
                "evaluation_path_changed": True,
                "target_specific_adjustments": plan["adjustments"],
            }
        atomic_json(output / "frozen-input.json", binding)
        ltac2 = toolchain.prefix / "lib/coq/user-contrib/Ltac2"
        if case_id == "stdpp-package":
            opam = member("rocq-stdpp.opam").decode()
            if '< "9.3~"' in opam and toolchain_lock and re.fullmatch(r"9\.[012]\.\d+", versions["rocq"]):
                result = package_probe(adapter, output, binding, sources, clients, "stdpp",
                                       ((ltac2, "Ltac2"),), installation_lock=lock_data)
            else:
                result = {"status": "UNSUPPORTED", "phase": "preflight",
                          "outcome": "baseline_unavailable", "conversion_attempted": False,
                          "reason": "fixed stdpp metadata excludes the selected native environment",
                          "compiled": False, "verified": False}
        elif case_id in {"mathcomp-boot-hb", "mathcomp-package"}:
            contrib = toolchain.prefix / "lib/coq/user-contrib"
            plugins = tuple((contrib / name, name) for name in ("HB", "elpi", "elpi_elpi", "Ltac2"))
            if toolchain_lock and all(path.is_dir() for path, _ in plugins):
                result = package_probe(adapter, output, binding, sources, clients, "mathcomp", plugins,
                                       recursive_project=case_id == "mathcomp-package", installation_lock=lock_data)
            else:
                result = {"status": "UNSUPPORTED", "phase": "preflight",
                          "outcome": "baseline_unavailable", "conversion_attempted": False,
                          "reason": "requires an isolated lock containing HB and Elpi"}
        else:
            with tempfile.TemporaryDirectory(prefix="declassica-mathcomp-") as tmp:
                root = Path(tmp).resolve()
                try:
                    result = _compile_boot(adapter, root, sources, clients["client.v"])
                except BudgetFailure as error:
                    result = {"status": "UNKNOWN", "phase": error.status, "reason": str(error)}
        result = {**binding, **result, "budget": {
            **plan["budget"], "candidate_attempt_count": budget.candidate_attempt_count,
            "elapsed_seconds": budget.elapsed, "stage_seconds": budget.stage_seconds,
        }}
        atomic_json(output / "result.json", result)
        return result


def _hash_contents(files: dict[str, bytes]) -> dict[str, str]:
    return {key: hashlib.sha256(data).hexdigest() for key, data in files.items()}


def _compile_boot(adapter, root: Path, sources: dict[str, bytes], client_source: bytes) -> dict:
    commands, diagnostics = [], []
    theories = root / "theories"
    theories.mkdir()
    with adapter.budget.stage("target_build"):
        for relative, data in sources.items():
            path = theories / Path(relative).name
            path.write_bytes(data)
            proc = adapter.compile(path, theories, "mathcomp")
            commands.append(proc.args)
            diagnostics.append(proc.stdout + proc.stderr)
            if proc.returncode:
                return {"status": "UNSUPPORTED", "phase": relative,
                        "commands": commands, "diagnostics": diagnostics}
    client = root / "Client.v"
    client.write_bytes(client_source)
    with adapter.budget.stage("clients"):
        proc = adapter.compile(client, root, "Probe", extra_load_paths=((theories, "mathcomp"),))
    commands.append(proc.args)
    diagnostics.append(proc.stdout + proc.stderr)
    audit_ok = proc.stdout.count("Closed under the global context") == 2
    if proc.returncode or not audit_ok:
        return {"status": "UNKNOWN", "phase": "client", "commands": commands,
                "diagnostics": diagnostics}
    with adapter.budget.stage("kernel_check"):
        checked = adapter.check(root, "Probe", "Probe.Client",
                                extra_load_paths=((theories, "mathcomp"),))
    commands.append(checked.args)
    diagnostics.append(checked.stdout + checked.stderr)
    return {"status": "UNSUPPORTED", "phase": "full_boot_capability",
            "commands": commands, "diagnostics": diagnostics,
            "boot_core_build": "PASS", "client_assumption_audit": "PASS",
            "client_kernel_check": "PASS" if checked.returncode == 0 else "FAIL",
            "verified": False, "reason": "HB and full-boot public inventory support are pending"}
