"""Repeatable Topology experiment using the M3 dependency artifacts."""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import tempfile
from pathlib import Path

from .budget import RunBudget
from .inventory import inventory_source
from .project import _declaration_fingerprint, _setting_fingerprint
from .research import _compile_recursive, _query_recursive, _recursive_rocq_args
from .rocq import RocqCliAdapter, Toolchain
from .rules import eliminate_diagonal_classic, eliminate_reverse_ensemble_bijection


def verify(repository: Path, output: Path) -> None:
    catalog = repository / "cases/research/topology-diagonalization-dev/input.json"
    case = json.loads(catalog.read_text())
    m3 = repository / "artifacts/m3-natural-topology-g1"
    source = repository / case["source_root"]
    spec = case["candidate"]["root"]
    original = source / spec["path"]
    if hashlib.sha256(original.read_bytes()).hexdigest() != spec["sha256"]:
        raise ValueError("fixed Topology target has changed")
    lock = Toolchain.from_lock(repository / "toolchains/native-dev.lock.json")
    adapter = RocqCliAdapter(lock, RunBudget(180, 120, 2))
    versions = adapter.versions()
    logical = case["logical_root"]
    module = case["target_module"]
    relative_target = original.relative_to(source / "theories/ZornsLemma")
    output.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="declassicalizer-topology-") as tmp:
        target = Path(tmp)
        reused = {}
        for relative in map(Path, case["dependency_closure"]):
            if relative == relative_target:
                continue
            upstream = source / "theories/ZornsLemma" / relative
            previous = m3 / "generated" / relative
            if upstream.read_bytes() != previous.read_bytes():
                raise ValueError(f"cached dependency source differs: {relative}")
            artifact = previous.with_suffix(".vo")
            destination = (target / relative).with_suffix(".vo")
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(artifact, destination)
            reused[str(relative)] = hashlib.sha256(destination.read_bytes()).hexdigest()
        generated = target / relative_target
        adapter.budget.consume_candidate("R7")
        first = eliminate_diagonal_classic(original.read_text())
        adapter.budget.consume_candidate("R8")
        second = eliminate_reverse_ensemble_bijection(first.source)
        generated.write_text(second.source)
        before = inventory_source(original, module)
        after = inventory_source(generated, module)
        if (_declaration_fingerprint(before) != _declaration_fingerprint(after)
                or _setting_fingerprint(before) != _setting_fingerprint(after)):
            raise ValueError("public inventory differs")
        ok, diagnostic = _compile_recursive(adapter, target, logical, (str(relative_target),))
        if not ok:
            raise RuntimeError(diagnostic)
        audits = {}
        for declaration in after.declarations:
            name = declaration.id.qualified
            result = _query_recursive(
                adapter, target, logical, f"Require {module}.\nPrint Assumptions {name}.\n",
            )
            if ("Closed under the global context" not in result or "Axioms:" in result
                    or "Assumptions:" in result):
                raise RuntimeError(f"assumptions remain in {name}\n{result}")
            audits[name] = result
        rocq, *flags = _recursive_rocq_args(adapter, target, logical)
        checked = adapter._run([rocq, "check", "-silent", *flags, module])
        if checked.returncode:
            raise RuntimeError(checked.stderr)
        client = target / "client.v"
        shutil.copyfile(m3 / "client.v", client)
        replay = adapter.compile_in_workspace(client, target, flags)
        if replay.returncode:
            raise RuntimeError(replay.stderr)
        for artifact in (generated, generated.with_suffix(".vo"), generated.with_suffix(".glob"), client):
            shutil.copyfile(artifact, output / artifact.name)
        report = {
            "status": "RESEARCH_CHECKED", "toolchain": versions, "source": spec,
            "steps": [first.rule, second.rule], "dependency_artifacts_reused": reused,
            "inventory_preserved": True, "declaration_audits": audits,
            "client_exit_code": replay.returncode, "kernel_exit_code": checked.returncode,
            "client_sha256": hashlib.sha256(client.read_bytes()).hexdigest(),
            "baseline": "artifacts/m3-natural-topology-g1/result.json",
            "elapsed_seconds": adapter.budget.elapsed,
        }
        (output / "result.json").write_text(json.dumps(report, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    verify(args.repository.resolve(), args.output.resolve())


if __name__ == "__main__":
    main()
