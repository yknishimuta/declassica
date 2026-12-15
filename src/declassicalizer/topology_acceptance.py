"""Seven-gate acceptance of the fixed RG-02 development file."""
from __future__ import annotations

import argparse
import json
import re
import shutil
import tarfile
import tempfile
from pathlib import Path

from .budget import RunBudget
from .finalizer import GenerationManifest, atomic_publish
from .isolation import require_run_destination
from .inventory import inventory_source
from .project import _declaration_fingerprint, _setting_fingerprint, _sha256
from .research import _compile_recursive, _query_recursive, _recursive_rocq_args
from .rocq import RocqCliAdapter, Toolchain
from .source_identity import source_commit
from .rules import eliminate_diagonal_classic, eliminate_reverse_ensemble_bijection
from .universes import public_relations, require_equal_public_universes, restore_public_universes


_universe_relations = public_relations


def accept(repository: Path, output: Path, *, archive: Path, toolchain_lock: Path | None = None) -> Path:
    case_path = repository / "cases/research/topology-diagonalization-dev/input.json"
    case = json.loads(case_path.read_text())
    relative = Path("Cardinals/Diagonalization.v")
    logical, module = case["logical_root"], case["target_module"]
    lock = toolchain_lock or repository / "toolchains/native-dev.lock.json"
    if toolchain_lock:
        from .toolchain_lock import validate_installation
        validate_installation(json.loads(lock.read_text()))
    toolchain = Toolchain.from_lock(lock)
    toolchain = Toolchain(toolchain.prefix, toolchain.expected, toolchain.kernel_flags, True)
    source_lock = json.loads((repository / "docs/baseline/references/sources.lock.json").read_text())
    frozen = next(row for row in source_lock["sources"] if row["id"] == "topology")
    scopes = json.loads(case_path.with_name("sources.json").read_text())
    if scopes["source_commit"] != frozen["commit"] or set(scopes["files"]) != set(case["dependency_closure"]):
        raise ValueError("Topology source scope differs from the fixed case")
    archive_digest = _sha256(archive)
    distributions = {frozen["archive_sha256"]: frozen["archive_prefix"],
                     scopes["distribution"]["sha256"]: scopes["distribution"]["prefix"]}
    if archive_digest not in distributions:
        raise ValueError("Topology archive differs from the fixed source")
    output = require_run_destination(output, (toolchain.prefix, repository / "artifacts", archive))
    output.mkdir(parents=True)
    closure = case["dependency_closure"]
    dependencies = set(closure) - {str(relative)}

    commands = []
    with tempfile.TemporaryDirectory(prefix="topology-", dir=output) as tmp:
        work = Path(tmp)
        candidate = work / "candidate"
        root = candidate / "theories"
        target = root / relative
        target.parent.mkdir(parents=True)
        inputs = {"archive": archive_digest}
        with tarfile.open(archive, "r:gz") as tar:
            for filename in closure:
                destination = root / filename
                if not destination.resolve().is_relative_to(root.resolve()):
                    raise ValueError("Topology source path escapes the run")
                member = tar.getmember(f"{distributions[archive_digest]}/theories/ZornsLemma/{filename}")
                if not member.isfile():
                    raise ValueError(f"expected an archive source file: {filename}")
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(tar.extractfile(member).read())
                inputs[filename] = _sha256(destination)
                if inputs[filename] != scopes["files"][filename]:
                    raise ValueError(f"fixed Topology member digest differs: {filename}")
        if inputs[str(relative)] != case["candidate"]["root"]["sha256"]:
            raise ValueError("original target digest differs")
        original_source = target.read_text()
        adapter = RocqCliAdapter(toolchain, RunBudget(600, 150, 2), working_directory=work)
        versions = adapter.versions()
        ok, diagnostic = _compile_recursive(adapter, root, logical, tuple(closure))
        if not ok:
            raise RuntimeError(diagnostic)

        rocq, *flags = _recursive_rocq_args(adapter, root, logical)

        def command(*args):
            commands.append(list(map(str, args)))
            proc = adapter._run([rocq, *map(str, args)])
            if proc.returncode:
                raise RuntimeError(proc.stdout + proc.stderr)
            return proc.stdout + proc.stderr

        def compile_candidate(path, root, extra=()):
            proc = adapter.compile_in_workspace(path, root, [*flags, *extra])
            commands.append(list(proc.args))
            if proc.returncode:
                raise RuntimeError(proc.stdout + proc.stderr)

        def query(text):
            return _query_recursive(adapter, root, logical, f"Require Import {module}.\n" + text)

        original_inventory = inventory_source(target, module)
        names = [item.id.qualified for item in original_inventory.declarations]
        if [name.rsplit(".", 1)[-1] for name in names] != case["candidate"]["explicit_lemma_names_static"]:
            raise ValueError("unexpected declaration coverage")

        def types():
            info = query("Set Printing All.\nSet Printing Universes.\n" +
                         "".join(f"About {name}.\n" for name in names))
            info = re.sub(r"(?m)^Declared in\s+library [^\n]*\n?", "", info)
            for name in names:
                if not re.search(rf"(?m)^Expands to: Constant\s+{re.escape(name)}(?:\s|@|$)", info):
                    raise ValueError(f"compiled declaration coverage differs for {name}\n{info}")
            return info

        original_types = types()
        levels = sorted(set(re.findall(r"Type@\{([\w.]+)\}", original_types)))
        if len(levels) != 5:
            raise ValueError("unexpected public universe levels")
        universe_query = "Print Universes Subgraph (" + " ".join(levels) + ").\n"
        original_universes = query(universe_query)
        for extension in (".vo", ".glob"):
            target.with_suffix(extension).unlink()
        transformed = eliminate_reverse_ensemble_bijection(
            eliminate_diagonal_classic(original_source).source
        ).source
        target.write_text(transformed)
        actual = inventory_source(target, module)
        if (_declaration_fingerprint(original_inventory) != _declaration_fingerprint(actual)
                or _setting_fingerprint(original_inventory) != _setting_fingerprint(actual)):
            raise ValueError("public interface was changed")
        if any(item.opacity != "opaque" for item in actual.declarations):
            raise ValueError("this fixed contract requires all declarations to be opaque")

        compile_candidate(target, root)
        if original_types != types():
            raise ValueError("elaborated types or universe/argument displays differ")
        generated_universes = query(universe_query)
        def recompile(constraints):
            target.write_text(transformed + "\n" + constraints)
            compile_candidate(target, root)
            return query(universe_query)

        restored, generated_universes = restore_public_universes(
            original_universes, generated_universes, recompile,
        )
        final_types = types()
        if original_types != final_types:
            raise ValueError("universe repair changed the elaborated interface")
        require_equal_public_universes(
            original_universes, generated_universes,
            original_occurrences=tuple(re.findall(r"Type@\{([\w.]+)\}", original_types)),
            generated_occurrences=tuple(re.findall(r"Type@\{([\w.]+)\}", final_types)),
        )
        audits = query("".join(f"Print Assumptions {name}.\n" for name in names))
        if (audits.count("Closed under the global context") != len(names)
                or re.search(r"Axioms:|Assumptions:", audits)):
            raise ValueError("required declarations have unapproved assumptions")
        client = candidate / "client" / "client.v"
        client.parent.mkdir()
        shutil.copyfile(case_path.with_name("client.v"), client)
        compile_candidate(client, client.parent, ("-Q", str(client.parent), "TopologyClient"))
        trace = command("check", *flags, "-Q", client.parent, "TopologyClient",
                        module, "TopologyClient.client")
        paths = set(re.findall(r"(?m)^\[?intern(?:ing)?\s+([^\]\n]+\.vo)\]?", trace))
        if not paths:
            raise ValueError("kernel checker did not report artifact origins")
        origins = {}
        for name in sorted(paths):
            path = Path(name).resolve()
            for prefix, label in ((candidate, "generation"), (toolchain.stdlib, "Stdlib"),
                                  (toolchain.corelib, "Corelib")):
                if path.is_relative_to(prefix.resolve()):
                    origins[f"{label}/{path.relative_to(prefix.resolve())}"] = _sha256(path)
                    break
            else:
                raise ValueError(f"kernel checker loaded an unapproved artifact: {path}")
        expected_generation = {f"generation/theories/{Path(name).with_suffix('.vo')}"
                               for name in (*dependencies, str(relative))}
        expected_generation.add("generation/client/client.vo")
        if {name for name in origins if name.startswith("generation/")} != expected_generation:
            raise ValueError("kernel checker observed a different local closure")

        origin_trace = [line for line in trace.splitlines() if line.startswith("[intern ")]
        (candidate / "kernel-origins.txt").write_text(
            "\n".join(origin_trace).replace(str(candidate.resolve()), "$GENERATION") + "\n"
        )
        (candidate / "types.txt").write_text(original_types)
        (candidate / "universes.txt").write_text(
            "Original:\n" + original_universes.rstrip()
            + "\n\nGenerated:\n" + generated_universes.rstrip() + "\n"
        )
        (candidate / "assumptions.txt").write_text(audits)
        refs = adapter.compiled_references(target.with_suffix(".glob"))
        checker = {"topology_acceptance.py": _sha256(Path(__file__))}
        if commit := source_commit(repository):
            checker["commit"] = commit
        manifest = GenerationManifest.create(
            case_id=case["case_id"], contract_sha256=_sha256(case_path),
            profile_sha256=_sha256(repository / "docs/baseline/references/target_profiles.json"),
            environment={**versions, "lock_sha256": _sha256(lock)},
            dependencies=origins, inputs=inputs,
            generated={str(p.relative_to(candidate)): _sha256(p)
                       for p in candidate.rglob("*") if p.is_file() and p.suffix != ".aux"},
            clients={"client.v": _sha256(client)},
            checker=checker,
        )
        for aux in candidate.rglob("*.aux"):
            aux.unlink()
        gates = dict.fromkeys(("G-TYPE", "G-ASSUMPTIONS", "G-COMPLETE", "G-REPLAY",
                               "G-COVERAGE", "G-CLOSURE", "G-COMPUTATION"), "PASS")
        return atomic_publish(candidate, output, manifest, evidence={
            "gates": gates, "target": module, "classification": "natural_development",
            "restored_universe_constraints": restored,
            "required": names, "ambient_global_assumptions_allowed": [],
            "computation": "No transparent declarations or computation obligations in this file",
            "compiled_direct_references": sorted({ref.target.qualified for ref in refs}),
            "dependency_origin": "coqchk intern trace and SHA-256 of each artifact",
            "baseline_build_order": closure, "reuse": {"topology_dependency_vo": 0},
            "commands": commands, "elapsed_seconds": adapter.budget.elapsed,
        })


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    args = parser.parse_args()
    print(accept(args.repository.resolve(), args.output, archive=args.archive))
