"""Isolated baseline and identity-candidate replay for fixed constructive cases."""
from __future__ import annotations

import re
from pathlib import Path

from .auto import AutoTransformer
from .budget import BudgetFailure
from .finalizer import GenerationManifest, atomic_publish
from .project import _sha256
from .rocq import RocqCliAdapter
from .toolchain_lock import validate_installation


def context_clear(output: str) -> bool:
    return output.count("CONTEXT SUMMARY") == 1 and all(
        re.search(rf"(?m)^\* {re.escape(label)}: <none>[ \t]*$", output)
        for label in ("Axioms", "Constants/Inductives relying on type-in-type",
                      "Constants/Inductives relying on unsafe (co)fixpoints",
                      "Inductives whose positivity is assumed")
    )


def checked_origins(trace: str, roots: dict[str, Path]) -> dict[str, str]:
    origins = {}
    prefix = re.compile(r"(?m)^\[intern (.+?\.vo) \.\.\.$")
    paths = prefix.findall(trace)
    if not paths or len(paths) != sum(line.startswith("[intern ") for line in trace.splitlines()):
        raise ValueError("incomplete Rocq artifact trace")
    for filename in paths:
        path = Path(filename).resolve(strict=True)
        for name, root in roots.items():
            root = root.resolve()
            if path.is_relative_to(root):
                origins[f"{name}/{path.relative_to(root)}"] = _sha256(path)
                break
        else:
            raise ValueError(f"undeclared artifact origin: {path}")
    return origins


class ProbeFailure(Exception):
    pass


def package_probe(adapter, output: Path, binding: dict, sources: dict[str, bytes],
                  clients: dict[str, bytes], logical: str, extra=(), *,
                  recursive_project: bool = False, installation_lock: dict | None = None) -> dict:
    """Preserve results from an attempted holdout, including partial gate evidence."""
    output = output.resolve()
    generated = output / "candidate"
    # Plugins and tactics can create relative caches. Moving the original
    # workspace clears that state along with the original load path.
    adapter = RocqCliAdapter(adapter.toolchain, adapter.budget, working_directory=generated,
                            recursive_project=recursive_project)
    toolchain = adapter.toolchain
    ext = ((toolchain.stdlib, "Stdlib"), *extra)
    result = {
        "status": "UNKNOWN", "phase": "baseline_build", "outcome": "baseline_unavailable",
        "conversion_attempted": False, "verified": False, "commands": [],
        "gates": dict.fromkeys(binding["plan"]["gates"], "NOT_RUN"),
        "builds": {}, "client_results": {},
    }
    diagnostics = output / "diagnostics"
    diagnostics.mkdir()

    def checked(proc, stage):
        result["commands"].append(proc.args)
        (diagnostics / f"{stage.replace('/', '-')}.log").write_text(proc.stdout + proc.stderr)
        if proc.returncode:
            raise ProbeFailure(f"{stage} exited {proc.returncode}")
        return proc.stdout + proc.stderr

    def compile_tree(directory, label, content):
        library = directory / "library"
        library.mkdir(parents=True)
        paths = []
        for name, source in content.items():
            path = library / Path(name).name
            if path.exists():
                raise ProbeFailure(f"non-flat package scope: {name}")
            path.write_bytes(source)
            paths.append(path)
        plan = adapter.file_dependencies(tuple(paths), library, logical, extra_load_paths=ext)
        result[f"{label}_build_order"] = [path.name for path in plan.order]
        result[f"{label}_internal_edges"] = sum(map(len, plan.dependencies.values()))
        built = result["builds"].setdefault(label, [])
        for path in plan.order:
            checked(adapter.compile(path, library, logical, extra_load_paths=ext),
                    f"{label}/compile/{path.name}")
            built.append(path.name)
        return library, tuple(plan.order)

    def replay(directory, library, label):
        directory.mkdir()
        paths = []
        completed = result["client_results"].setdefault(label, [])
        for name, data in clients.items():
            path = directory / Path(name).name
            if path.exists():
                raise ProbeFailure(f"duplicate client: {name}")
            path.write_bytes(data)
            checked(adapter.compile(path, directory, "FixedClient",
                                    extra_load_paths=(*ext, (library, logical))),
                    f"{label}/client/{path.name}")
            completed.append(name)
            paths.append(f"FixedClient.{path.stem}")
        return paths

    baseline = output / "baseline"
    # Both builds use the same physical staging pathname sequentially. Rocq
    # embeds source locations in .vo; the completed original tree is moved
    # outside every load path before a fresh candidate tree is created.
    gates = result["gates"]
    try:
        try:
            with adapter.budget.stage("baseline_build"):
                original, ordered = compile_tree(generated, "baseline", sources)
            result["phase"] = "baseline_clients"
            with adapter.budget.stage("baseline_clients"):
                replay(generated / "clients", original, "baseline")
        finally:
            if generated.exists():
                generated.rename(baseline)
        original = baseline / "library"
        automatic = binding["strategy"] == "auto"
        result.update(phase="candidate_selection", outcome="candidate_failed",
                      conversion_attempted=automatic)
        # Auto considers the original bytes as a zero-rewrite preservation
        # candidate. No package-specific rule, whitelist, or contract exemption.
        if automatic:
            adapter.budget.consume_candidate("preserve-byte-identical")
        result["candidate"] = {
            "id": "preserve-byte-identical", "rewrite_count": 0,
            "rule_matches": {name: [rule.rule_id for rule in AutoTransformer(max_attempts=4)
                                    .discover(data.decode())] for name, data in sources.items()},
        }
        result.update(phase="target_build", outcome="generated_code_failed")
        with adapter.budget.stage("target_build"):
            target, target_ordered = compile_tree(generated, "target", sources)
        result.update(phase="target_clients", outcome="contract_failed")
        with adapter.budget.stage("clients"):
            client_ids = replay(generated / "clients", target, "target")
        gates["G-REPLAY"] = "PASS"
        # Equality of compiled files covers generated declarations and universe
        # constraints, including entries the source inventory cannot describe.
        baseline_vo = {path.name: _sha256((original / path.name).with_suffix(".vo"))
                       for path in target_ordered}
        target_vo = {path.name: _sha256(path.with_suffix(".vo")) for path in target_ordered}
        result["compiled_artifacts"] = {"baseline": baseline_vo, "target": target_vo}
        if target_vo != baseline_vo:
            result.update(phase="compiled_inventory", outcome="contract_unresolved",
                          reason="compiled identities differ; full inventory comparison unavailable")
        else:
            gates["G-TYPE"] = gates["G-COVERAGE"] = gates["G-COMPUTATION"] = "PASS"
        result.update(phase="kernel", outcome="contract_failed")
        modules = [f"{logical}.{path.stem}" for path in target_ordered]
        args = [str(toolchain.bin / "rocq"), "check", "-o",
                *adapter._load_path(target, logical, (*ext, (generated / "clients", "FixedClient"))),
                *modules, *client_ids]
        with adapter.budget.stage("kernel_check"):
            trace = checked(adapter._run(args), "target/kernel")
        gates["G-COMPLETE"] = "PASS"
        if context_clear(trace):
            gates["G-ASSUMPTIONS"] = "PASS"
        else:
            gates["G-ASSUMPTIONS"] = "UNRESOLVED"
        roots = {"candidate": generated, "Corelib": toolchain.corelib,
                 **{name: path for path, name in ext}}
        origins = checked_origins(trace, roots)
        expected = {f"candidate/library/{path.stem}.vo" for path in target_ordered}
        expected.update(f"candidate/clients/{Path(name).stem}.vo" for name in clients)
        if not expected.issubset(origins):
            raise ProbeFailure("kernel checker omitted target artifacts")
        gates["G-CLOSURE"] = "PASS"
        result["actual_dependencies"] = origins
        result["checked_kernel_constants"] = sorted({
            name for name in re.findall(r"(?m)^\s*checking cst:(\S+)", trace)
            if any(name.startswith(module + ".") for module in modules)
        })
        if all(value == "PASS" for value in gates.values()):
            if installation_lock is not None:
                validate_installation(installation_lock)
                result["installation_unchanged"] = True
            manifest = GenerationManifest.create(
                case_id=binding["case_id"], contract_sha256=binding["snapshot"]["contract"],
                profile_sha256=binding["profile_sha256"],
                environment={**binding["toolchain"], "installation": binding["installation_sha256"]},
                dependencies=origins, inputs=binding["snapshot"]["sources"],
                clients=binding["snapshot"]["clients"],
                generated={str(path.relative_to(generated)): _sha256(path)
                           for path in generated.rglob("*") if path.is_file()},
                checker={"commit": binding["transformer_commit"]},
            )
            atomic_publish(generated, output / "publication", manifest,
                           evidence={"gates": gates, "snapshot": binding["snapshot"],
                                     "inventory": "identical checked compiled library",
                                     "checked_kernel_constants": result["checked_kernel_constants"],
                                     "compiled_artifacts": result["compiled_artifacts"],
                                     "candidate": "preserve-byte-identical"})
            result.update(status="VERIFIED", phase="published", outcome="verified",
                          verified=True, generation=manifest.as_dict(),
                          receipt="publication/current/receipt.json")
        else:
            result.update(phase="acceptance", outcome="contract_unresolved")
    except BudgetFailure as error:
        result.update(outcome="resource_limit", reason=str(error), diagnostic=error.status)
    except (ProbeFailure, RuntimeError, ValueError) as error:
        result["reason"] = str(error)
    return result
