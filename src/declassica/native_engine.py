"""Run-owned build of the optional, version-pinned native engine."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil

from .budget import RunBudget, run_command
from .isolation import compiler_process, require_run_destination
from .rocq import Toolchain


class NativeEngineError(RuntimeError):
    pass


@dataclass(frozen=True)
class NativeEngine:
    root: Path
    toolchain: Toolchain

    @property
    def ltac2_path(self) -> tuple[str, ...]:
        return ("-Q", str(self.toolchain.prefix / "lib/coq/user-contrib/Ltac2"), "Ltac2")

    @property
    def load_paths(self) -> tuple[str, ...]:
        namespaces = sorted(path.name for path in (self.root / "theories").iterdir())
        return self.ltac2_path + tuple(arg for name in namespaces for arg in
                             ("-Q", str(self.root / "theories" / name), name))

    def environment(self) -> dict[str, str]:
        isolated = self.toolchain.environment()
        env = {key: isolated[key] for key in ("PATH", "OCAMLPATH", "CAML_LD_LIBRARY_PATH")}
        packages = self.root / "bridge/_build/install/default/lib"
        env["OCAMLPATH"] = os.pathsep.join((str(packages), env["OCAMLPATH"]))
        env["LANG"] = "C"
        if compiler := os.environ.get("DECLASSICA_NATIVE_CC_BIN"):
            env["PATH"] = os.pathsep.join((str(self.toolchain.bin),
                                         str(Path(compiler).resolve(strict=True)), "/usr/bin", "/bin"))
        if sdk := os.environ.get("DECLASSICA_NATIVE_SDK"):
            env["SDKROOT"] = str(Path(sdk).resolve(strict=True))
        return env

    def run(self, args, *, budget: RunBudget, work: Path, label: str):
        argv, env = compiler_process(list(map(str, args)), root=work, env=self.environment())
        result = run_command(argv, budget=budget, env=env, cwd=work)
        (work / f"{label}.log").write_text(result.stdout + result.stderr, encoding="utf-8")
        (work / f"{label}.command.json").write_text(
            json.dumps({"args": argv, "returncode": result.returncode}, indent=2) + "\n")
        return result

    def require(self, args, *, budget: RunBudget, work: Path, label: str):
        result = self.run(args, budget=budget, work=work, label=label)
        if result.returncode != 0:
            raise NativeEngineError(f"{label} exited {result.returncode}. See {work / (label + '.log')}")
        return result

    def check_order(self, sources: list[Path], flags: tuple[str, ...], budget: RunBudget) -> None:
        rocq = self.toolchain.bin / "rocq"
        invoke = [rocq, "dep", *flags, *sources]
        # Only use dependency rows for selected sources. Rocq also lists installed
        # toolchain modules and plugin artifacts.
        result = self.require(invoke, budget=budget, work=self.root, label="engine-dependencies")
        index = {str(path.with_suffix(".vo")): i for i, path in enumerate(sources)}
        encountered = set()
        for row in result.stdout.splitlines():
            targets, separator, dependencies = row.partition(": ")
            if not separator:
                continue
            declared = targets.split()[0]
            if declared not in index:
                continue
            encountered.add(declared)
            if any(index[dep] >= index[declared] for dep in dependencies.split() if dep in index):
                raise NativeEngineError(f"native engine dependency order differs at {declared}")
        if encountered != index.keys():
            raise NativeEngineError("Rocq did not report all selected native source dependencies")


def build_engine(repository: Path, toolchain: Toolchain, destination: Path, *,
                 budget: RunBudget, fixtures: bool = False,
                 local_solver: bool = False) -> NativeEngine:
    version = toolchain.expected["rocq"]
    if version not in {"9.3.0", "9.2.0"} or not toolchain.isolated or toolchain.kernel_flags != ("-boot",):
        raise NativeEngineError("native engine requires an attested Rocq 9.2.0 or 9.3.0 installation")
    source_root = repository / "native"
    destination = require_run_destination(destination, (source_root, toolchain.prefix))
    destination.mkdir(parents=True)
    bridge = destination / "bridge"
    bridge.mkdir()
    for name in ("dune", "dune-project", "native_bridge.ml", "assumption_bridge.ml", "transport.ml"):
        shutil.copyfile(source_root / "bridge" / name, bridge / name)
    if version == "9.2.0":
        shutil.copyfile(source_root / "bridge/assumption_bridge_92.ml", bridge / "assumption_bridge.ml")
    engine = NativeEngine(destination, toolchain)
    engine.require([toolchain.bin / "dune", "build", "--root", bridge, "--no-config",
                "--cache=disabled", "@install"], budget=budget, work=bridge, label="build")

    engine_sources = source_root / "engine"
    fixture_sources = repository / "tests/native/fixtures"
    order = ((fixture_sources if fixtures else engine_sources) / "order.txt").read_text().splitlines()
    if local_solver:
        if fixtures:
            raise NativeEngineError("local solver cannot be combined with fixture engine")
        order.extend(("B75.ListComparison", "B75.RelationalSynthesis",
                      "B75.StructuralAdd", "B75.LocalBranchSynthesis",
                      "B81.ProjectLocal"))
    if not order or len(order) != len(set(order)):
        raise NativeEngineError("invalid native engine inventory")
    sources = []
    for module in order:
        namespace, name = module.split(".")
        if not namespace.isidentifier() or not name.isidentifier():
            raise NativeEngineError("invalid native engine module name")
        relative = Path(namespace, name + ".v")
        original = engine_sources / relative
        if not original.is_file() and fixtures:
            original = fixture_sources / relative
        target = destination / "theories" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, target)
        sources.append(target)

    flags = ("-boot", "-Q", str(toolchain.corelib), "Corelib", "-Q",
             str(toolchain.stdlib), "Stdlib") + engine.load_paths
    engine.check_order(sources, flags, budget)
    refusals = json.loads((fixture_sources / "expected-refusals.json").read_text()) if fixtures else {}
    observations = {}
    for module, source in zip(order, sources, strict=True):
        compiled = engine.run([toolchain.bin / "rocq", "c", "-q", *flags, source],
                              budget=budget, work=destination, label=module)
        if module in refusals:
            expected = refusals[module]
            passed = (compiled.returncode == 1 and "Error:" in compiled.stderr
                      and expected in compiled.stderr and not source.with_suffix(".vo").exists())
        else:
            expected = "COMPILED"
            passed = compiled.returncode == 0 and source.with_suffix(".vo").is_file()
        observations[module] = {"expected": expected, "returncode": compiled.returncode, "pass": passed}
        if not passed and not fixtures:
            raise NativeEngineError(f"{module} failed to compile. See {destination / (module + '.log')}")
    if fixtures:
        (destination / "fixture-results.json").write_text(json.dumps(observations, indent=2) + "\n")
        failures = [module for module, record in observations.items() if not record["pass"]]
        if failures:
            raise NativeEngineError(f"unexpected fixture results: {', '.join(failures)}")
    return engine


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--lock", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--fixtures", action="store_true")
    args = parser.parse_args()
    from .toolchain_lock import validate_installation
    validate_installation(json.loads(args.lock.read_text()))
    build_engine(args.repository.resolve(), Toolchain.from_lock(args.lock), args.output,
                 budget=RunBudget(600, 90, 0), fixtures=args.fixtures)
