"""Build and measure the optional native API against a pinned installation."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil

from .budget import BudgetFailure, RunBudget, run_command
from .isolation import compiler_process, require_run_destination
from .rocq import RocqCliAdapter, Toolchain
from .toolchain_lock import validate_installation


_PROBE_STAMP = "DECLASSICA_NATIVE_PROBE_PASS"
_ADAPTERS = {"9.2.0": "assumptions-92.ml", "9.3.0": "assumptions-93.ml"}
_PROBE_INPUTS = ("probe.ml", "dune", "dune-project", "Source.v", "Inspect.v")


def _sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def probe_native(repository: Path, lock_path: Path, output: Path, *, budget: RunBudget,
                 cc_bin: Path | None = None, sdk: Path | None = None) -> dict:
    """Check native primitives on freshly compiled minimal declarations.

    API availability only. This test does not approve any production route,
    term codec, or project transformation.
    """
    sources = repository.resolve(strict=True) / "native/probe"
    toolchain = Toolchain.from_lock(lock_path)
    output = require_run_destination(output, (toolchain.prefix, sources, lock_path))
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    report = {"scope": "native_api_probe", "rocq": toolchain.expected["rocq"], "checks": {}}
    output.mkdir(parents=True, exist_ok=False)
    version_api = _ADAPTERS.get(toolchain.expected["rocq"])

    def finish(status, reason=None):
        report.update(status=status, reason=reason)
        (output / "probe.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        return report

    if version_api is None:
        return finish("UNSUPPORTED", "NO_PINNED_NATIVE_ADAPTER")
    try:
        with budget.stage("toolchain_attestation"):
            validate_installation(lock)
        adapter = RocqCliAdapter(toolchain, budget)
        report["versions"] = adapter.versions()
        report["toolchain_sha256"] = lock["installation_sha256"]
        report["lock_sha256"] = _sha(lock_path)

        files = {name: name for name in _PROBE_INPUTS}
        files["assumptions_api.ml"] = version_api
        for target, source in files.items():
            shutil.copyfile(sources / source, output / target)
        report["source_sha256"] = {source: _sha(output / target) for target, source in files.items()}
        report["adapter"] = version_api

        inherited = toolchain.environment()
        env = {key: inherited[key] for key in ("PATH", "OCAMLPATH", "CAML_LD_LIBRARY_PATH")}
        env["LANG"] = "C"
        if cc_bin is not None:
            compiler_dir = cc_bin.resolve(strict=True)
            if not compiler_dir.is_dir():
                raise ValueError("C compiler directory is not a directory")
            env["PATH"] = os.pathsep.join((str(toolchain.bin), str(compiler_dir), "/usr/bin", "/bin"))
        if sdk is not None:
            env["SDKROOT"] = str(sdk.resolve(strict=True))

        commands = []
        report["commands"] = commands

        def execute(stage, *args):
            argv, command_env = compiler_process(list(map(str, args)), root=output, env=env)
            invocation = {"stage": stage, "argv": argv}
            commands.append(invocation)
            with budget.stage(stage):
                command = run_command(argv, budget=budget, env=command_env, cwd=output)
            invocation["returncode"] = command.returncode
            log = output / f"{stage}.log"
            log.write_text(command.stdout + command.stderr, encoding="utf-8")
            invocation["log_sha256"] = _sha(log)
            return command

        compiler = toolchain.bin / "dune"
        built = execute("build", compiler, "build", "--root", output, "--no-config",
                        "--cache=disabled", "@install")
        if built.returncode:
            return finish("UNSUPPORTED", "NATIVE_PLUGIN_BUILD_FAILED")
        built_package = output / "_build/install/default/lib/declassica_probe"
        plugins = output / "plugins"
        package = plugins / "declassica_probe"
        (package / "plugin").mkdir(parents=True)
        shutil.copyfile(built_package / "META", package / "META")
        library = Path("plugin/declassica_probe.cmxs")
        shutil.copyfile(built_package / library, package / library)
        report["plugin_sha256"] = _sha(package / library)
        env["OCAMLPATH"] = os.pathsep.join((str(plugins), env["OCAMLPATH"]))

        ltac2 = toolchain.prefix / "lib/coq/user-contrib/Ltac2"
        rocq = toolchain.bin / "rocq"
        flags = adapter._load_path(output, "Probe", ((ltac2, "Ltac2"),))
        compiled = execute("compile_source", rocq, "c", "-q", *flags, output / "Source.v")
        if compiled.returncode:
            return finish("UNSUPPORTED", "PROBE_FIXTURE_COMPILE_FAILED")
        report["source_vo_sha256"] = _sha(output / "Source.vo")
        check = execute("inspect_compiled_opaque", rocq, "c", "-q", *flags, output / "Inspect.v")
        if check.returncode or check.stdout.splitlines().count(_PROBE_STAMP) != 1:
            return finish("UNSUPPORTED", "NATIVE_PRIMITIVE_PROBE_FAILED")
        report["checks"] = dict.fromkeys((
            "opaque_compiled_body", "canonical_constant", "local_type_and_convertibility",
            "universe_instance", "relevance", "transitive_assumptions", "ltac2_external_abi",
        ), "PASS")
        return finish("API_PROBED")
    except BudgetFailure as error:
        return finish("UNKNOWN", str(error))
    except (OSError, ValueError, RuntimeError) as error:
        return finish("UNSUPPORTED", str(error))


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--lock", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cc-bin", type=Path)
    parser.add_argument("--sdk", type=Path)
    args = parser.parse_args(argv)
    try:
        report = probe_native(args.repository, args.lock, args.output, budget=RunBudget(180, 60, 0),
                              cc_bin=args.cc_bin, sdk=args.sdk)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))
    return 0 if report["status"] == "API_PROBED" else 2


if __name__ == "__main__":
    raise SystemExit(main())
