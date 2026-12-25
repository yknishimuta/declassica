from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess

from .budget import RunBudget
from .evaluation import case_list, dependency_delta, inspect, write_ledger
from .pipeline import Pipeline, PipelineError
from .project import ProjectPipeline, ProjectPipelineError
from .rocq import RocqCliAdapter, Toolchain
from .isolation import require_run_destination


def parser() -> argparse.ArgumentParser:
    command = argparse.ArgumentParser(prog="declassica")
    subcommands = command.add_subparsers(dest="command", required=True)
    run = subcommands.add_parser("run")
    run.add_argument("--repository", type=Path, default=Path.cwd())
    selection = run.add_mutually_exclusive_group(required=True)
    selection.add_argument("--activation", type=Path)
    selection.add_argument("--case")
    run.add_argument("--output", type=Path, required=True)
    run.add_argument("--parent-run", type=Path)
    run.add_argument("--candidates", type=int)
    run.add_argument("--run-seconds", type=float)
    run.add_argument("--command-seconds", type=float)
    run.add_argument("--measure-memory", action="store_true")
    run.add_argument("--memory-bytes", type=int)
    run.add_argument(
        "--strategy", choices=("identity", "redundant-em", "auto", "native-typed"), required=True
    )
    cases = subcommands.add_parser("cases")
    cases.add_argument("--repository", type=Path, default=Path.cwd())
    corpus = subcommands.add_parser("corpus", help="verify a fixed corpus archive and prepare a release fixture")
    corpus.add_argument("--repository", type=Path, default=Path.cwd())
    corpus.add_argument("--archive", type=Path, required=True)
    corpus.add_argument("--source", required=True)
    corpus.add_argument("--prepare-decbool", action="store_true")
    receipt = subcommands.add_parser("receipt")
    receipt.add_argument("path", type=Path)
    receipt.add_argument("--toolchain-lock", type=Path)
    for key in ("generation", "inputs", "contract", "profile", "checker"):
        receipt.add_argument(f"--expect-{key}")
    diff = subcommands.add_parser("diff")
    diff.add_argument("path", type=Path)
    ledger = subcommands.add_parser("ledger")
    ledger.add_argument("paths", type=Path, nargs="+")
    ledger.add_argument("--format", choices=("json", "csv"), default="json")
    ledger.add_argument("--facts", type=Path)
    ledger.add_argument("--output", type=Path)
    fixed = subcommands.add_parser("fixed-eval")
    fixed.add_argument("--repository", type=Path, default=Path.cwd())
    fixed.add_argument("--case", required=True)
    fixed.add_argument("--archive", type=Path, required=True)
    fixed.add_argument("--strategy", choices=("auto", "identity"), required=True)
    fixed.add_argument("--output", type=Path, required=True)
    fixed.add_argument("--toolchain-lock", type=Path)
    topology = subcommands.add_parser("topology", help="regenerate the fixed natural Topology input")
    topology.add_argument("--repository", type=Path, default=Path.cwd())
    topology.add_argument("--archive", type=Path, required=True)
    topology.add_argument("--output", type=Path, required=True)
    topology.add_argument("--toolchain-lock", type=Path)
    selective = subcommands.add_parser("selective-local", help="opt in to fixed Rocq 9.2 Sets verification")
    selective.add_argument("--profile", choices=("fixed-sets92-two",), required=True)
    selective.add_argument("--repository", type=Path, default=Path.cwd())
    selective.add_argument("--output", type=Path, required=True)
    selective_receipt = subcommands.add_parser("selective-receipt", help="independently recheck a selective receipt")
    selective_receipt.add_argument("--receipt", type=Path, required=True)
    selective_receipt.add_argument("--input", type=Path, required=True)
    selective_receipt.add_argument("--repository", type=Path, default=Path.cwd())
    selective_receipt.add_argument("--output", type=Path, required=True)
    basis93 = subcommands.add_parser("basis93", help="opt in to the fixed Rocq 9.3 V4 basis profile")
    basis93.add_argument("--profile", choices=("pinned-basis93-v4",), required=True)
    basis93.add_argument("--repository", type=Path, default=Path.cwd())
    basis93.add_argument("--anchor", type=Path, required=True)
    basis93.add_argument("--anchor-sha256", required=True)
    basis93.add_argument("--output", type=Path, required=True)
    basis93_receipt = subcommands.add_parser("basis93-receipt", help="independently recheck a fixed 9.3 receipt")
    basis93_receipt.add_argument("--repository", type=Path, default=Path.cwd())
    basis93_receipt.add_argument("--receipt", type=Path, required=True)
    basis93_receipt.add_argument("--anchor", type=Path, required=True)
    basis93_receipt.add_argument("--anchor-sha256", required=True)
    basis93_receipt.add_argument("--output", type=Path, required=True)
    for name in ("basis93-release", "basis93-release-receipt",
                 "selective-release", "selective-release-receipt"):
        release = subcommands.add_parser(name, help="verify a fixed portable release profile")
        release.add_argument("--repository", type=Path, required=True)
        release.add_argument("--environment", type=Path, required=True)
        release.add_argument("--anchor", type=Path, required=True)
        release.add_argument("--anchor-sha256", required=True)
        release.add_argument("--output", type=Path, required=True)
        if name.endswith("-receipt"):
            release.add_argument("--receipt", type=Path, required=True)
    return command


def main(argv: list[str] | None = None) -> int:
    command = parser()
    args = command.parse_args(argv)
    if args.command in {"basis93-release", "basis93-release-receipt",
                        "selective-release", "selective-release-receipt"}:
        from . import release_basis93, release_sets92
        module = release_basis93 if args.command.startswith("basis93") else release_sets92
        try:
            if args.command.endswith("-receipt"):
                module.reverify(args.repository, args.environment, args.receipt,
                                args.anchor, args.anchor_sha256, args.output)
                result = {"status": module.STATUS}
            else:
                path = module.issue(args.repository, args.environment, args.anchor,
                                    args.anchor_sha256, args.output)
                result = {"status": module.STATUS, "receipt": str(path)}
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
            result = {"status": "REJECTED", "reason": str(error)}
        print(json.dumps(result, ensure_ascii=False))
        return 0 if result["status"] == module.STATUS else 2
    if args.command in {"basis93", "basis93-receipt"}:
        from .pinned_basis93 import STATUS, issue, reverify
        try:
            if args.command == "basis93":
                if args.output.exists():
                    raise ValueError("OUTPUT_EXISTS")
                receipt_path = issue(args.repository, args.anchor, args.anchor_sha256,
                                     args.output / "issuer")
                reverify(args.repository, receipt_path, args.anchor,
                         args.anchor_sha256, args.output / "recheck")
                result = {"status": STATUS, "receipt": str(receipt_path)}
            else:
                reverify(args.repository, args.receipt, args.anchor,
                         args.anchor_sha256, args.output)
                result = {"status": STATUS}
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
            result = {"status": "REJECTED", "reason": str(error)}
        print(json.dumps(result, ensure_ascii=False))
        return 0 if result["status"] == STATUS else 2
    if args.command == "selective-local":
        from .selective_local_product import run
        from .selective_verification_core import Rejected
        try:
            result = run(args.output, args.repository)
        except (Rejected, RuntimeError, ValueError, OSError) as error:
            result = {"status": "REJECTED", "reason": str(error)}
        print(json.dumps(result, ensure_ascii=False))
        return 0 if result["status"] == "SELECTIVE_LOCAL_VERIFIED" else 2
    if args.command == "selective-receipt":
        from .selective_local_product import (CHECKER_ANCHOR, CHECKER_ANCHOR_SHA256,
                                              configure_repository)
        from .selective_local_receipt import verify_receipt
        from .selective_verification_core import Rejected
        try:
            configure_repository(args.repository)
            result = verify_receipt(args.receipt, args.input, CHECKER_ANCHOR,
                                    CHECKER_ANCHOR_SHA256, args.output)
        except (Rejected, RuntimeError, ValueError, OSError) as error:
            result = {"status": "REJECTED", "reason": str(error)}
        print(json.dumps(result, ensure_ascii=False))
        return 0 if result["status"] == "SELECTIVE_LOCAL_VERIFIED" else 2
    if args.command != "run":
        try:
            if args.command == "cases":
                print(json.dumps(case_list(args.repository), indent=2))
            elif args.command == "corpus":
                from .corpus_inputs import prepare_decbool, verify_archive
                source = verify_archive(args.repository, args.archive, args.source)
                report = {"source": source["id"], "commit": source["commit"], "sha256": source["archive_sha256"]}
                if args.prepare_decbool:
                    if args.source != "stdlib":
                        raise ValueError("the DecBool mutation requires the fixed Stdlib archive")
                    report["prepared"] = str(prepare_decbool(args.repository, args.archive))
                print(json.dumps(report))
            elif args.command == "receipt":
                expected = {key.removeprefix("expect_"): value
                            for key, value in vars(args).items()
                            if key.startswith("expect_") and value is not None}
                report = inspect(args.path, expected)
                if args.toolchain_lock:
                    from .applicability import applicability
                    from .finalizer import load_verified_receipt
                    report["applicability"] = applicability(load_verified_receipt(args.path),
                                                            json.loads(args.toolchain_lock.read_text()))
                print(json.dumps(report, indent=2))
            elif args.command == "diff":
                print(json.dumps(dependency_delta(json.loads(args.path.read_text())), indent=2))
            elif args.command == "fixed-eval":
                from .fixed_eval import run_fixed
                result = run_fixed(args.repository.resolve(), args.case, args.archive.resolve(),
                                   args.output, args.strategy,
                                   toolchain_lock=args.toolchain_lock)
                print(json.dumps({"case_id": args.case, "status": result["status"]}))
            elif args.command == "topology":
                from .topology_acceptance import accept
                path = accept(args.repository.resolve(), args.output, archive=args.archive,
                              toolchain_lock=args.toolchain_lock)
                print(json.dumps({"status": "VERIFIED", "receipt": str(path / "receipt.json")}))
            else:
                if args.output is not None:
                    with args.output.open("x", encoding="utf-8", newline="") as stream:
                        write_ledger(args.paths, args.format, facts=args.facts, stream=stream)
                else:
                    write_ledger(args.paths, args.format, facts=args.facts)
        except (RuntimeError, ValueError, OSError) as error:
            command.error(str(error))
        return 0
    repository = args.repository.resolve()
    try:
        toolchain = Toolchain.from_lock(repository / "toolchains/native-dev.lock.json")
        output = require_run_destination(args.output, (toolchain.prefix, repository / "artifacts",
                                                       repository / "corpus", repository / "cases"))
    except (ValueError, OSError) as error:
        command.error(str(error))
    if args.case is not None:
        found = next((case for case in case_list(repository)
                      if case["case_id"] == args.case), None)
        if not found or not found["activation"]:
            command.error(f"case is not activated: {args.case}")
        activation_path = repository / found["activation"]
    else:
        activation_path = args.activation.resolve()
    activation = json.loads(activation_path.read_text())
    if args.strategy == "native-typed" and activation.get("schema_version") != 2:
        print(json.dumps({"status": "UNSUPPORTED", "reason": "native-typed requires a project activation"}))
        return 2
    adapter = RocqCliAdapter(toolchain)
    pipeline = (
        ProjectPipeline(repository, adapter)
        if activation.get("schema_version") == 2
        else Pipeline(repository, adapter)
    )
    overrides = (args.candidates, args.run_seconds, args.command_seconds)
    extra = {}
    custom_budget = (any(value is not None for value in overrides)
                     or args.measure_memory or args.memory_bytes is not None)
    if args.parent_run is not None or custom_budget:
        if not isinstance(pipeline, ProjectPipeline):
            command.error("budget overrides and resume require a project activation")
        if args.parent_run is not None:
            extra["parent_run"] = args.parent_run.resolve()
        contract = json.loads(activation_path.with_name("contract.json").read_text())
        if custom_budget:
            candidates, run_seconds, command_seconds = overrides
            try:
                pipeline.budget = RunBudget(
                    run_seconds if run_seconds is not None else contract.get("run_seconds", 900),
                    command_seconds if command_seconds is not None else contract.get("command_seconds", 120),
                    candidates if candidates is not None else contract.get("candidate_budget", 4),
                    measure_memory=args.measure_memory, memory_bytes=args.memory_bytes,
                )
            except ValueError as error:
                command.error(str(error))
    try:
        result = pipeline.run(
            activation_path, output, strategy=args.strategy, **extra
        )
    except (PipelineError, ProjectPipelineError, ValueError, OSError) as error:
        print(json.dumps({"status": "ERROR", "reason": str(error)}, ensure_ascii=False))
        return 2
    print(json.dumps({"status": result["status"], "result": str(args.output / "result.json")}))
    return 0

