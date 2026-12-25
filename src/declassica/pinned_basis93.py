"""Fixed V4 Rocq 9.3 basis profile; separate from NATIVE_CIC_STRICT.

The caller supplies an external anchor digest. A receipt never supplies its own
trust root. This profile is limited to the three frozen B34-G probe objects.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

from .native_materialize import read_declaration
from .isolation import require_run_destination
from .native_protocol import strict_json


PROFILE = "NATIVE_CIC_PINNED_BASIS_93_V4"
STATUS = "PINNED_BASIS_93_VERIFIED"
SCHEMA = "declassica.pinned-basis93-receipt.v1"
LABELS = (("cardinal_out", "cardinal_source", "cardinal_expected"),
          ("typed", "typed_source", "typed_expected"),
          ("client_out", "client_source", "client_expected"))


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode()


def _load_script(repository: Path, relative: str, name: str):
    path = repository / relative
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, "CHECKER_SOURCE_MISSING")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _anchor(repository: Path, anchor_path: Path, anchor_sha256: str) -> dict:
    require(anchor_path.is_file() and not anchor_path.is_symlink()
            and digest(anchor_path) == anchor_sha256, "EXTERNAL_ANCHOR_DRIFT")
    anchor = strict_json(anchor_path.read_bytes())
    require(anchor.get("schema") == "declassica.pinned-basis93-anchor.v1"
            and anchor.get("profile") == PROFILE
            and anchor.get("environment_id") == "B38_RR_FOUNDATION_93_V4"
            and anchor.get("targets") == ["B31Tests.CardinalProbe.cardinal_out",
                                          "B29Tests.TypedProbe.typed",
                                          "B31Tests.OpaqueClient.client_out"], "ANCHOR_SCOPE")
    for relative, expected in anchor["files"].items():
        path = repository / relative
        require(path.is_file() and not path.is_symlink() and digest(path) == expected,
                "ANCHOR_FILE_DRIFT:" + relative)
    for absolute, expected in anchor["external_files"].items():
        path = Path(absolute)
        resolved = path.resolve(strict=True)
        bridge_root = Path(anchor["generation_root"]) / "bridge/_build"
        require(path.is_absolute() and path.is_file()
                and (not path.is_symlink() or bridge_root in resolved.parents)
                and digest(path) == expected, "ANCHOR_EXTERNAL_DRIFT:" + absolute)
    require(digest(Path(__file__)) == anchor["files"]["src/declassica/pinned_basis93.py"],
            "RUNNING_CHECKER_DRIFT")
    return anchor


def _run_audit(repository: Path, anchor: dict, name: str, output: Path) -> tuple[str, str]:
    source = repository / "src/declassica/data/pinned_basis93" / (name + ".v")
    require(digest(source) == anchor["files"][str(source.relative_to(repository))],
            "AUDIT_SOURCE_DRIFT")
    output.mkdir(parents=True, exist_ok=True)
    local = output / (name + ".v")
    local.write_bytes(source.read_bytes())
    command = json.loads((repository / "reports/b38-rr/probe-diagnostic-v4/audit-three-v2-command.json").read_text())["argv"]
    require(command[:4] == [anchor["rocq_executable"], "c", "-q", "-boot"]
            and command[-2] == "B38RR", "AUDIT_COMMAND_SCOPE")
    command[-3] = str(output)
    command[-2] = "B38ACT"
    command[-1] = str(local)
    prefix = Path(anchor["toolchain_prefix"])
    bridge = Path(anchor["bridge_install"])
    env = dict(os.environ, PATH=f"{prefix}/bin:/usr/bin:/bin",
               OCAMLPATH=f"{bridge}:{prefix}/lib",
               CAML_LD_LIBRARY_PATH=f"{prefix}/lib/stublibs:{prefix}/lib/ocaml/stublibs:{prefix}/lib/ocaml")
    result = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=120, check=False)
    log = output / (name + ".log")
    log.write_bytes(result.stdout)
    require(result.returncode == 0, "AUDIT_FAILED:" + name)
    return result.stdout.decode(), digest(log)


def _kernel(repository: Path, anchor: dict, output: Path) -> str:
    from .b38_basis import checked_artifacts, parse_kernel_environment
    command = json.loads((repository / "reports/b38-rr/probe-diagnostic-v4/kernel-check-command.json").read_text())["argv"]
    require(command[:4] == [anchor["rocq_executable"], "check", "-o", "-boot"]
            and command[-3:] == anchor["kernel_targets"], "KERNEL_COMMAND_SCOPE")
    prefix = Path(anchor["toolchain_prefix"])
    env = dict(os.environ, PATH=f"{prefix}/bin:/usr/bin:/bin",
               OCAMLPATH=f"{prefix}/lib",
               CAML_LD_LIBRARY_PATH=f"{prefix}/lib/stublibs:{prefix}/lib/ocaml/stublibs:{prefix}/lib/ocaml")
    result = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180, check=False)
    log = output / "kernel.log"
    log.write_bytes(result.stdout)
    require(result.returncode == 0, "KERNEL_CHECK_FAILED")
    foundation = Path(anchor["foundation_root"])
    generation = Path(anchor["generation_root"]) / "theories"
    mapping = {name: foundation / name for name in ("Corelib", "Ltac2", "Stdlib")}
    mapping.update({path.name: path for path in generation.iterdir() if path.is_dir()})
    checked = checked_artifacts(result.stdout.decode(), mapping,
                                required=set(anchor["kernel_targets"]))
    environment = parse_kernel_environment(result.stdout.decode())
    require(set(environment["index"]) == set(json.loads(
        (repository / "reports/b38-rr/environment-v4/basis-certificate.json").read_text()
    )["declarations"]) and not environment["unsafe"],
            "KERNEL_INDEX_OR_SETTING_DRIFT")
    expected = json.loads((repository / "reports/b38-rr/probe-diagnostic-v4/artifact-manifest.json").read_text())["loaded_artifacts"]
    require(checked == expected, "KERNEL_LOADED_ARTIFACT_DRIFT")
    return digest(log)


def check(repository: Path, anchor_path: Path, anchor_sha256: str,
          output: Path) -> dict:
    """Independently re-evaluate the fixed generation and emit no receipt."""
    repository = repository.resolve(strict=True)
    anchor = _anchor(repository, anchor_path, anchor_sha256)
    output = require_run_destination(output, (repository,
        Path(anchor["foundation_root"]), Path(anchor["generation_root"]),
        Path(anchor["toolchain_prefix"])))
    require(not output.exists(), "OUTPUT_EXISTS")
    output.mkdir(parents=True)
    sys.path.insert(0, str(repository))
    try:
        diagnostic = _load_script(repository, "scripts/b38_rr_probe_verify.py",
                                  "_declassica_b38_act_probe_verify")
        prior = diagnostic.verify()
        require(prior["status"] == "RESEARCH_DIAGNOSTIC_LOCAL_CHECKED",
                "DIAGNOSTIC_RECHECK_FAILED")
        actual_text, actual_sha = _run_audit(repository, anchor, "AuditThree", output)
        from .native_dependencies import read_dependency_graph
        graphs = [read_dependency_graph(line) for line in actual_text.splitlines()
                  if line.startswith("DECLASSICA_NATIVE_DEPENDENCIES ")]
        require(len(graphs) == 3 and {row["root"] for row in graphs} == set(anchor["targets"]),
                "TARGET_GRAPH_SCOPE")
        for graph in graphs:
            diagnostic.check_target_graph(graph)
        original_text, original_sha = _run_audit(repository, anchor, "AuditSources", output)
        expected_text, expected_sha = _run_audit(repository, anchor, "AuditExpected", output)
        kernel_sha = _kernel(repository, anchor, output)
        declarations = []
        for actual_label, original_label, expected_label in LABELS:
            actual = read_declaration(actual_text, actual_label)
            original = read_declaration(original_text, original_label)
            expected = read_declaration(expected_text, expected_label)
            require(actual.canonical in anchor["targets"]
                    and actual.public_type.tree == original.public_type.tree
                    and actual.constraints == original.constraints
                    and actual.public_type.tree == expected.public_type.tree
                    and actual.constraints == expected.constraints
                    and actual.body_type.tree == expected.body_type.tree
                    and actual.body.tree == expected.body.tree,
                    "DECLARATION_OR_BODY_DRIFT:" + actual.canonical)
            declarations.append({"source": original.canonical,
                                 "target": actual.canonical,
                                 "public_type_sha256": hashlib.sha256(canonical(actual.public_type.tree)).hexdigest(),
                                 "opaque_body_sha256": hashlib.sha256(canonical(actual.body.tree)).hexdigest(),
                                 "constraints": actual.constraints})
        require([row["target"] for row in declarations] == anchor["targets"],
                "TARGET_ORDER_DRIFT")
        gates = {name: "PASS" for name in ("G-TYPE", "G-ASSUMPTIONS", "G-COMPLETE",
                                              "G-REPLAY", "G-COVERAGE", "G-CLOSURE",
                                              "G-COMPUTATION")}
        return {"schema": "declassica.pinned-basis93-check.v1", "status": STATUS,
                "profile": PROFILE, "anchor_sha256": anchor_sha256,
                "foundation_certificate_sha256": prior["foundation_certificate_sha256"],
                "generation_manifest_sha256": prior["generation_manifest_sha256"],
                "generation_id": anchor["generation_id"],
                "kernel_log_sha256": kernel_sha,
                "audit_log_sha256": {"actual": actual_sha, "source": original_sha,
                                      "candidate": expected_sha},
                "declarations": declarations, "gates": gates,
                "scope": "fixed V4 and three named B34-G probes only"}
    finally:
        sys.path.remove(str(repository))


def issue(repository: Path, anchor_path: Path, anchor_sha256: str,
          output: Path) -> Path:
    """Write a receipt only after every required check has completed."""
    result = check(repository, anchor_path, anchor_sha256, output)
    receipt = {"schema": SCHEMA, "status": STATUS, "check": result,
               "check_sha256": hashlib.sha256(canonical(result)).hexdigest()}
    path = output / "receipt.json"
    path.write_bytes(canonical(receipt) + b"\n")
    return path


def reverify(repository: Path, receipt: Path, anchor_path: Path,
             anchor_sha256: str, output: Path) -> dict:
    saved = strict_json(receipt.read_bytes())
    require(saved.get("schema") == SCHEMA and saved.get("status") == STATUS
            and saved.get("check_sha256") == hashlib.sha256(canonical(saved.get("check"))).hexdigest()
            and saved["check"].get("anchor_sha256") == anchor_sha256,
            "RECEIPT_STRUCTURE_OR_ANCHOR")
    for role, name in (("actual", "AuditThree"), ("source", "AuditSources"),
                       ("candidate", "AuditExpected")):
        require(digest(receipt.parent / (name + ".log"))
                == saved["check"]["audit_log_sha256"][role],
                "RECEIPT_RAW_LOG_DRIFT")
    fresh = check(repository, anchor_path, anchor_sha256, output)
    stable = lambda value: {key: item for key, item in value.items()
                            if key != "audit_log_sha256"}
    require(stable(saved["check"]) == stable(json.loads(canonical(fresh))),
            "RECEIPT_CONTENT_DRIFT")
    return fresh
