"""Verify an externally anchored fixed Sets basis without trusting a generation."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from .native_dependencies import read_dependency_graph
from .native_materialize import read_declaration
from . import selective_foundation_certify as fixed


class BasisRejected(RuntimeError):
    pass


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise BasisRejected(reason)


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def command(argv: list[str], output: Path, label: str, *, env=None) -> str:
    path = output / f"{label}.log"
    require(not path.exists(), f"RESULT_EXISTS:{label}")
    try:
        process = subprocess.run(argv, cwd=output, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 timeout=240, check=False)
        path.write_text(process.stdout)
    except subprocess.TimeoutExpired as error:
        path.write_text(str(error.stdout or "") + "\nTIMEOUT\n")
        raise BasisRejected(f"TIMEOUT:{label}") from error
    require(process.returncode == 0, f"COMMAND_FAILED:{label}:{process.returncode}")
    return process.stdout


def verify(anchor_path: Path, anchor_sha256: str, output: Path) -> dict:
    require(output.is_absolute() and not output.exists() and
            Path("/private/tmp") in output.parents, "UNSAFE_OR_EXISTING_OUTPUT")
    require(re.fullmatch(r"[0-9a-f]{64}", anchor_sha256) is not None and
            anchor_path.is_file() and not anchor_path.is_symlink() and
            fixed.sha(anchor_path) == anchor_sha256, "EXTERNAL_ANCHOR_PIN")
    anchor = json.loads(anchor_path.read_text())
    require(set(anchor) == {"schema", "id", "certifier_commit", "certifier_sha256",
                            "selection_sha256", "toolchain_lock_sha256", "certificate",
                            "modules", "scope"} and
            anchor["schema"] == "declassica.selective-sets92-foundation-anchor.v1" and
            anchor["selection_sha256"] == fixed.SELECTION_SHA256 and
            anchor["toolchain_lock_sha256"] == fixed.LOCK_SHA256 and
            anchor["scope"] == "Rocq 9.2.0 -boot; three fixed Sets modules" and
            anchor["modules"] == list(fixed.MODULES) and
            fixed.sha(Path(fixed.__file__)) == anchor["certifier_sha256"],
            "ANCHOR_SCOPE_OR_CODE")
    reference = anchor["certificate"]
    require(set(reference) == {"path", "sha256"}, "CERTIFICATE_REFERENCE")
    certificate_path = Path(reference["path"])
    require(certificate_path.is_absolute() and certificate_path.name == "certificate.json"
            and certificate_path.is_file() and not certificate_path.is_symlink()
            and fixed.sha(certificate_path) == reference["sha256"],
            "CERTIFICATE_PIN")
    cert = json.loads(certificate_path.read_text())
    root = Path(cert.get("root", ""))
    require(root == certificate_path.parent and root.is_dir() and
            cert.get("schema") == "declassica.selective-sets92-foundation.v1" and
            cert.get("status") == "FOUNDATION_RESEARCH_CHECKED" and
            cert.get("selection_sha256") == fixed.SELECTION_SHA256 and
            cert.get("toolchain_lock_sha256") == fixed.LOCK_SHA256 and
            cert.get("certifier_sha256") == anchor["certifier_sha256"] and
            cert.get("kernel_flags") == ["-boot"] and
            cert.get("modules") == list(fixed.MODULES), "CERTIFICATE_SCOPE")
    selection = json.loads(fixed.checked(fixed.DATA / "selection.json",
                                         fixed.SELECTION_SHA256).read_text())
    lock = json.loads(fixed.checked(fixed.DATA / "locks/toolchain.native-dev.lock.json",
                                    fixed.LOCK_SHA256).read_text())
    opam = Path(selection["toolchain_root"])
    require(lock["prefix"] == str(opam) and lock["rocq"] == "9.2.0"
            and lock["rocq_stdlib"] == "9.2.0" and lock["kernel_flags"] == ["-boot"],
            "TOOLCHAIN_SCOPE")
    for group in ("binaries", "plugins"):
        require(isinstance(lock.get(group), dict), "TOOLCHAIN_LOCK_INCOMPLETE")
        for relative, expected in lock[group].items():
            path = Path(relative)
            require(not path.is_absolute() and ".." not in path.parts,
                    "TOOLCHAIN_PATH_UNSAFE")
            fixed.checked_installation(opam, path, expected)
    require("The Rocq Prover, version 9.2" in subprocess.check_output(
        [str(opam / "bin/rocq"), "--version"], text=True, timeout=10),
        "TOOLCHAIN_VERSION")
    for row in selection["audit_bridge_artifacts"]:
        fixed.checked(Path(row["path"]), row["sha256"])
    for logical in fixed.MODULES:
        source = root.joinpath(*logical.split(".")).with_suffix(".v")
        vo = source.with_suffix(".vo")
        item = selection["components"][logical]
        require(source.is_file() and not source.is_symlink() and
                source.read_bytes() == fixed.source_from_producer(item) and
                fixed.sha(source) == cert["source_sha256"][logical] == item["sha256"] and
                vo.is_file() and not vo.is_symlink() and
                fixed.sha(vo) == cert["vo_sha256"][logical],
                f"FOUNDATION_ARTIFACT_DRIFT:{logical}")
    output.mkdir(parents=True)
    flags = fixed.mapping(root, opam)
    kernel = command([str(opam / "bin/rocqchk"), "-o", *flags,
                      *fixed.MODULES], output, "kernel")
    require("Modules were successfully checked" in kernel and
            "Axioms: <none>" in kernel, "FOUNDATION_KERNEL_OR_AXIOMS")
    loaded = sorted(set(re.findall(r"^Checking library: (\S+)$", kernel, re.M)))
    require(set(fixed.MODULES) <= set(loaded) and not any(
        name.startswith("Stdlib.Sets.") and name not in fixed.MODULES for name in loaded),
        "FOUNDATION_LOAD_SCOPE")
    inventory = {}
    for logical in loaded:
        path = fixed.artifact(logical, root, opam)
        require(path.is_file() and not path.is_symlink(),
                f"FOUNDATION_LOAD_MISSING:{logical}")
        inventory[logical] = {"path": str(path), "sha256": fixed.sha(path)}
    require(inventory == cert["loaded_artifacts"] and
            fixed.sha(root / "kernel.log") == cert["kernel_log_sha256"],
            "FOUNDATION_LOAD_OR_LOG_DRIFT")
    bridge = Path(selection["audit_bridge_root"])
    audit_flags = [*flags, "-Q", str(opam / "lib/coq/user-contrib/Ltac2"), "Ltac2"]
    for index in range(21, 32):
        audit_flags.extend(("-Q", str(bridge / "theories" / f"B{index}"), f"B{index}"))
    env = dict(os.environ)
    env["OCAMLPATH"] = str(bridge / "bridge/_build/install/default/lib")
    for index, logical in enumerate(fixed.AUDIT):
        source = root / f"AuditFoundation{index}.v"
        saved = cert["declarations"][logical]
        require(source.is_file() and not source.is_symlink() and
                fixed.sha(source) == saved["audit_source_sha256"],
                f"FOUNDATION_AUDIT_SOURCE:{logical}")
        # The independently rerun query is based on the reviewed certificate source.
        audit = output / f"AuditFoundation{index}.v"
        audit.write_bytes(source.read_bytes())
        text = command([str(opam / "bin/rocq"), "c", "-q", *audit_flags,
                        str(audit)], output, f"audit-{index}", env=env)
        graph = read_dependency_graph(text)
        require(fixed.sha(output / f"audit-{index}.log") == saved["audit_log_sha256"],
                f"FOUNDATION_READBACK_DRIFT:{logical}")
        require(graph["root"] == logical and graph["budget_complete"] and
                not graph["classical_paths"] and not graph["other_assumption_paths"] and
                not any(value == "assumption" for value in graph["nodes"].values()) and
                [[name, graph["nodes"][name]] for name in sorted(graph["nodes"])]
                == saved["closure_nodes"] and
                [list(edge) for edge in graph["edges"]] == saved["closure_edges"],
                f"FOUNDATION_GRAPH_DRIFT:{logical}")
        if saved["kind"] == "opaque":
            actual = read_declaration(text, "foundation")
            require(actual.canonical == logical and
                    canonical(actual.public_type.tree) == canonical(saved["public_type_tree"]) and
                    canonical(actual.body.tree) == canonical(saved["opaque_body_tree"]) and
                    canonical(actual.constraints) == canonical(saved["universe_constraints"]),
                    f"FOUNDATION_OBJECT_DRIFT:{logical}")
        else:
            require(saved["kind"] == "transparent" and
                    "Finite_sets.cardinal_ind =" in text,
                    f"FOUNDATION_TRANSPARENT_OBJECT_DRIFT:{logical}")
    result = {"schema": "declassica.selective-sets92-foundation-verify.v1",
              "status": "FOUNDATION_CERTIFIED", "anchor_sha256": anchor_sha256,
              "certificate_sha256": reference["sha256"],
              "module_vo_sha256": cert["vo_sha256"],
              "loaded_artifacts": inventory,
              "kernel_log_sha256": fixed.sha(output / "kernel.log")}
    (output / "result.json").write_text(json.dumps(result, sort_keys=True,
                                                   separators=(",", ":")) + "\n")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchor", type=Path, required=True)
    parser.add_argument("--anchor-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = verify(args.anchor, args.anchor_sha256, args.output)
    print(json.dumps({"status": result["status"], "result": str(args.output / "result.json")}))


if __name__ == "__main__":
    main()
