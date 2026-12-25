"""Independently build the fixed Rocq 9.2 Sets basis from pinned sources."""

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


ROOT = Path(__file__).resolve().parents[2]
DATA = Path(__file__).resolve().parent / "data/selective_sets92"
SELECTION_SHA256 = "08f9a55f1087b2f4652d65d02afd86b502a15354f0992daf951f6f38691e5bf6"
LOCK_SHA256 = "e09b9673553d09d11a78b44a869512469c16d4a64cf25b2a76f1591307e2cfcb"
MODULES = ("Stdlib.Sets.Ensembles", "Stdlib.Sets.Finite_sets",
           "Stdlib.Sets.Powerset_facts")
AUDIT = ("Stdlib.Sets.Powerset_facts.incl_add_x",
         "Stdlib.Sets.Finite_sets.cardinal_ind")


class CertificationError(RuntimeError):
    pass


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def checked(path: Path, expected: str) -> Path:
    if (not re.fullmatch(r"[0-9a-f]{64}", expected) or not path.is_file()
            or path.is_symlink() or sha(path) != expected):
        raise CertificationError(f"PIN_MISMATCH:{path}")
    return path


def checked_installation(root: Path, relative: Path, expected: str) -> Path:
    path = root / relative
    resolved = path.resolve(strict=True)
    if resolved != root and root not in resolved.parents:
        raise CertificationError(f"TOOLCHAIN_LINK_OUTSIDE_ROOT:{path}")
    if (not re.fullmatch(r"[0-9a-f]{64}", expected) or not path.is_file()
            or sha(path) != expected):
        raise CertificationError(f"PIN_MISMATCH:{path}")
    return path


def execute(argv: list[str], output: Path, label: str, *, env=None) -> str:
    log = output / f"{label}.log"
    if log.exists():
        raise CertificationError(f"RESULT_EXISTS:{label}")
    try:
        result = subprocess.run(argv, cwd=output, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                timeout=240, check=False)
        log.write_text(result.stdout)
    except subprocess.TimeoutExpired as error:
        log.write_text(str(error.stdout or "") + "\nTIMEOUT\n")
        raise CertificationError(f"TIMEOUT:{label}") from error
    if result.returncode:
        raise CertificationError(f"COMMAND_FAILED:{label}:{result.returncode}")
    return result.stdout


def source_from_producer(item: dict) -> bytes:
    producer = item["producer"]
    kind = producer["kind"]
    if kind == "pinned_provider":
        source = checked(ROOT / item["path"], item["sha256"])
        return source.read_bytes()
    source = checked(Path(producer["original_path"]), producer["original_sha256"])
    data = source.read_bytes()
    if kind == "exact_replace":
        for change in producer["changes"]:
            before = change["before"].encode()
            if data.count(before) != 1:
                raise CertificationError("AMBIGUOUS_SOURCE_REWRITE")
            data = data.replace(before, change["after"].encode())
    elif kind == "exact_prefix":
        size = producer["prefix_bytes"]
        if type(size) is not int or not 0 < size <= len(data):
            raise CertificationError("INVALID_SOURCE_PREFIX")
        data = data[:size]
    else:
        raise CertificationError(f"UNSUPPORTED_PRODUCER:{kind}")
    if hashlib.sha256(data).hexdigest() != item["sha256"]:
        raise CertificationError("PRODUCED_SOURCE_DRIFT")
    return data


def mapping(root: Path, opam: Path) -> list[str]:
    stdlib = opam / "lib/coq/user-contrib/Stdlib"
    flags = ["-boot", "-Q", str(opam / "lib/coq/theories"), "Corelib"]
    for directory in sorted(stdlib.iterdir()):
        if directory.is_dir() and directory.name != "Sets":
            flags.extend(("-Q", str(directory), f"Stdlib.{directory.name}"))
    flags.extend(("-Q", str(root / "Stdlib/Sets"), "Stdlib.Sets"))
    return flags


def artifact(logical: str, root: Path, opam: Path) -> Path:
    parts = logical.split(".")
    if parts[0] == "Corelib":
        return (opam / "lib/coq/theories").joinpath(*parts[1:]).with_suffix(".vo")
    if parts[:2] == ["Stdlib", "Sets"]:
        return root.joinpath(*parts).with_suffix(".vo")
    if parts[0] == "Stdlib":
        return (opam / "lib/coq/user-contrib/Stdlib").joinpath(*parts[1:]).with_suffix(".vo")
    raise CertificationError(f"UNRECOGNIZED_LOAD:{logical}")


def certify(output: Path) -> dict:
    if (not output.is_absolute() or output.exists() or output.is_symlink()
            or Path("/private/tmp") not in output.parents):
        raise CertificationError("UNSAFE_OR_EXISTING_OUTPUT")
    selection_path = checked(DATA / "selection.json", SELECTION_SHA256)
    selection = json.loads(selection_path.read_text())
    lock_path = checked(DATA / "locks/toolchain.native-dev.lock.json", LOCK_SHA256)
    lock = json.loads(lock_path.read_text())
    opam = Path(selection["toolchain_root"])
    if (selection["toolchain_lock"] != {"path": str(lock_path.relative_to(ROOT)),
                                      "sha256": LOCK_SHA256}
            or lock.get("prefix") != str(opam) or lock.get("rocq") != "9.2.0"
            or lock.get("rocq_stdlib") != "9.2.0"
            or lock.get("kernel_flags") != ["-boot"]
            or lock.get("isolated") is not True):
        raise CertificationError("ENVIRONMENT_SCOPE")
    for group in ("binaries", "plugins"):
        if not isinstance(lock.get(group), dict):
            raise CertificationError("LOCK_INCOMPLETE")
        for relative, expected in lock[group].items():
            path = Path(relative)
            if path.is_absolute() or ".." in path.parts:
                raise CertificationError("LOCK_PATH_UNSAFE")
            checked_installation(opam, path, expected)
    if not {"bin/rocq", "bin/rocqchk"} <= set(lock["binaries"]):
        raise CertificationError("KERNEL_BINARIES_UNPINNED")
    if "The Rocq Prover, version 9.2" not in subprocess.check_output(
            [str(opam / "bin/rocq"), "--version"], text=True, timeout=10):
        raise CertificationError("ROCQ_VERSION")
    bridge = Path(selection["audit_bridge_root"])
    for row in selection["audit_bridge_artifacts"]:
        checked(Path(row["path"]), row["sha256"])
    output.mkdir(parents=True)
    flags = mapping(output, opam)
    sources = {}
    artifacts = {}
    for index, logical in enumerate(MODULES):
        item = selection["components"][logical]
        source = output.joinpath(*logical.split(".")).with_suffix(".v")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(source_from_producer(item))
        sources[logical] = sha(source)
        if sources[logical] != item["sha256"]:
            raise CertificationError(f"SOURCE_HASH_DRIFT:{logical}")
        execute([str(opam / "bin/rocq"), "c", "-q", *flags, str(source)],
                output, f"build-{index:02d}")
        artifacts[logical] = sha(source.with_suffix(".vo"))
    kernel = execute([str(opam / "bin/rocqchk"), "-o", *flags, *MODULES],
                     output, "kernel")
    if "Modules were successfully checked" not in kernel or "Axioms: <none>" not in kernel:
        raise CertificationError("KERNEL_OR_AXIOMS")
    loaded = sorted(set(re.findall(r"^Checking library: (\S+)$", kernel, re.M)))
    if not set(MODULES) <= set(loaded) or any(
            name.startswith("Stdlib.Sets.") and name not in MODULES for name in loaded):
        raise CertificationError("FOUNDATION_LOAD_SCOPE")
    inventory = {}
    for logical in loaded:
        path = artifact(logical, output, opam)
        if not path.is_file() or path.is_symlink():
            raise CertificationError(f"LOADED_ARTIFACT_MISSING:{logical}")
        inventory[logical] = {"path": str(path), "sha256": sha(path)}
    audit_flags = [*flags, "-Q", str(opam / "lib/coq/user-contrib/Ltac2"), "Ltac2"]
    for index in range(21, 32):
        audit_flags.extend(("-Q", str(bridge / "theories" / f"B{index}"), f"B{index}"))
    env = dict(os.environ)
    env["OCAMLPATH"] = str(bridge / "bridge/_build/install/default/lib")
    declarations = {}
    for index, logical in enumerate(AUDIT):
        module = logical.rsplit(".", 1)[0]
        opaque = logical.endswith(".incl_add_x")
        source = output / f"AuditFoundation{index}.v"
        prefix = (
            "From Corelib Require Import Init.Prelude.\n"
            "From Ltac2 Require Import Ltac2 List String.\n"
            'Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".\n'
            'Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".\n'
            'Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".\n'
            f"Require {module}.\n"
            f"Print {logical}.\n"
            f"Print Assumptions {logical}.\n")
        emit = (f'Goal True. emit "foundation" constr:({logical}) '
                f'constr:({logical}) false; exact I. Qed.\n') if opaque else ""
        source.write_text(prefix + emit +
                          f'Goal True. dependency_graph constr:({logical}); exact I. Qed.\n')
        text = execute([str(opam / "bin/rocq"), "c", "-q", *audit_flags, str(source)],
                       output, f"audit-{index}", env=env)
        declaration = read_declaration(text, "foundation") if opaque else None
        graph = read_dependency_graph(text)
        if ((declaration is not None and declaration.canonical != logical)
                or graph["root"] != logical
                or not graph["budget_complete"] or graph["classical_paths"]
                or graph["other_assumption_paths"]
                or any(status == "assumption" for status in graph["nodes"].values())):
            raise CertificationError(f"FOUNDATION_DECLARATION_UNSAFE:{logical}")
        declarations[logical] = {
            "kind": "opaque" if opaque else "transparent",
            "public_type_tree": declaration.public_type.tree if opaque else None,
            "opaque_body_tree": declaration.body.tree if opaque else None,
            "universe_constraints": declaration.constraints if opaque else None,
            "direct_references": sorted({r.canonical for term in
                                         (declaration.public_type, declaration.body)
                                         for r in term.references}) if opaque else None,
            "closure_nodes": [[name, graph["nodes"][name]] for name in sorted(graph["nodes"])],
            "closure_edges": graph["edges"],
            "audit_source_sha256": sha(source),
            "audit_log_sha256": sha(output / f"audit-{index}.log"),
        }
    certificate = {
        "schema": "declassica.selective-sets92-foundation.v1",
        "status": "FOUNDATION_RESEARCH_CHECKED",
        "selection_sha256": SELECTION_SHA256,
        "toolchain_lock_sha256": LOCK_SHA256,
        "certifier_sha256": sha(Path(__file__)),
        "kernel_flags": ["-boot"],
        "root": str(output), "modules": list(MODULES),
        "source_sha256": sources, "vo_sha256": artifacts,
        "loaded_artifacts": inventory,
        "declarations": declarations,
        "kernel_log_sha256": sha(output / "kernel.log"),
    }
    (output / "certificate.json").write_text(json.dumps(certificate, sort_keys=True,
                                                         separators=(",", ":")) + "\n")
    return certificate


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = certify(args.output)
    print(json.dumps({"status": result["status"], "certificate":
                      str(args.output / "certificate.json")}))


if __name__ == "__main__":
    main()
