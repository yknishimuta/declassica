"""Fail-closed local checker for the two known selective Sets research profiles.

This module does not generate proofs and does not issue a formal receipt.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

from declassica.selective_foundation import (check_foundation, check_rr_correspondence,
                                              check_r2_correspondence)
from declassica.selective_verification_core import REPO, Rejected, checked, digest, verify


SCHEMA = "declassica.p02-check-input.v1"
RESULT_SCHEMA = "declassica.p02-local-check.v1"
MODULES = ["Stdlib.Sets.Ensembles", "Stdlib.Sets.Finite_sets", "Stdlib.Sets.Powerset_facts"]
SELECTED = ["Stdlib.Sets.Powerset_Classical_facts.sincl_add_x",
            "Stdlib.Sets.Finite_sets_facts.card_Add_gen"]
CLIENTS = ["B65.SelectedSinclClient", "B65.SelectedCardClient", "B65.CombinedClient"]
R3_CLIENT_BINDINGS = "reports/p04/r3-client-bindings.json"
R3_CLIENT_BINDINGS_SHA256 = "5c2f601bbfa09bde6253435010b0384d304b70b15d3dbf59c0b713cf9a99cddd"
R2_SELECTION = "src/declassica/data/selective_sets92/selection.json"
R2_SELECTION_SHA256 = "08f9a55f1087b2f4652d65d02afd86b502a15354f0992daf951f6f38691e5bf6"
R2_PROFILE = "src/declassica/data/selective_sets92/foundation-profile-r2.json"
R2_PROFILE_SHA256 = "df424aaf71ca2512e48172c8c3b6268e8a14d8127a0985502fd09d1dc3c1b98a"
R2_CLIENT_BINDINGS = "src/declassica/data/selective_sets92/client-bindings-r2.json"
R2_CLIENT_BINDINGS_SHA256 = "209faee1d747424d8bff7f108c163438ffa2ff04041e11286b78582185b339b4"
R2_ORIGINAL_AUDIT_SHA256 = {
    SELECTED[0]: "4457b1400a706e8ce799c8a411cda051d525793dff2ed4aa47bb218b09f34bf4",
    SELECTED[1]: "7d4dd9569174185a8c64d649ecb16162f490a54406dc4338d18ee7ef1cf06c6a",
}
APPROVED = {
    R2_SELECTION_SHA256: {
        "environment_id": "p06-r2-sets92-foundation-v3",
        "toolchain_lock_sha256": "e09b9673553d09d11a78b44a869512469c16d4a64cf25b2a76f1591307e2cfcb",
        "foundation_profile_sha256": R2_PROFILE_SHA256,
    },
    "ad4044a0f76d351a363c7d6503a4f7469d04cab865eb4a2dcad3b5d8f798ac0d": {
        "environment_id": "p01-rr-rocq92-source-rebuild-20261224",
        "toolchain_lock_sha256": "e09b9673553d09d11a78b44a869512469c16d4a64cf25b2a76f1591307e2cfcb",
        "foundation_profile_sha256": "af85f174ff05d70c793bd2f1a9380e983d106b45f603a915b7b2ea31a6958c96",
    },
    "0b9b95f4abdfa97f559472d418d145e523b7590f17747bae1e08b18fa182eac1": {
        "environment_id": "b72-known-sets-foundation",
        "toolchain_lock_sha256": "a91cdda50229b93d6e33a4fed981ca3455fe2fe9953c6f9cd8e30e261e39e2dd",
        "foundation_profile_sha256": "f977ae815b69d8d9bc75edf32daf27cde465cd80efe48ad498a44b318984d342",
    },
}


def object_keys(value: object, expected: set[str], label: str) -> dict:
    if not isinstance(value, dict) or set(value) != expected:
        raise Rejected(f"INPUT_SCHEMA:{label}")
    return value


def repo_file(ref: dict, label: str) -> Path:
    object_keys(ref, {"path", "sha256"}, label)
    path = Path(ref["path"])
    if not re.fullmatch(r"[0-9a-f]{64}", ref["sha256"]):
        raise Rejected(f"UNSAFE_PATH:{label}")
    if path.is_absolute():
        if (label != "frozen" or Path("/private/tmp") not in path.parents
                or path.name != "frozen-check.json"):
            raise Rejected(f"UNSAFE_PATH:{label}")
        target = path
    else:
        if (not path.parts or ".." in path.parts
                or not (path.parts[0] in ("reports", "docs")
                        or path.parts[:3] == ("src", "declassica", "data"))):
            raise Rejected(f"UNSAFE_PATH:{label}")
        target = REPO / path
    if target.resolve() != target or not target.is_file():
        raise Rejected(f"UNSAFE_PATH:{label}")
    return checked(target, ref["sha256"])


def absolute_path(value: str, label: str, roots: tuple[Path, ...]) -> Path:
    path = Path(value)
    if not path.is_absolute() or ".." in path.parts or path.resolve() != path:
        raise Rejected(f"UNSAFE_PATH:{label}")
    if not any(path == root or root in path.parents for root in roots):
        raise Rejected(f"UNSAFE_PATH:{label}")
    return path


def file_state(path: Path) -> tuple[str, int, int, int, str]:
    if path.is_symlink() and path.is_dir():
        stat = path.lstat()
        return "DIRECTORY_LINK", 0, stat.st_mtime_ns, stat.st_ino, os.readlink(path)
    if not path.is_file():
        raise Rejected(f"ARTIFACT_MISSING:{path}")
    stat = path.stat()
    return digest(path), stat.st_size, stat.st_mtime_ns, stat.st_ino, (
        os.readlink(path) if path.is_symlink() else "")


def snapshot(generation: Path, extra: set[Path]) -> dict[str, tuple[str, int, int, int, str]]:
    paths = set(extra)
    for path in generation.rglob("*"):
        if path.is_symlink():
            resolved = path.resolve(strict=True)
            if generation not in resolved.parents:
                raise Rejected(f"ARTIFACT_LINK_OUTSIDE_GENERATION:{path}")
            paths.add(path)
        if path.is_file():
            paths.add(path)
    return {str(path): file_state(path) for path in sorted(paths)}


def generation_content(generation: Path) -> dict[str, str]:
    return {str(path.relative_to(generation)): digest(path)
            for path in generation.rglob("*") if path.is_file()}


def relocate_manifest(manifest: dict, before: Path, after: Path) -> dict:
    relocated = copy.deepcopy(manifest)
    for row in relocated["loaded_artifacts"]:
        path = Path(row["path"])
        if path == before or before in path.parents:
            row["path"] = str(after / path.relative_to(before))
    return relocated


def verify_on_snapshot(frozen: dict, generation: Path, manifest: Path,
                       output: Path, bindings: dict, initial_content: dict[str, str]) -> dict:
    """Run kernel and readback over one private copy, then bind it to the final files."""
    original_manifest = json.loads(manifest.read_text())
    with tempfile.TemporaryDirectory(prefix="p02-snapshot-", dir=output) as temp:
        load_root = Path(temp) / "generation"
        shutil.copytree(generation, load_root)
        if generation_content(load_root) != initial_content:
            raise Rejected("VERIFICATION_SNAPSHOT_COPY_DRIFT")
        copied_manifest = relocate_manifest(original_manifest, generation, load_root)
        (load_root / "manifest.json").write_text(json.dumps(
            copied_manifest, sort_keys=True, separators=(",", ":")) + "\n")
        if relocate_manifest(copied_manifest, load_root, generation) != original_manifest:
            raise Rejected("VERIFICATION_SNAPSHOT_MANIFEST_DRIFT")
        copied_frozen = copy.deepcopy(frozen)
        copied_frozen["generation"] = str(load_root)
        for item in copied_frozen["expected_stage_logs"].values():
            path = Path(item["path"])
            if generation not in path.parents:
                raise Rejected("VERIFICATION_SNAPSHOT_STAGE_PATH")
            item["path"] = str(load_root / path.relative_to(generation))
        files = [path for path in load_root.rglob("*") if path.is_file()]
        directories = sorted((path for path in load_root.rglob("*") if path.is_dir()),
                             key=lambda path: len(path.parts), reverse=True)
        for path in files:
            path.chmod(0o400)
        for path in directories:
            path.chmod(0o500)
        load_root.chmod(0o500)
        try:
            copied_before = snapshot(load_root, set())
            independent = verify(copied_frozen, load_root, output,
                                 load_root / "manifest.json", bindings)
            if snapshot(load_root, set()) != copied_before:
                raise Rejected("VERIFICATION_SNAPSHOT_CHANGED")
        finally:
            load_root.chmod(0o700)
            for path in reversed(directories):
                path.chmod(0o700)
            for path in files:
                path.chmod(0o600)
        raw_kernel = output / "kernel.log"
        raw_text = raw_kernel.read_text()
        (output / "kernel-snapshot-raw.log").write_text(raw_text)
        raw_kernel.write_text(raw_text.replace(str(load_root), "@VERIFICATION_SNAPSHOT@"))
        independent["kernel_log_sha256"] = digest(raw_kernel)
        for item in independent["loaded_artifacts"].values():
            path = Path(item["path"])
            if path == load_root or load_root in path.parents:
                original = generation / path.relative_to(load_root)
                if digest(original) != item["sha256"]:
                    raise Rejected("VERIFIED_ARTIFACT_FINAL_DRIFT")
                item["path"] = str(original)
        for client in independent.get("client_bindings", []):
            if client["generation"] != str(load_root):
                raise Rejected("VERIFICATION_SNAPSHOT_CLIENT_ORIGIN")
            client["generation"] = str(generation)
        independent["manifest_sha256"] = digest(manifest)
        independent["snapshot_binding"] = {
            "verified_generation_content_sha256": hashlib.sha256(json.dumps(
                initial_content, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
            "verified_file_count": len(initial_content),
            "final_matches_verified_snapshot": generation_content(generation) == initial_content,
        }
        if not independent["snapshot_binding"]["final_matches_verified_snapshot"]:
            raise Rejected("VERIFIED_ARTIFACT_FINAL_DRIFT")
        return independent


def pinned_installation_file(root: Path, relative: str, expected: str) -> Path:
    path = root / relative
    if path.is_symlink():
        resolved = path.resolve(strict=True)
        if root not in resolved.parents or not resolved.is_file() or digest(path) != expected:
            raise Rejected(f"TOOLCHAIN_LINK_OR_PIN:{path}")
        return path
    return checked(path, expected)


def fixed_client_bindings(spec: dict, frozen: dict, generation: Path) -> dict | None:
    """Use the pinned selection and normal readback, never post-generation client claims."""
    product = spec.get("toolchain_lock", {}).get("path") == (
        "src/declassica/data/selective_sets92/locks/toolchain.native-dev.lock.json")
    old = frozen.get("input_sha256") == (
        "ad4044a0f76d351a363c7d6503a4f7469d04cab865eb4a2dcad3b5d8f798ac0d")
    if spec.get("profile") != "NATIVE_CIC_STRICT" or not (product or old):
        return None
    binding_path = R2_CLIENT_BINDINGS if product else R3_CLIENT_BINDINGS
    binding_sha = R2_CLIENT_BINDINGS_SHA256 if product else R3_CLIENT_BINDINGS_SHA256
    bindings = json.loads(checked(REPO / binding_path, binding_sha).read_text())
    if (bindings.get("schema") != "declassica.p04-r3-client-bindings.v1"
            or bindings.get("source_selection_sha256") != (
                R2_SELECTION_SHA256 if product else frozen["input_sha256"])
            or [row["logical"] for row in bindings["clients"]] != sorted(CLIENTS)):
        raise Rejected("FIXED_CLIENT_BINDING_SPEC")
    replacements = {
        spec["targets"][name]["candidate_name"].rsplit(".", 1)[0]:
        target.rsplit(".", 1)[0]
        for name, target in frozen["mapping"].items()
    }
    for row in bindings["clients"]:
        logical = row["logical"]
        if logical == "B65.CombinedClient":
            source_ref = spec["combined_client"]
        else:
            target = next(name for name, value in frozen["mapping"].items()
                          if value.rsplit(".", 1)[0] + "Client" == logical)
            target_spec = spec["targets"][target]
            source_ref = {"path": target_spec["client"],
                          "sha256": target_spec["client_sha256"]}
        source = repo_file(source_ref, "fixed_client_source")
        expected = source.read_text()
        for before, after in replacements.items():
            expected = expected.replace(before, after)
        relative = logical.replace(".", "/") + ".v"
        actual = generation / relative
        if (not actual.is_file() or actual.is_symlink()
                or actual.read_bytes() != expected.encode()
                or digest(actual) != row["source_sha256"]
                or frozen["source_hashes"].get(relative) != row["source_sha256"]):
            raise Rejected(f"FIXED_CLIENT_SOURCE_MISMATCH:{logical}")
    return bindings


def check_r2_derived_selection(selection: dict, frozen: dict,
                               generation: Path) -> tuple[dict, set[Path]]:
    path = generation / "verification-selection.json"
    if (frozen.get("input_spec") != str(path)
            or not re.fullmatch(r"[0-9a-f]{64}", frozen.get("input_sha256", ""))):
        raise Rejected("R2_DERIVED_SELECTION_PATH")
    checked(path, frozen["input_sha256"])
    derived = json.loads(path.read_text())
    stripped = copy.deepcopy(derived)
    extra = {path}
    for name in SELECTED:
        short = name.rsplit(".", 1)[-1]
        target = stripped["targets"][name]
        log = generation / f"original-audit-{short}.log"
        if (target.pop("original_audit_log", None) != str(log)
                or target.pop("original_audit_sha256", None)
                != R2_ORIGINAL_AUDIT_SHA256[name]):
            raise Rejected(f"R2_ORIGINAL_AUDIT_ORIGIN:{name}")
        extra.add(checked(log, R2_ORIGINAL_AUDIT_SHA256[name]))
    if stripped != selection:
        raise Rejected("R2_DERIVED_SELECTION_DRIFT")
    return derived, extra


def validate_input(data: dict) -> tuple[dict, dict, dict, Path, Path, set[Path]]:
    object_keys(data, {"schema", "pre_generation", "post_generation"}, "root")
    if data["schema"] != SCHEMA:
        raise Rejected("INPUT_SCHEMA_VERSION")
    pre = object_keys(data["pre_generation"], {"selection", "environment_id"}, "pre_generation")
    post = object_keys(data["post_generation"],
                       {"frozen", "foundation_profile", "generation", "manifest_sha256"},
                       "post_generation")
    selection = repo_file(pre["selection"], "selection")
    product = pre["selection"]["sha256"] == R2_SELECTION_SHA256
    if product and pre["selection"]["path"] != R2_SELECTION:
        raise Rejected("R2_SELECTION_LOCATION")
    approved = APPROVED.get(pre["selection"]["sha256"])
    if approved is None or pre["environment_id"] != approved["environment_id"]:
        raise Rejected("UNSUPPORTED_PRE_GENERATION_INPUT")
    frozen_path = repo_file(post["frozen"], "frozen")
    profile_path = repo_file(post["foundation_profile"], "foundation_profile")
    if product and post["foundation_profile"]["path"] != R2_PROFILE:
        raise Rejected("R2_FOUNDATION_PROFILE_LOCATION")
    if post["foundation_profile"]["sha256"] != approved["foundation_profile_sha256"]:
        raise Rejected("FOUNDATION_PROFILE_UNRECOGNIZED")
    generation = absolute_path(post["generation"], "generation", (Path("/private/tmp"), REPO))
    if not generation.is_dir() or generation == REPO or generation == Path("/private/tmp"):
        raise Rejected("GENERATION_MISSING_OR_UNSCOPED")
    manifest = generation / "manifest.json"
    if not re.fullmatch(r"[0-9a-f]{64}", post["manifest_sha256"]):
        raise Rejected("INPUT_SCHEMA:manifest_sha256")
    checked(manifest, post["manifest_sha256"])
    spec = json.loads(selection.read_text())
    frozen = json.loads(frozen_path.read_text())
    profile = json.loads(profile_path.read_text())
    if product and frozen_path != generation / "frozen-check.json":
        raise Rejected("R2_FROZEN_LOCATION")
    derived_extra = set()
    if product:
        _, derived_extra = check_r2_derived_selection(spec, frozen, generation)
    frozen_generation = Path(frozen.get("generation", ""))
    if not frozen_generation.is_absolute():
        frozen_generation = REPO / frozen_generation
    if (spec.get("schema") != "declassica.b63-selective-input.v1"
            or spec.get("profile") != "NATIVE_CIC_STRICT"
            or spec.get("mode") != "fresh_synthesis"
            or spec.get("destination_namespace") != "B65"
            or spec.get("selected") != SELECTED
            or frozen.get("schema") != "declassica.b66-frozen-check.v1"
            or frozen.get("selected") != SELECTED
            or frozen.get("modules") != MODULES
            or frozen.get("clients") != CLIENTS
            or (not product and frozen.get("input_spec") != pre["selection"]["path"])
            or (not product and frozen.get("input_sha256") != pre["selection"]["sha256"])
            or frozen_generation.resolve() != generation
            or set(frozen.get("mapping", {})) != set(SELECTED)
            or spec.get("toolchain_lock", {}).get("sha256") != approved["toolchain_lock_sha256"]):
        raise Rejected("UNSUPPORTED_SELECTION_SCOPE")
    lock_path = repo_file(spec["toolchain_lock"], "toolchain_lock")
    lock = json.loads(lock_path.read_text())
    root = absolute_path(spec["toolchain_root"], "toolchain_root", (Path("/private/tmp"), REPO))
    if (lock.get("prefix") != str(root) or lock.get("kernel_flags") != ["-boot"]
            or lock.get("rocq") != "9.2.0" or lock.get("rocq_stdlib") != "9.2.0"
            or lock.get("isolated") is not True):
        raise Rejected("KERNEL_OR_TOOLCHAIN_UNRECOGNIZED")
    extra = {selection, frozen_path, profile_path, lock_path, *derived_extra}
    if pre["selection"]["sha256"] == (
            "ad4044a0f76d351a363c7d6503a4f7469d04cab865eb4a2dcad3b5d8f798ac0d"):
        extra.add(checked(REPO / R3_CLIENT_BINDINGS, R3_CLIENT_BINDINGS_SHA256))
    if product:
        extra.add(checked(REPO / R2_CLIENT_BINDINGS, R2_CLIENT_BINDINGS_SHA256))
    for group in ("binaries", "plugins"):
        if not isinstance(lock.get(group), dict):
            raise Rejected("TOOLCHAIN_PIN_INCOMPLETE")
        for relative, expected in lock[group].items():
            if Path(relative).is_absolute() or ".." in Path(relative).parts:
                raise Rejected("TOOLCHAIN_PIN_UNSAFE")
            extra.add(pinned_installation_file(root, relative, expected))
    if not {"bin/rocq", "bin/rocqchk"} <= set(lock["binaries"]):
        raise Rejected("TOOLCHAIN_EXECUTABLE_UNPINNED")
    for item in spec["source_library"]["artifacts"].values():
        path = absolute_path(item["path"], "source_artifact", (root,))
        extra.add(checked(path, item["sha256"]))
    bridge = absolute_path(spec["audit_bridge_root"], "bridge", (Path("/private/tmp"), REPO))
    for item in spec["audit_bridge_artifacts"]:
        path = absolute_path(item["path"], "bridge_artifact", (bridge,))
        extra.add(checked(path, item["sha256"]))
    for item in frozen["expected_stage_logs"].values():
        path = absolute_path(item["path"], "stage_log", (generation,))
        extra.add(checked(path, item["sha256"]))
    for relative in frozen["source_hashes"]:
        path = Path(relative)
        if path.is_absolute() or ".." in path.parts or path.suffix != ".v":
            raise Rejected("GENERATED_SOURCE_PATH_UNSAFE")
    manifest_data = json.loads(manifest.read_text())
    for row in manifest_data.get("loaded_artifacts", []):
        path = absolute_path(row["path"], "loaded_artifact", (root, generation))
        extra.add(checked(path, row["sha256"]))
    check_foundation(frozen, generation, profile)
    if pre["environment_id"].startswith("p01-rr-"):
        check_rr_correspondence(spec, generation, profile, pre["environment_id"])
        extra.add(checked(REPO / profile["correspondence"]["path"],
                          profile["correspondence"]["sha256"]))
    if product:
        check_r2_correspondence(spec, generation, profile,
                                R2_SELECTION_SHA256, pre["environment_id"])
        certified = profile["certified_basis"]
        anchor = checked(REPO / certified["anchor_path"], certified["anchor_sha256"])
        anchor_data = json.loads(anchor.read_text())
        certificate = checked(Path(anchor_data["certificate"]["path"]),
                              certified["certificate_sha256"])
        cert_data = json.loads(certificate.read_text())
        binding = manifest_data.get("foundation_certification")
        if (certified["certificate_sha256"] != anchor_data["certificate"]["sha256"]
                or binding is None
                or binding.get("anchor_sha256") != certified["anchor_sha256"]
                or binding.get("certificate_sha256") != certified["certificate_sha256"]
                or binding.get("module_vo_sha256") != cert_data["vo_sha256"]):
            raise Rejected("R2_FOUNDATION_BINDING")
        extra.update({anchor, certificate})
        for row in cert_data["loaded_artifacts"].values():
            extra.add(checked(Path(row["path"]), row["sha256"]))
    return spec, frozen, profile, generation, manifest, extra


def check(data: dict, output: Path) -> dict:
    spec, frozen, profile, generation, manifest, extra = validate_input(data)
    before = snapshot(generation, extra)
    content_before = generation_content(generation)
    certified_result = None
    if data["pre_generation"]["selection"]["sha256"] == R2_SELECTION_SHA256:
        from .selective_foundation_verify import verify as verify_foundation
        basis = profile["certified_basis"]
        certified_result = verify_foundation(REPO / basis["anchor_path"],
                                             basis["anchor_sha256"],
                                             output / "foundation-recheck")
        if certified_result["status"] != "FOUNDATION_CERTIFIED":
            raise Rejected("R2_FOUNDATION_RECHECK")
    original_env = dict(os.environ)
    root = Path(spec["toolchain_root"])
    bridge = Path(spec["audit_bridge_root"])
    try:
        os.environ.clear()
        os.environ.update({
            "PATH": f"{root / 'bin'}:/usr/bin:/bin",
            "HOME": str(output), "TMPDIR": "/private/tmp", "LC_ALL": "C",
            "OCAMLPATH": str(bridge / "bridge/_build/install/default/lib"),
            "CAML_LD_LIBRARY_PATH": str(root / "lib/stublibs"),
        })
        bindings = fixed_client_bindings(spec, frozen, generation)
        independent = verify_on_snapshot(frozen, generation, manifest, output,
                                         bindings, content_before)
    finally:
        os.environ.clear()
        os.environ.update(original_env)
    after = snapshot(generation, extra)
    if before != after:
        raise Rejected("ARTIFACT_CHANGED_DURING_CHECK")
    if independent.get("status") != "RESEARCH_CHECKED":
        raise Rejected("INDEPENDENT_READBACK_INCOMPLETE")
    return {
        "schema": RESULT_SCHEMA, "status": "P02_LOCAL_CHECKED",
        "acceptance_contract": "NOT_ACTIVATED", "formal_verified": False,
        "input_sha256": hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest(),
        "environment_id": data["pre_generation"]["environment_id"],
        "selection_sha256": data["pre_generation"]["selection"]["sha256"],
        "foundation_profile_sha256": data["post_generation"]["foundation_profile"]["sha256"],
        "candidate_stage_timing": "within_generation_before_final_vo",
        "manifest_sha256": digest(manifest),
        "generated_file_count": len([p for p in generation.rglob("*.vo")]),
        "checked_files": len(before), "independent": independent,
        "foundation_certification": certified_result,
        "snapshot_raw_kernel_log_sha256": digest(output / "kernel-snapshot-raw.log"),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="P02 local selective checker")
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if (args.output.parent != Path("/private/tmp")
            or not args.output.name.startswith("declassica-p02-")
            or ".." in args.output.parts or args.output.resolve() != args.output):
        raise SystemExit("UNSAFE_OUTPUT_PATH")
    input_path = args.input if args.input.is_absolute() else Path.cwd() / args.input
    product_input = (input_path.name == "p02-input.json"
                     and Path("/private/tmp") in input_path.parents)
    if (input_path.resolve() != input_path
            or not (REPO / "reports/p02" in input_path.parents or product_input)
            or not input_path.is_file() or input_path.is_symlink()):
        raise SystemExit("UNSAFE_INPUT_PATH")
    if args.output.exists():
        raise SystemExit("IMMUTABLE_OUTPUT_EXISTS")
    args.output.mkdir(parents=True)
    try:
        input_before = file_state(input_path)
        result = check(json.loads(input_path.read_text()), args.output)
        if file_state(input_path) != input_before:
            raise Rejected("INPUT_CHANGED_DURING_CHECK")
        result["input_file_sha256"] = digest(input_path)
    except Exception as error:
        result = {"schema": RESULT_SCHEMA, "status": "REJECTED",
                  "reason": f"{type(error).__name__}:{error}",
                  "acceptance_contract": "NOT_ACTIVATED", "formal_verified": False}
    (args.output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "reason": result.get("reason"),
                      "output": str(args.output)}))
    if result["status"] != "P02_LOCAL_CHECKED":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
