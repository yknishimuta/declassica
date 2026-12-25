"""Generation-scoped receipt for the fixed standard-local Sets path."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

from .native_dependencies import read_dependency_graph
from .native_materialize import read_declaration
from .native_protocol import canonical, strict_json
from .selective_product_checker import (CLIENTS, MODULES, REPO, R2_CLIENT_BINDINGS_SHA256,
                                        R2_PROFILE_SHA256, R2_SELECTION_SHA256, SELECTED,
                                        check)
from .selective_verification_core import Rejected, check_expected_candidate, digest, relocate


SCHEMA = "declassica.selective-local-receipt.v1"
ANCHOR_SCHEMA = "declassica.selective-local-checker-anchor.v1"
UNVERIFIED = ["Rocq 9.3 foundation audit", "B34-G full regression",
              "arbitrary external libraries", "whole source-library interface",
              "same-UID intentional concurrent artifact replacement (S02)",
              "enhanced OS isolation", "issuer authentication"]


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise Rejected(reason)


def sha_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def stable_result(result: dict) -> dict:
    stable = dict(result)
    stable.pop("snapshot_raw_kernel_log_sha256", None)
    return stable


def anchored(path: Path, expected_sha256: str) -> dict:
    require(re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is not None
            and path.is_file() and not path.is_symlink()
            and digest(path) == expected_sha256, "EXTERNAL_ANCHOR_PIN")
    anchor = strict_json(path.read_bytes())
    require(type(anchor) is dict and set(anchor) == {
        "schema", "id", "checker_commit", "selection_sha256", "toolchain_lock_sha256",
        "foundation_anchor_sha256", "foundation_profile_sha256",
        "client_bindings_sha256", "checker_sources", "receipt_source",
        "environment_id", "scope"} and anchor["schema"] == ANCHOR_SCHEMA,
        "ANCHOR_SCHEMA")
    require(anchor["selection_sha256"] == R2_SELECTION_SHA256
            and anchor["foundation_profile_sha256"] == R2_PROFILE_SHA256
            and anchor["client_bindings_sha256"] == R2_CLIENT_BINDINGS_SHA256
            and anchor["environment_id"] == "p06-r2-sets92-foundation-v3"
            and anchor["scope"] == "Rocq 9.2.0 -boot; fixed Sets two theorems and three clients",
            "ANCHOR_SCOPE")
    expected_sources = {
        "src/declassica/selective_product_checker.py",
        "src/declassica/selective_verification_core.py",
        "src/declassica/selective_foundation.py",
        "src/declassica/selective_foundation_verify.py",
        "src/declassica/selective_foundation_certify.py",
    }
    require(type(anchor["checker_sources"]) is dict
            and set(anchor["checker_sources"]) == expected_sources,
            "ANCHOR_CHECKER_SCOPE")
    for relative, expected in anchor["checker_sources"].items():
        require(re.fullmatch(r"[0-9a-f]{64}", expected) is not None
                and digest(REPO / relative) == expected,
                "ANCHOR_CHECKER_CODE_DRIFT")
    from . import (selective_foundation, selective_foundation_certify,
                   selective_foundation_verify, selective_product_checker,
                   selective_verification_core)
    running = {"selective_foundation.py": selective_foundation,
               "selective_foundation_certify.py": selective_foundation_certify,
               "selective_foundation_verify.py": selective_foundation_verify,
               "selective_product_checker.py": selective_product_checker,
               "selective_verification_core.py": selective_verification_core}
    for name, module in running.items():
        require(digest(Path(module.__file__)) == anchor["checker_sources"][
            "src/declassica/" + name], "ANCHOR_RUNNING_CHECKER_DRIFT")
    require(anchor["receipt_source"] == digest(Path(__file__))
            and anchor["foundation_anchor_sha256"] == digest(
                REPO / "src/declassica/data/selective_sets92/foundation-anchor-r2.json")
            and anchor["toolchain_lock_sha256"] == digest(
                REPO / "src/declassica/data/selective_sets92/locks/toolchain.native-dev.lock.json"),
            "ANCHOR_FIXED_INPUT_DRIFT")
    return anchor


def input_scope(check_input: dict, generation: Path, anchor: dict) -> None:
    require(check_input["pre_generation"] == {
        "selection": {"path": "src/declassica/data/selective_sets92/selection.json",
                      "sha256": anchor["selection_sha256"]},
        "environment_id": anchor["environment_id"]}, "RECEIPT_SELECTION_SCOPE")
    post = check_input["post_generation"]
    require(post["generation"] == str(generation)
            and post["foundation_profile"] == {
                "path": "src/declassica/data/selective_sets92/foundation-profile-r2.json",
                "sha256": anchor["foundation_profile_sha256"]}
            and post["manifest_sha256"] == digest(generation / "manifest.json"),
            "RECEIPT_GENERATION_SCOPE")


def observed(check_input: dict, generation: Path, result: dict,
             checker_output: Path, anchor: dict, anchor_sha256: str) -> dict:
    input_scope(check_input, generation, anchor)
    require(result.get("status") == "P02_LOCAL_CHECKED"
            and result.get("formal_verified") is False
            and result.get("independent", {}).get("status") == "RESEARCH_CHECKED"
            and result.get("foundation_certification", {}).get("status") == "FOUNDATION_CERTIFIED"
            and result.get("selection_sha256") == anchor["selection_sha256"]
            and result.get("foundation_profile_sha256") == anchor["foundation_profile_sha256"]
            and result.get("manifest_sha256") == digest(generation / "manifest.json"),
            "RECEIPT_P02_INCOMPLETE")
    manifest = strict_json((generation / "manifest.json").read_bytes())
    require(manifest["selected"] == SELECTED and manifest["modules"] == MODULES
            and manifest["fixed_clients"] == CLIENTS
            and manifest["foundation_certification"]["anchor_sha256"]
            == anchor["foundation_anchor_sha256"], "RECEIPT_MANIFEST_SCOPE")
    generated = {str(path.relative_to(generation)): digest(path)
                 for path in generation.rglob("*.vo")}
    require(generated == manifest["generated"], "RECEIPT_GENERATED_DRIFT")
    loaded = result["independent"]["loaded_artifacts"]
    claimed = {row["logical"]: {"path": row["path"], "sha256": row["sha256"]}
               for row in manifest["loaded_artifacts"]}
    require(loaded == claimed and len(loaded) == len(manifest["loaded_artifacts"]),
            "RECEIPT_LOADED_DRIFT")
    root = Path(strict_json((REPO / "src/declassica/data/selective_sets92/selection.json").read_bytes())
                ["toolchain_root"])
    loaded_rows = []
    for logical, row in sorted(loaded.items()):
        path = Path(row["path"])
        require(path.is_absolute() and path.is_file() and not path.is_symlink()
                and digest(path) == row["sha256"], "RECEIPT_LOAD_CONTENT")
        if generation in path.parents:
            origin, relative = "generation", str(path.relative_to(generation))
        elif root in path.parents:
            origin, relative = "toolchain", str(path.relative_to(root))
        else:
            raise Rejected("RECEIPT_LOAD_ORIGIN")
        loaded_rows.append({"logical": logical, "origin": origin,
                            "relative_path": relative, "sha256": row["sha256"]})
    derived = strict_json((generation / "verification-selection.json").read_bytes())
    frozen = strict_json((generation / "frozen-check.json").read_bytes())
    declarations = []
    for index, name in enumerate(SELECTED):
        actual_log = checker_output / f"readback-{index}.log"
        actual = read_declaration(actual_log.read_text(), "readback")
        graph = read_dependency_graph(actual_log.read_text())
        target = frozen["mapping"][name]
        stage = Path(frozen["expected_stage_logs"][name]["path"])
        expected = read_declaration(stage.read_text(), "candidate")
        original_log = Path(derived["targets"][name]["original_audit_log"])
        original = read_declaration(original_log.read_text(),
                                    derived["targets"][name]["original_audit_label"])
        check_expected_candidate(actual, expected, target, name)
        mapped = relocate(original.public_type.tree, name.rsplit(".", 1)[0],
                          target.rsplit(".", 1)[0],
                          derived["targets"][name]["original_universe_display"],
                          derived["targets"][name]["candidate_universe_display"])
        require(actual.canonical == target and actual.public_type.tree == mapped
                and actual.constraints == original.constraints and graph["root"] == target
                and graph["budget_complete"] and not graph["classical_paths"]
                and not graph["other_assumption_paths"],
                f"RECEIPT_DECLARATION_DRIFT:{name}")
        declarations.append({
            "original": name, "generated": target,
            "original_type": original.public_type.tree,
            "generated_type": actual.public_type.tree,
            "universe_constraints": actual.constraints,
            "candidate_body": expected.body.tree,
            "actual_opaque_body": actual.body.tree,
            "direct_dependencies": sorted({r.canonical for term in
                                           (actual.public_type, actual.body)
                                           for r in term.references}),
            "closure_nodes": [[node, graph["nodes"][node]] for node in sorted(graph["nodes"])],
            "closure_edges": graph["edges"],
            "axioms": [],
            "readback_log_sha256": digest(actual_log),
            "original_audit_log_sha256": digest(original_log),
            "candidate_stage_log_sha256": digest(stage),
        })
    clients = result["independent"]["client_bindings"]
    require([row["logical"] for row in clients] == sorted(CLIENTS),
            "RECEIPT_CLIENT_SCOPE")
    for client in clients:
        for index, declaration in enumerate(client["declarations"]):
            short = client["logical"].rsplit(".", 1)[-1]
            log = checker_output / f"client-readback-{short}-{index}.log"
            require(digest(log) == declaration["readback_log_sha256"],
                    "RECEIPT_CLIENT_READBACK")
    kernel = checker_output / "kernel.log"
    require(digest(kernel) == result["independent"]["kernel_log_sha256"]
            and "Axioms: <none>" in kernel.read_text(), "RECEIPT_KERNEL")
    return {
        "schema": SCHEMA,
        "trust_model": "trusted standard-local same-UID; intentional concurrent modification excluded",
        "scope": {"selected": SELECTED, "foundation": MODULES,
                  "clients": CLIENTS, "whole_library_preserved": False},
        "pre_generation": {
            "selection_sha256": anchor["selection_sha256"],
            "toolchain_lock_sha256": anchor["toolchain_lock_sha256"],
            "foundation_anchor_sha256": anchor["foundation_anchor_sha256"],
            "foundation_profile_sha256": anchor["foundation_profile_sha256"],
            "client_bindings_sha256": anchor["client_bindings_sha256"],
            "checker_anchor_sha256": anchor_sha256,
            "checker_commit": anchor["checker_commit"],
            "checker_sources": anchor["checker_sources"],
            "receipt_source_sha256": anchor["receipt_source"],
        },
        "post_generation": {
            "generation_id": digest(generation / "manifest.json"),
            "manifest_sha256": digest(generation / "manifest.json"),
            "foundation_certificate_sha256": manifest["foundation_certification"]["certificate_sha256"],
            "foundation_vo_sha256": manifest["foundation_certification"]["module_vo_sha256"],
            "generated_artifacts": [{"path": relative, "sha256": value}
                                    for relative, value in sorted(generated.items())],
            "loaded_artifacts": loaded_rows,
            "declarations": declarations,
            "clients": clients,
            "kernel": {"flags": ["-boot"], "log_sha256": digest(kernel),
                       "axioms": [], "success": True},
            "p02_result_canonical_sha256": sha_bytes(canonical(stable_result(result))),
        },
        "decision": {"status": "SELECTIVE_LOCAL_CHECKED",
                     "unverified": UNVERIFIED},
    }


def issue(check_input_path: Path, saved_result_path: Path, anchor_path: Path,
          anchor_sha256: str, output: Path) -> Path:
    require(not output.exists(), "ISSUE_OUTPUT_EXISTS")
    anchor = anchored(anchor_path, anchor_sha256)
    check_input = strict_json(check_input_path.read_bytes())
    generation = Path(check_input["post_generation"]["generation"])
    input_scope(check_input, generation, anchor)
    saved = strict_json(saved_result_path.read_bytes())
    require(saved.get("input_file_sha256") == digest(check_input_path),
            "SAVED_P02_INPUT_DRIFT")
    output.mkdir(parents=True)
    rerun_dir = output / "issuer-check"
    rerun_dir.mkdir()
    rerun = check(check_input, rerun_dir)
    rerun["input_file_sha256"] = digest(check_input_path)
    require(canonical(stable_result(rerun)) == canonical(stable_result(saved)),
            "SAVED_P02_RESULT_DRIFT")
    payload = observed(check_input, generation, rerun, rerun_dir,
                       anchor, anchor_sha256)
    raw = canonical({"payload": payload,
                     "payload_sha256": sha_bytes(canonical(payload))}) + b"\n"
    receipt = output / "receipt.json"
    with receipt.open("xb") as stream:
        stream.write(raw)
        stream.flush()
    return receipt


def verify_receipt(receipt_path: Path, check_input_path: Path, anchor_path: Path,
                   anchor_sha256: str, output: Path) -> dict:
    require(not output.exists(), "VERIFY_OUTPUT_EXISTS")
    anchor = anchored(anchor_path, anchor_sha256)
    raw = receipt_path.read_bytes()
    container = strict_json(raw)
    require(type(container) is dict and set(container) == {"payload", "payload_sha256"}
            and raw == canonical(container) + b"\n"
            and sha_bytes(canonical(container["payload"])) == container["payload_sha256"]
            and container["payload"].get("schema") == SCHEMA,
            "RECEIPT_FORMAT")
    check_input = strict_json(check_input_path.read_bytes())
    generation = Path(check_input["post_generation"]["generation"])
    input_scope(check_input, generation, anchor)
    output.mkdir(parents=True)
    rerun_dir = output / "independent-check"
    rerun_dir.mkdir()
    result = check(check_input, rerun_dir)
    result["input_file_sha256"] = digest(check_input_path)
    expected = observed(check_input, generation, result, rerun_dir,
                        anchor, anchor_sha256)
    require(canonical(container["payload"]) == canonical(expected),
            "RECEIPT_INDEPENDENT_MISMATCH")
    report = {"schema": "declassica.selective-local-receipt-verification.v1",
              "status": "SELECTIVE_LOCAL_VERIFIED",
              "receipt_sha256": digest(receipt_path),
              "external_checker_anchor_sha256": anchor_sha256,
              "foundation_anchor_sha256": anchor["foundation_anchor_sha256"],
              "generation_id": expected["post_generation"]["generation_id"],
              "selected": SELECTED, "clients": CLIENTS,
              "scope": "fixed Rocq 9.2 Sets only", "unverified": UNVERIFIED}
    (output / "result.json").write_bytes(canonical(report) + b"\n")
    return report
