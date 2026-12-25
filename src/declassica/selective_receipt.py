"""Unsigned, local selective receipt and its three-stage verifier.

The externally pinned trust anchor is never obtained from the receipt.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

from .native_dependencies import read_dependency_graph
from .native_materialize import NATIVE_CODEC, read_declaration
from .native_protocol import canonical, strict_json
from .selective_verification_core import (REPO, Rejected, check_actual_graph,
                                           check_expected_candidate, digest, relocate)


SCHEMA = "declassica.selective-local-receipt.v2"
ANCHOR_SCHEMA = "declassica.p04-r3-trust-anchor.v1"
VERIFY_SCHEMA = "declassica.p04-r3-receipt-verification.v1"
HASH = re.compile(r"[0-9a-f]{64}\Z")
UNVERIFIED = sorted(["B34-G full regression", "Declassica full regression",
                     "arbitrary foundation", "formal selective acceptance",
                     "P04 adversarial real-vo end-to-end controls",
                     "issuer authentication", "whole source-library interface"])


def require(test: bool, reason: str) -> None:
    if not test:
        raise Rejected(reason)


def fields(value: object, names: set[str], reason: str) -> dict:
    require(type(value) is dict and set(value) == names, reason)
    return value


def sha_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def strict_file(path: Path) -> dict:
    value = strict_json(path.read_bytes())
    require(type(value) is dict, "JSON_OBJECT_REQUIRED")
    return value


def reference(ref: dict, reason: str) -> Path:
    fields(ref, {"path", "sha256"}, reason)
    require(type(ref["path"]) is str and type(ref["sha256"]) is str
            and HASH.fullmatch(ref["sha256"]) is not None, reason)
    relative = PurePosixPath(ref["path"])
    require(not relative.is_absolute() and relative.parts
            and relative.parts[0] in {"reports", "src"}
            and all(part not in {"", ".", ".."} for part in relative.parts)
            and str(relative) == ref["path"], reason)
    path = REPO.joinpath(*relative.parts)
    require(path.resolve() == path and path.is_file() and not path.is_symlink()
            and digest(path) == ref["sha256"], reason)
    return path


def path_ref(path: Path) -> dict:
    return {"path": str(path.relative_to(REPO)), "sha256": digest(path)}


def safe_relative(value: str) -> Path:
    require(type(value) is str and value and "\\" not in value, "ARTIFACT_PATH")
    relative = PurePosixPath(value)
    require(not relative.is_absolute() and str(relative) == value
            and all(part not in {"", ".", ".."} for part in relative.parts),
            "ARTIFACT_PATH")
    return Path(*relative.parts)


def sorted_unique(values: list, reason: str) -> None:
    require(type(values) is list and values == sorted(values)
            and len(values) == len(set(map(lambda x: canonical(x), values))), reason)


def universe_view(tree) -> list:
    found: set[bytes] = set()

    def visit(node):
        if isinstance(node, (tuple, list)):
            if node and type(node[0]) is str and node[0] == "type" and len(node) == 3:
                found.add(canonical(["type", node[1], node[2]]))
            elif node and type(node[0]) is str and node[0] in {"const", "ind", "ctor"}:
                found.add(canonical([node[0], node[2], node[-1]]))
            for child in node:
                visit(child)

    visit(tree)
    return [json.loads(raw) for raw in sorted(found)]


def repo_source_sha_at(commit: str, relative: str) -> str:
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "COMMIT_ID")
    result = subprocess.run(["git", "show", f"{commit}:{relative}"], cwd=REPO,
                            capture_output=True, timeout=10, check=False)
    require(result.returncode == 0, "IMPLEMENTATION_COMMIT_MISSING")
    return sha_bytes(result.stdout)


def trust_anchor(path: Path, expected_sha256: str, *, inspect_artifacts: bool = True) -> dict:
    require(path.is_file() and not path.is_symlink() and path.resolve() == path,
            "EXTERNAL_TRUST_PATH")
    require(HASH.fullmatch(expected_sha256) is not None and digest(path) == expected_sha256,
            "EXTERNAL_TRUST_PIN_MISMATCH")
    anchor = strict_file(path)
    fields(anchor, {"schema", "p02_implementation_commit", "environment_id",
                    "generation", "manifest_sha256", "p02_input", "selection",
                    "frozen", "foundation_profile", "toolchain_lock", "p02_result",
                    "readback_logs", "kernel_log", "kernel_log_content_sha256", "checker_sources",
                    "receipt_source", "receipt_schema", "client_binding_spec",
                    "client_readback_logs"}, "ANCHOR_SCHEMA")
    require(anchor["schema"] == ANCHOR_SCHEMA and type(anchor["checker_sources"]) is dict
            and len(anchor["checker_sources"]) == 3, "ANCHOR_SCHEMA")
    if not inspect_artifacts:
        return anchor
    for key in ("p02_input", "selection", "frozen", "foundation_profile",
                "toolchain_lock", "p02_result", "kernel_log", "receipt_source",
                "receipt_schema", "client_binding_spec"):
        reference(anchor[key], f"ANCHOR_{key.upper()}")
    for row in anchor["readback_logs"]:
        fields(row, {"original", "path", "sha256"}, "ANCHOR_READBACK")
        reference({"path": row["path"], "sha256": row["sha256"]}, "ANCHOR_READBACK")
    require(len(anchor["readback_logs"]) == 2
            and len({r["original"] for r in anchor["readback_logs"]}) == 2,
            "ANCHOR_READBACK")
    for row in anchor["client_readback_logs"]:
        fields(row, {"logical", "path", "sha256"}, "ANCHOR_CLIENT_READBACK")
        reference({"path": row["path"], "sha256": row["sha256"]},
                  "ANCHOR_CLIENT_READBACK")
    require(len(anchor["client_readback_logs"]) == 4
            and len({r["logical"] for r in anchor["client_readback_logs"]}) == 4,
            "ANCHOR_CLIENT_READBACK")
    expected_sources = {
        "src/declassica/selective_product_checker.py",
        "src/declassica/selective_verification_core.py",
        "src/declassica/selective_foundation.py",
    }
    require(set(anchor["checker_sources"]) == expected_sources, "ANCHOR_CHECKER_SCOPE")
    for relative, expected in anchor["checker_sources"].items():
        require(HASH.fullmatch(expected) is not None
                and digest(REPO / relative) == expected
                and repo_source_sha_at(anchor["p02_implementation_commit"], relative) == expected,
                "EXTERNAL_CHECKER_PIN_MISMATCH")
    from .selective_product_checker import (APPROVED, REPO as CHECKER_REPO,
                                            R3_CLIENT_BINDINGS,
                                            R3_CLIENT_BINDINGS_SHA256)
    require(CHECKER_REPO == REPO and anchor["selection"]["sha256"] in APPROVED
            and APPROVED[anchor["selection"]["sha256"]]["environment_id"]
            == anchor["environment_id"], "ANCHOR_SCOPE")
    require(anchor["client_binding_spec"] == {"path": R3_CLIENT_BINDINGS,
            "sha256": R3_CLIENT_BINDINGS_SHA256}, "ANCHOR_CLIENT_BINDINGS")
    require(anchor["receipt_source"]["path"] == "src/declassica/selective_receipt.py"
            and anchor["receipt_source"]["sha256"] == digest(Path(__file__)),
            "EXTERNAL_RECEIPT_CODE_PIN_MISMATCH")
    require(anchor["receipt_schema"]["path"] == "reports/p04/receipt-schema-r3.json",
            "EXTERNAL_RECEIPT_SCHEMA_PIN_MISMATCH")
    generation = Path(anchor["generation"])
    require(generation.is_absolute() and generation.resolve() == generation
            and generation.is_dir() and generation.parent == Path("/private/tmp")
            and generation.name == "declassica-p01-rr-a2-run", "ANCHOR_GENERATION")
    require(HASH.fullmatch(anchor["manifest_sha256"]) is not None
            and digest(generation / "manifest.json") == anchor["manifest_sha256"],
            "EXTERNAL_GENERATION_PIN_MISMATCH")
    require(HASH.fullmatch(anchor["kernel_log_content_sha256"]) is not None,
            "ANCHOR_KERNEL_LOG")
    return anchor


def observed_payload(anchor: dict, p02_result: dict | None = None) -> dict:
    """Reconstruct receipt content from pinned inputs and observed artifacts."""
    from .selective_product_checker import CLIENTS, MODULES, SELECTED
    input_spec = strict_file(reference(anchor["p02_input"], "P02_INPUT"))
    binding_spec = strict_file(reference(anchor["client_binding_spec"], "CLIENT_BINDINGS"))
    selection = strict_file(reference(anchor["selection"], "SELECTION"))
    frozen = strict_file(reference(anchor["frozen"], "FROZEN"))
    profile = strict_file(reference(anchor["foundation_profile"], "FOUNDATION"))
    lock = strict_file(reference(anchor["toolchain_lock"], "TOOLCHAIN"))
    result = p02_result or strict_file(reference(anchor["p02_result"], "P02_RESULT"))
    generation = Path(anchor["generation"])
    manifest_path = generation / "manifest.json"
    require(digest(manifest_path) == anchor["manifest_sha256"], "MANIFEST_DRIFT")
    manifest = strict_file(manifest_path)
    require(input_spec["pre_generation"]["selection"] == anchor["selection"]
            and input_spec["post_generation"]["frozen"] == anchor["frozen"]
            and input_spec["post_generation"]["foundation_profile"] == anchor["foundation_profile"]
            and input_spec["post_generation"]["generation"] == str(generation)
            and input_spec["post_generation"]["manifest_sha256"] == anchor["manifest_sha256"]
            and result.get("schema") == "declassica.p02-local-check.v1"
            and result.get("status") == "P02_LOCAL_CHECKED"
            and result.get("formal_verified") is False
            and result.get("acceptance_contract") == "NOT_ACTIVATED"
            and result.get("input_file_sha256") == anchor["p02_input"]["sha256"]
            and result.get("selection_sha256") == anchor["selection"]["sha256"]
            and result.get("foundation_profile_sha256") == anchor["foundation_profile"]["sha256"]
            and result.get("manifest_sha256") == anchor["manifest_sha256"]
            and result.get("environment_id") == anchor["environment_id"]
            and result.get("candidate_stage_timing") == "within_generation_before_final_vo"
            and result.get("independent", {}).get("status") == "RESEARCH_CHECKED"
            and result["independent"].get("acceptance_contract") == "NOT_ACTIVATED"
            and selection.get("selected") == SELECTED
            and frozen.get("selected") == SELECTED
            and frozen.get("modules") == MODULES
            and frozen.get("clients") == CLIENTS
            and manifest.get("selected") == SELECTED
            and manifest.get("fixed_clients") == CLIENTS
            and manifest.get("kernel_context_axioms") == []
            and manifest.get("acceptance_contract") == "NOT_ACTIVATED"
            and lock.get("kernel_flags") == ["-boot"]
            and selection["toolchain_lock"] == anchor["toolchain_lock"]
            and selection["profile"] == "NATIVE_CIC_STRICT", "P02_EVIDENCE_INCOMPLETE")
    root = Path(selection["toolchain_root"])
    require(root == Path(lock["prefix"]), "TOOLCHAIN_ROOT")
    generated = manifest["generated"]
    require(type(generated) is dict and len(generated) == result["generated_file_count"],
            "GENERATED_INVENTORY")
    actual_generated = {str(path.relative_to(generation)): digest(path)
                        for path in generation.rglob("*.vo")}
    require(generated == actual_generated, "GENERATED_ARTIFACT_DRIFT")
    generated_rows = []
    for relative, expected in generated.items():
        path = safe_relative(relative)
        require(path.suffix == ".vo" and digest(generation / path) == expected,
                "GENERATED_ARTIFACT_DRIFT")
        generated_rows.append({"relative_path": relative, "sha256": expected})
    generated_rows.sort(key=lambda row: row["relative_path"])
    loaded = result["independent"]["loaded_artifacts"]
    require(type(loaded) is dict and len(loaded) == len(manifest["loaded_artifacts"]),
            "LOADED_INVENTORY")
    kernel_path = reference(anchor["kernel_log"], "KERNEL_LOG")
    kernel_raw = gzip.decompress(kernel_path.read_bytes())
    kernel_text = kernel_raw.decode()
    kernel_raw_sha256 = sha_bytes(kernel_raw)
    require(kernel_raw_sha256 == anchor["kernel_log_content_sha256"]
            and result["independent"]["kernel_log_sha256"] == kernel_raw_sha256
            and "Modules were successfully checked" in kernel_text
            and "Axioms: <none>" in kernel_text, "KERNEL_EVIDENCE")
    observed_loads = sorted(set(re.findall(r"^Checking library: (\S+)$", kernel_text, re.M)))
    require(observed_loads == sorted(loaded), "KERNEL_LOAD_SET")
    loaded_rows = []
    for logical in sorted(loaded):
        item = loaded[logical]
        path = Path(item["path"])
        require(path.is_absolute() and path.resolve() == path and path.is_file()
                and not path.is_symlink() and digest(path) == item["sha256"],
                "LOADED_ARTIFACT_DRIFT")
        if generation in path.parents:
            origin, relative = "generation", str(path.relative_to(generation))
        elif root in path.parents:
            origin, relative = "toolchain", str(path.relative_to(root))
        else:
            raise Rejected("LOADED_ARTIFACT_OUTSIDE_ROOTS")
        safe_relative(relative)
        loaded_rows.append({"logical": logical, "root": origin,
                            "relative_path": relative, "sha256": item["sha256"]})
    claimed_loads = {row["logical"]: {"path": row["path"], "sha256": row["sha256"]}
                     for row in manifest["loaded_artifacts"]}
    require(claimed_loads == loaded and len(claimed_loads) == len(manifest["loaded_artifacts"]),
            "MANIFEST_LOAD_DRIFT")
    declarations = []
    observed_references: set[str] = set()
    readbacks = {row["original"]: row for row in anchor["readback_logs"]}
    for index, name in enumerate(SELECTED):
        row = readbacks[name]
        log_path = reference({"path": row["path"], "sha256": row["sha256"]},
                             "READBACK_LOG")
        log = gzip.open(log_path, "rt").read() if log_path.suffix == ".gz" else log_path.read_text()
        actual = read_declaration(log, "readback")
        graph = read_dependency_graph(log)
        target = frozen["mapping"][name]
        require(actual.canonical == target and graph["root"] == target,
                "DECLARATION_IDENTITY")
        check_actual_graph(graph, target, MODULES)
        observed_references.update(graph["nodes"])
        target_spec = selection["targets"][name]
        original_log = reference({"path": target_spec["original_audit_log"],
                                  "sha256": target_spec["original_audit_sha256"]},
                                 "ORIGINAL_AUDIT")
        original = read_declaration(original_log.read_text(),
                                    target_spec["original_audit_label"])
        require(original.canonical == name, "ORIGINAL_DECLARATION")
        stage_ref = frozen["expected_stage_logs"][name]
        stage_path = Path(stage_ref["path"])
        require(generation in stage_path.parents and digest(stage_path) == stage_ref["sha256"],
                "CANDIDATE_STAGE")
        expected = read_declaration(stage_path.read_text(), "candidate")
        check_expected_candidate(actual, expected, target, name)
        mapped_type = relocate(original.public_type.tree, name.rsplit(".", 1)[0],
                               target.rsplit(".", 1)[0],
                               target_spec["original_universe_display"],
                               target_spec["candidate_universe_display"])
        require(actual.public_type.tree == mapped_type
                and actual.constraints == original.constraints,
                "ORIGINAL_PUBLIC_TYPE_OR_UNIVERSE")
        p02_row = result["independent"]["declarations"][name]
        require(p02_row["generated"] == target
                and p02_row["public_type_exact"] is True
                and p02_row["body_exact_against_pre_generation_stage"] is True
                and p02_row["universe_constraints_exact"] is True
                and p02_row["complete_graph"] is True
                and p02_row["assumptions"] == []
                and p02_row["actual_body_sha256"] == actual.body.sha256
                and p02_row["graph_nodes"] == len(graph["nodes"]),
                "P02_DECLARATION_RESULT")
        source_module = name.rsplit(".", 1)[0]
        source_key = source_module.rsplit(".", 1)[-1]
        source_artifact = selection["source_library"]["artifacts"][source_key]
        source_path = Path(source_artifact["path"])
        require(root in source_path.parents and digest(source_path) == source_artifact["sha256"],
                "ORIGINAL_ARTIFACT")
        target_relative = target.rsplit(".", 1)[0].replace(".", "/") + ".vo"
        require(generated[target_relative] == digest(generation / target_relative),
                "TARGET_ARTIFACT")
        direct = sorted({ref.canonical for term in (actual.public_type, actual.body)
                         for ref in term.references})
        nodes = [{"logical": logical, "kind": graph["nodes"][logical]}
                 for logical in sorted(graph["nodes"])]
        edges = [list(edge) for edge in sorted(graph["edges"])]
        declarations.append({
            "original": name, "generated": target,
            "original_artifact": {"root": "toolchain",
                                  "relative_path": str(source_path.relative_to(root)),
                                  "sha256": source_artifact["sha256"]},
            "generated_artifact": {"root": "generation", "relative_path": target_relative,
                                   "sha256": generated[target_relative]},
            "public_type": {"original_tree": original.public_type.tree,
                            "generated_tree": actual.public_type.tree,
                            "original_sha256": original.public_type.sha256,
                            "generated_sha256": actual.public_type.sha256,
                            "mapping_exact": True},
            "universe": {"original_instances": universe_view(original.public_type.tree),
                         "generated_instances": universe_view(actual.public_type.tree),
                         "original_constraints": original.constraints,
                         "generated_constraints": actual.constraints,
                         "constraints_exact": True},
            "opaque_body": {"candidate_tree": expected.body.tree,
                            "actual_tree": actual.body.tree,
                            "candidate_sha256": expected.body.sha256,
                            "actual_sha256": actual.body.sha256,
                            "exact": True, "candidate_stage_sha256": stage_ref["sha256"]},
            "direct_dependencies": direct,
            "closure": {"root": target, "complete": True,
                        "nodes": nodes, "edges": edges},
            "axioms": [],
        })
    declarations.sort(key=lambda item: item["original"])
    require(manifest["dependency_references"] == sorted(observed_references),
            "DEPENDENCY_REFERENCE_DRIFT")
    foundation = []
    for logical in sorted(MODULES):
        rel = logical.replace(".", "/")
        pin = profile["modules"][logical]
        require(digest(generation / (rel + ".v")) == pin["source_sha256"]
                and digest(generation / (rel + ".vo")) == pin["vo_sha256"],
                "FOUNDATION_ARTIFACT_DRIFT")
        foundation.append({"logical": logical, "source_relative_path": rel + ".v",
                           "source_sha256": pin["source_sha256"],
                           "vo_relative_path": rel + ".vo",
                           "vo_sha256": pin["vo_sha256"]})
    clients = []
    observed_bindings = result["independent"].get("client_bindings")
    require(type(observed_bindings) is list and len(observed_bindings) == 3,
            "P02_CLIENT_BINDINGS_INCOMPLETE")
    binding_by_client = {row["logical"]: row for row in observed_bindings}
    expected_bindings = {row["logical"]: row for row in binding_spec["clients"]}
    require(set(binding_by_client) == set(CLIENTS)
            and set(expected_bindings) == set(CLIENTS),
            "P02_CLIENT_BINDINGS_INCOMPLETE")
    client_logs = {row["logical"]: row for row in anchor["client_readback_logs"]}
    for logical in sorted(CLIENTS):
        relative = logical.replace(".", "/") + ".vo"
        require(generated[relative] == digest(generation / relative)
                and logical in loaded, "CLIENT_ARTIFACT")
        binding = binding_by_client[logical]
        require(binding["artifact_sha256"] == generated[relative]
                and binding["generation"] == str(generation)
                and binding["source_sha256"] == frozen["source_hashes"][logical.replace(".", "/") + ".v"]
                and binding["source_sha256"] == expected_bindings[logical]["source_sha256"]
                and len(binding["declarations"]) == len(expected_bindings[logical]["declarations"]),
                "CLIENT_BINDING_RESULT")
        for declaration, expected in zip(binding["declarations"],
                                         expected_bindings[logical]["declarations"]):
            require(declaration["logical"] == expected["logical"]
                    and declaration["target"] == expected["target"]
                    and declaration["public_type_sha256"] == expected["public_type_sha256"]
                    and declaration["body_sha256"] == expected["body_sha256"]
                    and declaration["constraints"] == expected["constraints"],
                    "CLIENT_BINDING_RESULT")
            log_row = client_logs[declaration["logical"]]
            log_path = reference({"path": log_row["path"], "sha256": log_row["sha256"]},
                                 "CLIENT_READBACK_LOG")
            log_raw = gzip.decompress(log_path.read_bytes()) if log_path.suffix == ".gz" else log_path.read_bytes()
            require(sha_bytes(log_raw) == declaration["readback_log_sha256"],
                    "CLIENT_READBACK_DRIFT")
            actual = read_declaration(log_raw.decode(), "readback")
            graph = read_dependency_graph(log_raw.decode())
            require(actual.canonical == declaration["logical"]
                    and actual.public_type.sha256 == declaration["public_type_sha256"]
                    and actual.body.sha256 == declaration["body_sha256"]
                    and json.loads(json.dumps(actual.constraints)) == declaration["constraints"]
                    and [ref.canonical for ref in actual.body.references
                         if ref.canonical.startswith("B65.")] == [declaration["target"]]
                    and sorted(graph["nodes"]) == declaration["closure_nodes"]
                    and sorted([list(edge) for edge in graph["edges"]]) == declaration["closure_edges"],
                    "CLIENT_READBACK_DRIFT")
        clients.append({"logical": logical, "relative_path": relative,
                        "sha256": generated[relative], "kernel_checked": True,
                        "source_sha256": binding["source_sha256"],
                        "generation": binding["generation"],
                        "bindings": binding["declarations"]})
    source_artifacts = []
    for key, item in selection["source_library"]["artifacts"].items():
        path = Path(item["path"])
        require(root in path.parents and path.is_file() and digest(path) == item["sha256"],
                "SOURCE_ARTIFACT_DRIFT")
        relative = str(path.relative_to(root))
        safe_relative(relative)
        source_artifacts.append({"logical": "Stdlib.Sets." + key,
                                 "relative_path": relative, "sha256": item["sha256"]})
    source_artifacts.sort(key=lambda row: row["logical"])
    return {
        "schema": SCHEMA,
        "method": "P02_INDEPENDENT_KERNEL_READBACK_LOCAL",
        "scope": {"profile": "NATIVE_CIC_STRICT", "foundation": "KNOWN_SETS_ONLY",
                  "selected": sorted(SELECTED), "excluded_public": "not_enumerated",
                  "whole_library_preserved": False,
                  "acceptance_contract": "NOT_ACTIVATED"},
        "implementation": {"checker": "declassica.selective_product_checker",
                           "commit": anchor["p02_implementation_commit"],
                           "source_sha256": dict(sorted(anchor["checker_sources"].items())),
                           "receipt_code_sha256": anchor["receipt_source"]["sha256"],
                           "schema_sha256": anchor["receipt_schema"]["sha256"]},
        "pre_generation": {"environment_id": anchor["environment_id"],
                           "selection": anchor["selection"],
                           "toolchain_lock": anchor["toolchain_lock"],
                           "kernel_flags": ["-boot"],
                           "source_revision": selection["source_library"]["revision"],
                           "source_artifacts": source_artifacts,
                           "selected": sorted(SELECTED),
                           "fixed_clients": sorted(CLIENTS),
                           "client_binding_spec": anchor["client_binding_spec"],
                           "output_namespace": selection["destination_namespace"]},
        "post_generation": {
            "generation_id": anchor["manifest_sha256"],
            "manifest_sha256": anchor["manifest_sha256"],
            "manifest_canonical_sha256": sha_bytes(canonical(manifest)),
            "foundation_profile": anchor["foundation_profile"],
            "foundation_artifacts": foundation,
            "generated_artifacts": generated_rows,
            "loaded_artifacts": loaded_rows,
            "declarations": declarations,
            "clients": clients,
            "kernel": {"flags": ["-boot"], "clients": sorted(CLIENTS),
                       "log_sha256": kernel_raw_sha256, "axioms": [], "success": True},
            "p02_result_sha256": anchor["p02_result"]["sha256"],
            "readback_log_sha256": {row["original"]: row["sha256"]
                                    for row in anchor["readback_logs"]},
            "candidate_stage_timing": "within_generation_before_final_vo",
        },
        "decision": {"status": "SELECTIVE_LOCAL_RECEIPT", "formal_verified": False,
                     "unverified": UNVERIFIED},
    }


def receipt_bytes(payload: dict) -> bytes:
    return canonical({"payload": payload, "receipt_sha256": sha_bytes(canonical(payload))}) + b"\n"


def format_check(raw: bytes) -> dict:
    value = strict_json(raw)
    fields(value, {"payload", "receipt_sha256"}, "RECEIPT_FIELDS")
    require(raw == canonical(value) + b"\n", "NONCANONICAL_RECEIPT")
    payload = fields(value["payload"], {"schema", "method", "scope", "implementation",
                                         "pre_generation", "post_generation", "decision"},
                     "RECEIPT_PAYLOAD_FIELDS")
    require(payload["schema"] == SCHEMA
            and payload["method"] == "P02_INDEPENDENT_KERNEL_READBACK_LOCAL"
            and type(value["receipt_sha256"]) is str
            and value["receipt_sha256"] == sha_bytes(canonical(payload)),
            "RECEIPT_SCHEMA_OR_DIGEST")
    implementation = fields(payload["implementation"],
                            {"checker", "commit", "source_sha256", "receipt_code_sha256",
                             "schema_sha256"},
                            "RECEIPT_IMPLEMENTATION")
    require(implementation["checker"] == "declassica.selective_product_checker"
            and type(implementation["commit"]) is str
            and re.fullmatch(r"[0-9a-f]{40}", implementation["commit"])
            and type(implementation["receipt_code_sha256"]) is str
            and HASH.fullmatch(implementation["receipt_code_sha256"])
            and type(implementation["schema_sha256"]) is str
            and HASH.fullmatch(implementation["schema_sha256"])
            and type(implementation["source_sha256"]) is dict
            and len(implementation["source_sha256"]) == 3
            and all(type(sha) is str and HASH.fullmatch(sha)
                    for sha in implementation["source_sha256"].values()),
            "RECEIPT_IMPLEMENTATION")
    scope = fields(payload["scope"], {"profile", "foundation", "selected",
                                     "excluded_public", "whole_library_preserved",
                                     "acceptance_contract"}, "RECEIPT_SCOPE")
    require(scope["profile"] == "NATIVE_CIC_STRICT"
            and scope["foundation"] == "KNOWN_SETS_ONLY"
            and scope["excluded_public"] == "not_enumerated"
            and scope["whole_library_preserved"] is False
            and scope["acceptance_contract"] == "NOT_ACTIVATED", "RECEIPT_SCOPE")
    sorted_unique(scope["selected"], "RECEIPT_SELECTED_DUPLICATE_OR_ORDER")
    pre = fields(payload["pre_generation"], {"environment_id", "selection",
              "toolchain_lock", "kernel_flags", "source_revision", "source_artifacts",
              "selected", "fixed_clients", "output_namespace", "client_binding_spec"},
                 "RECEIPT_PRE_FIELDS")
    fields(pre["client_binding_spec"], {"path", "sha256"},
           "RECEIPT_CLIENT_BINDING_SPEC")
    safe_relative(pre["client_binding_spec"]["path"])
    require(HASH.fullmatch(pre["client_binding_spec"]["sha256"]) is not None,
            "RECEIPT_CLIENT_BINDING_SPEC")
    require(pre["selected"] == scope["selected"] and pre["kernel_flags"] == ["-boot"],
            "RECEIPT_PRE_SCOPE")
    for key in ("selection", "toolchain_lock"):
        fields(pre[key], {"path", "sha256"}, "RECEIPT_PRE_REFERENCE")
        safe_relative(pre[key]["path"])
        require(type(pre[key]["sha256"]) is str and HASH.fullmatch(pre[key]["sha256"]),
                "RECEIPT_PRE_REFERENCE")
    sorted_unique(pre["fixed_clients"], "RECEIPT_CLIENT_ORDER")
    require(type(pre["source_artifacts"]) is list and pre["source_artifacts"]
            and [row["logical"] for row in pre["source_artifacts"]]
            == sorted({row["logical"] for row in pre["source_artifacts"]}),
            "RECEIPT_SOURCE_INVENTORY")
    for row in pre["source_artifacts"]:
        safe_relative(row["relative_path"])
        require(type(row.get("sha256")) is str and HASH.fullmatch(row["sha256"]),
                "RECEIPT_SOURCE_HASH")
    decision = fields(payload["decision"], {"status", "formal_verified", "unverified"},
                      "RECEIPT_DECISION")
    require(decision["status"] == "SELECTIVE_LOCAL_RECEIPT"
            and decision["formal_verified"] is False,
            "RECEIPT_STATUS")
    sorted_unique(decision["unverified"], "RECEIPT_UNVERIFIED_ORDER")
    post = fields(payload["post_generation"], {"generation_id", "manifest_sha256",
                     "manifest_canonical_sha256",
                     "foundation_profile", "foundation_artifacts", "generated_artifacts",
                     "loaded_artifacts", "declarations", "clients", "kernel",
                     "p02_result_sha256", "readback_log_sha256", "candidate_stage_timing"},
                  "RECEIPT_POST_FIELDS")
    require(type(post["generation_id"]) is str and HASH.fullmatch(post["generation_id"])
            and post["generation_id"] == post["manifest_sha256"]
            and type(post["manifest_canonical_sha256"]) is str
            and HASH.fullmatch(post["manifest_canonical_sha256"]),
            "RECEIPT_GENERATION")
    fields(post["foundation_profile"], {"path", "sha256"}, "RECEIPT_FOUNDATION_REF")
    safe_relative(post["foundation_profile"]["path"])
    for key, field in (("foundation_artifacts", "logical"),
                       ("generated_artifacts", "relative_path"),
                       ("loaded_artifacts", "logical"),
                       ("declarations", "original"), ("clients", "logical")):
        rows = post[key]
        require(type(rows) is list and rows
                and all(type(row) is dict and field in row for row in rows)
                and [row[field] for row in rows] == sorted({row[field] for row in rows}),
                f"RECEIPT_{key.upper()}_ORDER")
    for row in post["generated_artifacts"]:
        safe_relative(row["relative_path"])
        require(type(row.get("sha256")) is str and HASH.fullmatch(row["sha256"]),
                "RECEIPT_GENERATED_HASH")
    for row in post["foundation_artifacts"]:
        fields(row, {"logical", "source_relative_path", "source_sha256",
                     "vo_relative_path", "vo_sha256"}, "RECEIPT_FOUNDATION")
        safe_relative(row["source_relative_path"])
        safe_relative(row["vo_relative_path"])
        require(all(type(row[key]) is str and HASH.fullmatch(row[key])
                    for key in ("source_sha256", "vo_sha256")),
                "RECEIPT_FOUNDATION")
    for row in post["loaded_artifacts"]:
        safe_relative(row["relative_path"])
        require(row.get("root") in {"generation", "toolchain"}
                and type(row.get("sha256")) is str and HASH.fullmatch(row["sha256"]),
                "RECEIPT_LOADED_ROOT")
    for row in post["clients"]:
        fields(row, {"logical", "relative_path", "sha256", "kernel_checked",
                     "source_sha256", "generation", "bindings"}, "RECEIPT_CLIENT_FIELDS")
        require(row["kernel_checked"] is True and type(row["bindings"]) is list
                and row["bindings"] and row["generation"]
                and all(HASH.fullmatch(row[key]) is not None
                        for key in ("sha256", "source_sha256")),
                "RECEIPT_CLIENT_BINDINGS")
        for binding in row["bindings"]:
            fields(binding, {"logical", "target", "public_type_sha256", "body_sha256",
                             "constraints", "direct_dependencies", "closure_nodes",
                             "closure_edges", "target_artifact_sha256",
                             "readback_log_sha256"}, "RECEIPT_CLIENT_BINDING_FIELDS")
            require(binding["logical"].startswith(row["logical"] + ".")
                    and binding["target"].startswith(pre["output_namespace"] + ".")
                    and binding["target"] in {item["generated"] for item in post["declarations"]}
                    and binding["target"] in binding["direct_dependencies"]
                    and binding["target"] in binding["closure_nodes"]
                    and binding["logical"] in binding["closure_nodes"]
                    and binding["direct_dependencies"] == sorted(set(binding["direct_dependencies"]))
                    and binding["closure_nodes"] == sorted(set(binding["closure_nodes"]))
                    and binding["closure_edges"] == sorted(binding["closure_edges"])
                    and all(HASH.fullmatch(binding[key]) is not None for key in
                            ("public_type_sha256", "body_sha256",
                             "target_artifact_sha256", "readback_log_sha256")),
                    "RECEIPT_CLIENT_BINDING")
    for row in post["declarations"]:
        require(row.get("axioms") == [] and row.get("generated")
                and row.get("opaque_body", {}).get("exact") is True,
                "RECEIPT_DECLARATION")
        closure = row.get("closure", {})
        require(closure.get("complete") is True and closure.get("root") == row["generated"],
                "RECEIPT_CLOSURE")
        for key in ("original_artifact", "generated_artifact"):
            artifact = fields(row[key], {"root", "relative_path", "sha256"},
                              "RECEIPT_DECLARATION_ARTIFACT")
            safe_relative(artifact["relative_path"])
            require(artifact["root"] in {"toolchain", "generation"}
                    and type(artifact["sha256"]) is str and HASH.fullmatch(artifact["sha256"]),
                    "RECEIPT_DECLARATION_ARTIFACT")
        public = fields(row["public_type"], {"original_tree", "generated_tree",
                                            "original_sha256", "generated_sha256",
                                            "mapping_exact"}, "RECEIPT_PUBLIC_TYPE")
        body = fields(row["opaque_body"], {"candidate_tree", "actual_tree",
                                           "candidate_sha256", "actual_sha256", "exact",
                                           "candidate_stage_sha256"}, "RECEIPT_OPAQUE_BODY")
        require(public["mapping_exact"] is True
                and all(sha_bytes(canonical([NATIVE_CODEC, public[tree]])) == public[sha]
                        for tree, sha in (("original_tree", "original_sha256"),
                                          ("generated_tree", "generated_sha256")))
                and all(sha_bytes(canonical([NATIVE_CODEC, body[tree]])) == body[sha]
                        for tree, sha in (("candidate_tree", "candidate_sha256"),
                                          ("actual_tree", "actual_sha256")))
                and body["candidate_sha256"] == body["actual_sha256"]
                and type(body["candidate_stage_sha256"]) is str
                and HASH.fullmatch(body["candidate_stage_sha256"]),
                "RECEIPT_TYPE_OR_BODY_HASH")
        universe = fields(row["universe"], {"original_instances", "generated_instances",
                                           "original_constraints", "generated_constraints",
                                           "constraints_exact"}, "RECEIPT_UNIVERSE")
        require(universe["constraints_exact"] is True
                and universe["original_constraints"] == universe["generated_constraints"]
                and universe["original_instances"] == universe_view(public["original_tree"])
                and universe["generated_instances"] == universe_view(public["generated_tree"]),
                "RECEIPT_UNIVERSE")
        sorted_unique(row["direct_dependencies"], "RECEIPT_DIRECT_DEPENDENCIES")
        nodes = closure.get("nodes", [])
        edges = closure.get("edges", [])
        require(type(nodes) is list and type(edges) is list
                and [n["logical"] for n in nodes] == sorted({n["logical"] for n in nodes})
                and edges == sorted(edges)
                and len(edges) == len({canonical(edge) for edge in edges}),
                "RECEIPT_GRAPH_ORDER")
        node_names = {node["logical"] for node in nodes}
        require(all(type(dep) is str and dep and "." in dep
                    for dep in row["direct_dependencies"])
                and all(type(edge) is list and len(edge) == 3
                        and edge[1] in node_names and edge[2] in node_names
                        for edge in edges), "RECEIPT_GRAPH_REFERENCE")
        graph = {"root": closure["root"], "budget_complete": True,
                 "nodes": {node["logical"]: node["kind"] for node in nodes},
                 "edges": edges, "classical_paths": [], "other_assumption_paths": []}
        check_actual_graph(graph, row["generated"],
                           [item["logical"] for item in post["foundation_artifacts"]])
    require(post["kernel"].get("success") is True and post["kernel"].get("axioms") == []
            and post["kernel"].get("flags") == ["-boot"]
            and post["kernel"].get("clients") == [row["logical"] for row in post["clients"]]
            and all(row.get("kernel_checked") is True for row in post["clients"]),
            "RECEIPT_KERNEL_OR_CLIENT")
    return payload


def issue(anchor: dict, destination: Path) -> str:
    require(not destination.exists(), "IMMUTABLE_RECEIPT_EXISTS")
    payload = observed_payload(anchor)
    raw = receipt_bytes(payload)
    format_check(raw)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=destination.parent, prefix=".p03-", delete=False) as tmp:
        temporary = Path(tmp.name)
        tmp.write(raw)
        tmp.flush()
        os.fsync(tmp.fileno())
    try:
        os.link(temporary, destination)
    finally:
        temporary.unlink(missing_ok=True)
    return digest(destination)


def verify_receipt(raw: bytes, anchor: dict, level: str, output: Path,
                   progress=None) -> dict:
    require(level in {"format", "artifact", "independent"}, "VERIFY_LEVEL")
    if progress:
        progress("format")
    payload = format_check(raw)
    stages = ["FORMAT_CHECKED"]
    if level in {"artifact", "independent"}:
        if progress:
            progress("artifact")
        expected = observed_payload(anchor)
        require(canonical(payload) == canonical(expected), "EXTERNAL_ARTIFACT_OR_EVIDENCE_MISMATCH")
        stages.append("ARTIFACT_CHECKED")
    if level == "independent":
        if progress:
            progress("independent")
        from .selective_product_checker import check
        input_spec = strict_file(reference(anchor["p02_input"], "P02_INPUT"))
        rerun = output / "p02-rerun"
        rerun.mkdir()
        result = check(input_spec, rerun)
        require(result.get("status") == "P02_LOCAL_CHECKED"
                and result.get("independent", {}).get("status") == "RESEARCH_CHECKED",
                "P02_RECHECK_FAILED")
        saved = strict_file(reference(anchor["p02_result"], "P02_RESULT"))
        for key in ("manifest_sha256", "environment_id", "selection_sha256",
                    "foundation_profile_sha256", "independent"):
            require(result[key] == saved[key], "P02_RECHECK_DRIFT")
        require(result["generated_file_count"] == saved["generated_file_count"]
                and result["checked_files"] == saved["checked_files"],
                "P02_RECHECK_DRIFT")
        # The new kernel logs are independently emitted from the actual .vo files.
        require(digest(rerun / "kernel.log") == payload["post_generation"]["kernel"]["log_sha256"],
                "P02_KERNEL_RECHECK_DRIFT")
        for index, name in enumerate(strict_file(reference(anchor["selection"], "SELECTION"))["selected"]):
            log = (rerun / f"readback-{index}.log").read_text()
            declaration = read_declaration(log, "readback")
            graph = read_dependency_graph(log)
            recorded = next(row for row in payload["post_generation"]["declarations"]
                            if row["original"] == name)
            require(canonical(declaration.public_type.tree)
                    == canonical(recorded["public_type"]["generated_tree"])
                    and canonical(declaration.body.tree)
                    == canonical(recorded["opaque_body"]["actual_tree"])
                    and [[n, graph["nodes"][n]] for n in sorted(graph["nodes"])]
                    == [[n["logical"], n["kind"]] for n in recorded["closure"]["nodes"]]
                    and [list(edge) for edge in graph["edges"]] == recorded["closure"]["edges"],
                    "P02_OBJECT_RECHECK_DRIFT")
        (rerun / "p02-result.json").write_bytes(canonical(result) + b"\n")
        stages.append("INDEPENDENT_RECHECKED")
    return {"schema": VERIFY_SCHEMA, "status": stages[-1], "stages": stages,
            "acceptance_contract": "NOT_ACTIVATED", "formal_verified": False,
            "receipt_sha256": sha_bytes(raw), "external_anchor_sha256": None}


def main() -> None:
    parser = argparse.ArgumentParser(description="Unsigned local selective receipt")
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("issue", "verify"):
        command = commands.add_parser(name)
        command.add_argument("--trust", type=Path, required=True)
        command.add_argument("--trust-sha256", required=True)
        command.add_argument("--output", type=Path, required=True)
        if name == "verify":
            command.add_argument("--receipt", type=Path, required=True)
            command.add_argument("--level", choices=("format", "artifact", "independent"),
                                 default="independent")
    args = parser.parse_args()
    trust_path = args.trust if args.trust.is_absolute() else Path.cwd() / args.trust
    require(trust_path.resolve() == trust_path and REPO / "reports/p03" in trust_path.parents,
            "EXTERNAL_TRUST_PATH")
    if args.command == "issue":
        require(args.output.parent in {Path("/private/tmp"), REPO / "reports/p03"}
                and args.output.resolve() == args.output
                and args.output.name.endswith(".json"), "UNSAFE_RECEIPT_OUTPUT")
        anchor = trust_anchor(trust_path, args.trust_sha256)
        result_sha256 = issue(anchor, args.output)
        print(json.dumps({"status": "SELECTIVE_LOCAL_RECEIPT", "sha256": result_sha256,
                          "path": str(args.output)}))
        return
    require(args.output.parent == Path("/private/tmp")
            and args.output.name.startswith("declassica-p03-")
            and args.output.resolve() == args.output, "UNSAFE_VERIFY_OUTPUT")
    require(not args.output.exists(), "IMMUTABLE_OUTPUT_EXISTS")
    args.output.mkdir(parents=True)
    stage = ["trust"]
    try:
        anchor = trust_anchor(trust_path, args.trust_sha256,
                              inspect_artifacts=args.level != "format")
        raw = args.receipt.read_bytes()
        result = verify_receipt(raw, anchor, args.level, args.output,
                                progress=lambda value: stage.__setitem__(0, value))
        result["external_anchor_sha256"] = args.trust_sha256
    except Exception as error:
        result = {"schema": VERIFY_SCHEMA, "status": "REJECTED", "stage": stage[0],
                  "reason": f"{type(error).__name__}:{error}",
                  "acceptance_contract": "NOT_ACTIVATED", "formal_verified": False}
    (args.output / "result.json").write_bytes(canonical(result) + b"\n")
    print(json.dumps({"status": result["status"], "reason": result.get("reason"),
                      "output": str(args.output)}))
    if result["status"] == "REJECTED":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
