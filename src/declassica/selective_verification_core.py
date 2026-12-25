"""Research-only, independent readback of a selective generation.

This does not import the B63/B65 generator and never issues VERIFIED.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "src"))
from declassica.native_dependencies import read_dependency_graph  # noqa: E402
from declassica.native_materialize import read_declaration  # noqa: E402


class Rejected(Exception):
    pass


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked(path: Path, expected: str) -> Path:
    if not path.is_file() or path.is_symlink() or digest(path) != expected:
        raise Rejected(f"PIN_MISMATCH:{path}")
    return path


def source_text(path: Path) -> str:
    if path.suffix == ".gz":
        with gzip.open(path, "rt") as stream:
            return stream.read()
    return path.read_text()


def relocate(tree, previous: str, current: str, display_before="", display_after=""):
    if isinstance(tree, (list, tuple)):
        if len(tree) == 4 and tree[0] == "global" and tree[1] == previous:
            return ("global", current, tree[2], tree[3])
        return tuple(relocate(x, previous, current, display_before, display_after) for x in tree)
    if isinstance(tree, str):
        if display_before and tree == display_before:
            return display_after
        prefix = "Type@{" + previous.rsplit(".", 1)[-1] + "."
        if tree.startswith(prefix):
            return "Type@{" + current.rsplit(".", 1)[-1] + "." + tree[len(prefix):]
    return tree


def mapping(opam: Path, generation: Path, namespace: str) -> list[str]:
    stdlib = opam / "lib/coq/user-contrib/Stdlib"
    flags = ["-boot", "-Q", str(opam / "lib/coq/theories"), "Corelib"]
    for directory in sorted(stdlib.iterdir()):
        if directory.is_dir() and directory.name != "Sets":
            flags += ["-Q", str(directory), f"Stdlib.{directory.name}"]
    return flags + ["-Q", str(generation / "Stdlib/Sets"), "Stdlib.Sets",
                    "-Q", str(generation / namespace), namespace]


def run_command(argv: list[str], output: Path, label: str, env=None) -> str:
    path = output / (label + ".log")
    try:
        result = subprocess.run(argv, cwd=REPO, env=env, capture_output=True,
                                text=True, timeout=240, check=False)
        path.write_text(result.stdout + result.stderr)
        if result.returncode:
            raise Rejected(f"COMMAND_FAILED:{label}:{result.returncode}")
    except subprocess.TimeoutExpired as error:
        path.write_text((error.stdout or b"").decode(errors="replace") + "\nTIMEOUT\n")
        raise Rejected(f"COMMAND_TIMEOUT:{label}") from error
    return path.read_text()


def artifact_path(logical: str, opam: Path, generation: Path) -> Path:
    parts = logical.split(".")
    if parts[0] == "Corelib":
        return (opam / "lib/coq/theories").joinpath(*parts[1:]).with_suffix(".vo")
    if parts[0] == "Stdlib" and parts[1] != "Sets":
        return (opam / "lib/coq/user-contrib/Stdlib").joinpath(*parts[1:]).with_suffix(".vo")
    return generation.joinpath(*parts).with_suffix(".vo")


def check_claims(manifest: dict, frozen: dict) -> None:
    if (manifest.get("schema") != "declassica.b63-selective-manifest.v1"
            or manifest.get("status") != "RESEARCH_LOCAL"
            or manifest.get("acceptance_contract") != "NOT_ACTIVATED"
            or manifest.get("mode") != "fresh_synthesis"
            or manifest.get("full_public_interface_preserved") is not False
            or manifest.get("selected") != frozen["selected"]
            or manifest.get("mapping") != frozen["mapping"]
            or manifest.get("modules") != frozen["modules"]
            or manifest.get("fixed_clients") != frozen["clients"]
            or manifest.get("omitted_declarations") != "not_enumerated"
            or manifest.get("excluded") != []
            or manifest.get("kernel_context_axioms") != []):
        raise Rejected("SCOPE_OR_MANIFEST_CLAIM")
    if set(manifest["candidate_records"]) != set(frozen["selected"]):
        raise Rejected("CANDIDATE_SCOPE")
    disposition = manifest.get("declaration_disposition")
    if (not isinstance(disposition, dict)
            or set(disposition) != set(frozen["selected"]) | set(frozen["modules"])
            or any(disposition[name] != "constructive_candidate" for name in frozen["selected"])
            or any(disposition[name] not in ("axiom_removed_slice", "retained_prefix",
                                                 "constructive_provider") for name in frozen["modules"])):
        raise Rejected("DECLARATION_SCOPE_CLAIM")


def check_actual_graph(graph: dict, target: str, modules: list[str]) -> None:
    """Reject incomplete or assumption-bearing actual kernel dependency graphs."""
    nodes = graph.get("nodes")
    edges = graph.get("edges")
    if (graph.get("root") != target or graph.get("budget_complete") is not True
            or not isinstance(nodes, dict) or nodes.get(target) != "opaque"
            or not isinstance(edges, list)):
        raise Rejected(f"ACTUAL_TERM_OR_DEPENDENCY:{target}")
    if (graph.get("classical_paths") != [] or graph.get("other_assumption_paths") != []
            or any(kind == "assumption" for kind in nodes.values())):
        raise Rejected(f"FORBIDDEN_TRANSITIVE_DEPENDENCY:{target}")
    adjacency: dict[str, set[str]] = {name: set() for name in nodes}
    for edge in edges:
        if (not isinstance(edge, (list, tuple)) or len(edge) != 3
                or edge[0] not in ("public_type", "body_term")
                or edge[1] not in nodes or edge[2] not in nodes):
            raise Rejected(f"INCOMPLETE_DEPENDENCY_GRAPH:{target}")
        adjacency[edge[1]].add(edge[2])
    reached = {target}
    queue = [target]
    while queue:
        for successor in adjacency[queue.pop()]:
            if successor not in reached:
                reached.add(successor)
                queue.append(successor)
    if reached != set(nodes):
        raise Rejected(f"INCOMPLETE_DEPENDENCY_GRAPH:{target}")
    for reference in nodes:
        if reference.startswith("Stdlib.Sets."):
            module = reference.split("#", 1)[0].rsplit(".", 1)[0]
            if module not in modules:
                raise Rejected(f"DEPENDENCY_CLOSURE_MISSING:{reference}")


def check_expected_candidate(actual, expected, target: str, name: str) -> None:
    """Require the actual opaque object, not just its type, to match the candidate."""
    expected_module = expected.canonical.rsplit(".", 1)[0]
    actual_module = target.rsplit(".", 1)[0]
    if (actual.public_type.tree != relocate(expected.public_type.tree, expected_module, actual_module)
            or actual.body.tree != relocate(expected.body.tree, expected_module, actual_module)
            or actual.constraints != expected.constraints):
        raise Rejected(f"EXPECTED_BODY_OR_UNIVERSE:{name}")


def verify(frozen: dict, generation: Path, output: Path, manifest_file: Path,
           client_bindings: dict | None = None) -> dict:
    manifest = json.loads(manifest_file.read_text())
    check_claims(manifest, frozen)
    spec = json.loads(checked(REPO / frozen["input_spec"], frozen["input_sha256"]).read_text())
    if (manifest.get("source_library") != spec["source_library"]
            or manifest.get("toolchain_lock") != spec["toolchain_lock"]):
        raise Rejected("SOURCE_OR_TOOLCHAIN_CLAIM")
    opam = Path(spec["toolchain_root"])
    checked(REPO / spec["toolchain_lock"]["path"], spec["toolchain_lock"]["sha256"])
    for item in spec["source_library"]["artifacts"].values():
        checked(Path(item["path"]), item["sha256"])
    for item in spec["audit_bridge_artifacts"]:
        checked(Path(item["path"]), item["sha256"])
    if "The Rocq Prover, version 9.2" not in subprocess.check_output(
            [str(opam / "bin/rocq"), "--version"], text=True, timeout=10):
        raise Rejected("TOOLCHAIN_VERSION")
    for relative, expected in frozen["source_hashes"].items():
        checked(generation / relative, expected)
    actual_generated = {str(path.relative_to(generation)): digest(path)
                        for path in generation.rglob("*.vo")}
    if actual_generated != manifest.get("generated"):
        raise Rejected("GENERATED_ARTIFACT_MANIFEST_DRIFT")
    flags = mapping(opam, generation, spec["destination_namespace"])
    kernel = run_command([str(opam / "bin/rocqchk"), "-o", *flags, *frozen["clients"]],
                         output, "kernel")
    if "Modules were successfully checked" not in kernel or "Axioms: <none>" not in kernel:
        raise Rejected("KERNEL_OR_LOADED_AXIOMS")
    loaded = sorted(set(re.findall(r"^Checking library: (\S+)$", kernel, re.M)))
    inventory = {}
    for logical in loaded:
        if logical.startswith("Stdlib.Sets.") and logical not in frozen["modules"]:
            raise Rejected(f"UNEXPECTED_SETS_ARTIFACT:{logical}")
        path = artifact_path(logical, opam, generation)
        if not path.is_file() or path.is_symlink():
            raise Rejected(f"LOADED_ARTIFACT_MISSING:{logical}")
        inventory[logical] = {"path": str(path.resolve()), "sha256": digest(path)}
    claimed = {row["logical"]: {"path": row["path"], "sha256": row["sha256"]}
               for row in manifest["loaded_artifacts"]}
    if claimed != inventory or len(claimed) != len(manifest["loaded_artifacts"]):
        raise Rejected("LOADED_ARTIFACT_MANIFEST_DRIFT")
    for row in manifest["loaded_artifacts"]:
        expected_generation = (
            "certified-foundation" if manifest.get("foundation_certification") is not None
            and row["logical"] in frozen["modules"] else
            "generated" if row["logical"].startswith(
                ("Stdlib.Sets.", spec["destination_namespace"] + ".")) else "pinned-toolchain")
        if row.get("generation") != expected_generation:
            raise Rejected(f"LOADED_ARTIFACT_GENERATION_DRIFT:{row['logical']}")
    for relative, claimed_hash in manifest.get("generated", {}).items():
        if relative.startswith(("B65/", "Stdlib/Sets/")):
            path = generation / relative
            if not path.is_file() or digest(path) != claimed_hash:
                raise Rejected(f"GENERATED_ARTIFACT_MANIFEST_DRIFT:{relative}")
    bridge = Path(spec["audit_bridge_root"])
    audit_flags = [*flags, "-Q", str(opam / "lib/coq/user-contrib/Ltac2"), "Ltac2"]
    for index in range(21, 32):
        audit_flags += ["-Q", str(bridge / "theories" / f"B{index}"), f"B{index}"]
    env = dict(os.environ)
    env["OCAMLPATH"] = str(bridge / "bridge/_build/install/default/lib")
    checked_clients = []
    if client_bindings is not None:
        for client in client_bindings["clients"]:
            module = client["logical"]
            relative = module.replace(".", "/")
            artifact = inventory.get(module)
            if (artifact is None or artifact["path"] != str(generation / (relative + ".vo"))
                    or artifact["sha256"] != digest(generation / (relative + ".vo"))):
                raise Rejected(f"FIXED_CLIENT_ARTIFACT_OR_GENERATION:{module}")
            declarations = []
            for index, expected_client in enumerate(client["declarations"]):
                logical = expected_client["logical"]
                target = expected_client["target"]
                audit = output / f"ClientReadback_{module.rsplit('.', 1)[-1]}_{index}.v"
                audit.write_text(
                    "From Corelib Require Import Init.Prelude.\n"
                    "From Ltac2 Require Import Ltac2 List String.\n"
                    'Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".\n'
                    'Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".\n'
                    'Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".\n'
                    f"Require {module}.\n"
                    f'Goal True. emit "readback" constr:({logical}) constr:({logical}) false; exact I. Qed.\n'
                    f'Goal True. dependency_graph constr:({logical}); exact I. Qed.\n')
                label = f"client-readback-{module.rsplit('.', 1)[-1]}-{index}"
                text = run_command([str(opam / "bin/rocq"), "c", "-q", *audit_flags,
                                    str(audit)], output, label, env)
                actual = read_declaration(text, "readback")
                graph = read_dependency_graph(text)
                check_actual_graph(graph, logical, frozen["modules"])
                direct = sorted({ref.canonical for term in (actual.public_type, actual.body)
                                 for ref in term.references})
                generated_refs = sorted(ref for ref in graph["nodes"] if ref.startswith("B65."))
                target_module = target.rsplit(".", 1)[0]
                target_artifact = inventory.get(target_module)
                if (actual.canonical != logical
                        or actual.public_type.sha256 != expected_client["public_type_sha256"]
                        or actual.body.sha256 != expected_client["body_sha256"]
                        or json.loads(json.dumps(actual.constraints)) != expected_client["constraints"]
                        or [ref.canonical for ref in actual.body.references
                            if ref.canonical.startswith("B65.")] != [target]
                        or generated_refs != sorted([logical, target])
                        or ["body_term", logical, target] not in [list(edge) for edge in graph["edges"]]
                        or target_artifact is None
                        or target_artifact["path"] != str(generation / (target_module.replace(".", "/") + ".vo"))
                        or target_artifact["sha256"] != digest(generation / (target_module.replace(".", "/") + ".vo"))):
                    raise Rejected(f"FIXED_CLIENT_BINDING_MISMATCH:{logical}")
                declarations.append({"logical": logical, "target": target,
                                     "public_type_sha256": actual.public_type.sha256,
                                     "body_sha256": actual.body.sha256,
                                     "constraints": json.loads(json.dumps(actual.constraints)),
                                     "direct_dependencies": direct,
                                     "closure_nodes": sorted(graph["nodes"]),
                                     "closure_edges": sorted([list(edge) for edge in graph["edges"]]),
                                     "target_artifact_sha256": target_artifact["sha256"],
                                     "readback_log_sha256": digest(output / (label + ".log"))})
            checked_clients.append({"logical": module, "source_sha256": client["source_sha256"],
                                    "artifact_sha256": artifact["sha256"],
                                    "generation": str(generation), "declarations": declarations})
    results = {}
    observed_dependencies: set[str] = set()
    for index, name in enumerate(frozen["selected"]):
        target = frozen["mapping"][name]
        module = target.rsplit(".", 1)[0]
        audit = output / f"Readback{index}.v"
        audit.write_text(
            "From Corelib Require Import Init.Prelude.\n"
            "From Ltac2 Require Import Ltac2 List String.\n"
            'Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".\n'
            'Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".\n'
            'Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".\n'
            f"Require {module}.\n"
            f'Goal True. emit "readback" constr:({target}) constr:({target}) false; exact I. Qed.\n'
            f'Goal True. dependency_graph constr:({target}); exact I. Qed.\n')
        text = run_command([str(opam / "bin/rocq"), "c", "-q", *audit_flags, str(audit)],
                           output, f"readback-{index}", env)
        actual = read_declaration(text, "readback")
        graph = read_dependency_graph(text)
        if actual.canonical != target:
            raise Rejected(f"ACTUAL_TERM_OR_DEPENDENCY:{name}")
        check_actual_graph(graph, target, frozen["modules"])
        observed_dependencies.update(graph["nodes"])
        t = spec["targets"][name]
        original_log = checked(REPO / t["original_audit_log"], t["original_audit_sha256"])
        original = read_declaration(source_text(original_log), t["original_audit_label"])
        if original.canonical != name:
            raise Rejected(f"ORIGINAL_ORIGIN:{name}")
        stage_log = checked(REPO / frozen["expected_stage_logs"][name]["path"],
                            frozen["expected_stage_logs"][name]["sha256"])
        expected = read_declaration(source_text(stage_log), "candidate")
        actual_module = target.rsplit(".", 1)[0]
        check_expected_candidate(actual, expected, target, name)
        original_type = relocate(original.public_type.tree, name.rsplit(".", 1)[0],
                                 actual_module, t["original_universe_display"],
                                 t["candidate_universe_display"])
        if actual.public_type.tree != original_type or actual.constraints != original.constraints:
            raise Rejected(f"ORIGINAL_PUBLIC_TYPE:{name}")
        row = manifest["type_body_comparison"].get(name)
        record = manifest["candidate_records"][name]
        origin = manifest.get("candidate_origin", {}).get(name, {})
        source = frozen["source_hashes"].get(
            spec["destination_namespace"] + "/" + target.rsplit(".", 1)[0].rsplit(".", 1)[-1] + ".v")
        if (row is None or row.get("body_sha256") != actual.body.sha256
                or record.get("candidate_body_sha256") != actual.body.sha256
                or record.get("public_type_sha256") != actual.public_type.sha256
                or record.get("original") != name
                or origin.get("original") != name
                or record.get("method") != origin.get("method")
                or record.get("source_sha256") != source
                or origin.get("generated_source_sha256") != source
                or record.get("universe_constraints") != json.loads(json.dumps(actual.constraints))
                or record.get("typed_check") != "passed"
                or record.get("complete_graph_and_axiom_audit") != "passed"):
            raise Rejected(f"MANIFEST_BODY_CLAIM:{name}")
        results[name] = {"generated": target, "public_type_exact": True,
                         "body_exact_against_pre_generation_stage": True,
                         "universe_constraints_exact": True,
                         "complete_graph": True, "assumptions": [],
                         "actual_body_sha256": actual.body.sha256,
                         "graph_nodes": len(graph["nodes"])}
    if manifest.get("dependency_references") != sorted(observed_dependencies):
        raise Rejected("MANIFEST_DEPENDENCY_CLOSURE_DRIFT")
    return {"schema": "declassica.b66-independent-check.v1", "status": "RESEARCH_CHECKED",
            "acceptance_contract": "NOT_ACTIVATED", "toolchain_lock": spec["toolchain_lock"],
            "manifest_sha256": digest(manifest_file), "fixed_clients": frozen["clients"],
            "loaded_artifacts": inventory, "declarations": results,
            "client_bindings": checked_clients,
            "kernel_log_sha256": digest(output / "kernel.log")}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--frozen", type=Path, required=True)
    parser.add_argument("--generation", type=Path, required=True)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise SystemExit("IMMUTABLE_OUTPUT_EXISTS")
    args.output.mkdir(parents=True)
    frozen = json.loads(args.frozen.read_text())
    manifest = args.manifest or args.generation / "manifest.json"
    try:
        result = verify(frozen, args.generation.resolve(), args.output, manifest)
    except Exception as error:
        result = {"schema": "declassica.b66-independent-check.v1", "status": "REJECTED",
                  "reason": f"{type(error).__name__}:{error}", "acceptance_contract": "NOT_ACTIVATED"}
    (args.output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "reason": result.get("reason"),
                      "output": str(args.output)}))
    if result["status"] != "RESEARCH_CHECKED":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
