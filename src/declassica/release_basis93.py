"""Portable recheck of the fixed Rocq 9.3 V4 basis and three probes.

The external release anchor pins this checker and its fixed specification.
Paths are supplied at execution time; no saved research transcript is an input.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from .b38_basis import (_check_basis_graphs, checked_artifacts, parse_basis_graphs,
                        parse_capture, parse_kernel_environment)
from .native_dependencies import read_dependency_graph
from .native_materialize import read_declaration
from .native_protocol import canonical, strict_json
from .toolchain_lock import validate_installation
from .isolation import require_run_destination


DATA = Path(__file__).resolve().parent / "data/release_basis93"
SOURCE = Path(__file__).resolve().parent / "data/pinned_basis93"
STATUS = "PINNED_BASIS_93_VERIFIED"
SCHEMA = "declassica.release-basis93-receipt.v1"
LABELS = (("cardinal_out", "cardinal_source", "cardinal_expected"),
          ("typed", "typed_source", "typed_expected"),
          ("client_out", "client_source", "client_expected"))


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def _file(path: Path, expected: str, reason: str) -> Path:
    require(path.is_file() and not path.is_symlink() and digest(path) == expected,
            reason)
    return path


def _anchor(repository: Path, anchor_path: Path, anchor_sha256: str) -> tuple[dict, dict]:
    anchor = strict_json(_file(anchor_path, anchor_sha256, "EXTERNAL_ANCHOR_DRIFT").read_bytes())
    require(anchor.get("schema") == "declassica.release-basis93-anchor.v1"
            and anchor.get("version") == "0.2.0a4"
            and anchor.get("environment_id") == "B38_RR_FOUNDATION_93_V4"
            and anchor.get("generation_id") == "B38_RR_PROBE_DIAGNOSTIC_V4",
            "ANCHOR_SCOPE")
    _file(Path(__file__), anchor["checker_sha256"], "RUNNING_CHECKER_DRIFT")
    _file(repository / "src/declassica/release_basis93.py", anchor["checker_sha256"],
          "COMPANION_CHECKER_DRIFT")
    _file(repository / "pyproject.toml", anchor["metadata_sha256"], "METADATA_DRIFT")
    for relative, expected in anchor["product_sources"].items():
        _file(Path(__file__).resolve().parent / Path(relative).name, expected,
              "RUNNING_DEPENDENCY_DRIFT:" + relative)
        _file(repository / relative, expected, "COMPANION_DEPENDENCY_DRIFT:" + relative)
    spec_path = _file(DATA / "fixed-spec.json", anchor["spec_sha256"], "FIXED_SPEC_DRIFT")
    _file(repository / "src/declassica/data/release_basis93/fixed-spec.json",
          anchor["spec_sha256"], "COMPANION_SPEC_DRIFT")
    spec = strict_json(spec_path.read_bytes())
    require(spec.get("schema") == "declassica.release-basis93-fixed-v1"
            and spec.get("foundation_environment_id") == anchor["environment_id"]
            and spec.get("generation_id") == anchor["generation_id"]
            and spec.get("profile") == "NATIVE_CIC_PINNED_BASIS_93_V4",
            "FIXED_SPEC_SCOPE")
    _file(repository / spec["source_recipe"]["path"],
          spec["source_recipe"]["sha256"], "SOURCE_RECIPE_DRIFT")
    return anchor, spec


def _run(command: list[str], env: dict[str, str], log: Path, timeout: int) -> str:
    result = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout, check=False)
    log.write_bytes(result.stdout)
    require(result.returncode == 0, "ROCQ_COMMAND_FAILED:" + log.name)
    return result.stdout.decode()


def _maps(prefix: Path, foundation: Path, generation: Path) -> tuple[list[str], dict[str, Path]]:
    roots = {name: foundation / name for name in ("Corelib", "Ltac2", "Stdlib")}
    roots.update({path.name: path for path in (generation / "theories").iterdir()
                  if path.is_dir()})
    args = ["-boot"]
    for name, path in roots.items():
        require(path.is_dir() and not path.is_symlink(), "LOAD_ROOT_MISSING:" + name)
        args.extend(("-Q", str(path), name))
    return args, roots


def _audit(repository: Path, spec: dict, name: str, output: Path,
           rocq: Path, flags: list[str], env: dict[str, str]) -> str:
    source = _file(SOURCE / (name + ".v"), spec["audit_sources"][name + ".v"],
                   "AUDIT_SOURCE_DRIFT:" + name)
    _file(repository / "src/declassica/data/pinned_basis93" / (name + ".v"),
          spec["audit_sources"][name + ".v"], "COMPANION_AUDIT_SOURCE_DRIFT")
    output.mkdir()
    local = output / source.name
    shutil.copyfile(source, local)
    return _run([str(rocq), "c", "-q", *flags, "-Q", str(output), "B38ACT",
                 str(local)], env, output / (name + ".log"), 120)


def check(repository: Path, environment: Path, anchor_path: Path,
          anchor_sha256: str, output: Path) -> dict:
    """Recompute all fixed assertions against live artifacts; emit no receipt."""
    repository = repository.resolve(strict=True)
    anchor, spec = _anchor(repository, anchor_path, anchor_sha256)
    paths = strict_json(environment.read_bytes())
    require(paths.get("schema") == "declassica.release-basis93-environment.v1"
            and set(paths) == {"schema", "toolchain_lock", "foundation_root",
                               "generation_root", "capture_plugin_root"},
            "ENVIRONMENT_SCHEMA")
    lock_path = Path(paths["toolchain_lock"]).resolve(strict=True)
    lock = strict_json(lock_path.read_bytes())
    prefix = Path(lock["prefix"]).resolve(strict=True)
    foundation = Path(paths["foundation_root"]).resolve(strict=True)
    generation = Path(paths["generation_root"]).resolve(strict=True)
    capture_root = Path(paths["capture_plugin_root"]).resolve(strict=True)
    output = require_run_destination(output, (repository, prefix, foundation,
                                               generation, capture_root, lock_path))
    require(not output.exists(), "OUTPUT_EXISTS")
    fixed = spec["toolchain"]
    require(all(lock.get(key) == fixed[key] for key in
                ("rocq", "rocq_stdlib", "ocaml", "dune", "kernel_flags",
                 "installation_sha256", "installed_packages"))
            and lock.get("isolated") is True, "TOOLCHAIN_SCOPE")
    validate_installation(lock)
    rocq = _file(prefix / "bin/rocq", fixed["rocq_executable_sha256"],
                 "ROCQ_EXECUTABLE_DRIFT")
    require("version 9.3" in subprocess.check_output([str(rocq), "--version"],
                                                      text=True, timeout=10), "ROCQ_VERSION")
    _file(repository / "src/declassica/data/release_basis93/CaptureFive.v",
          spec["capture"]["source_sha256"], "COMPANION_CAPTURE_DRIFT")
    capture_source = _file(DATA / "CaptureFive.v", spec["capture"]["source_sha256"],
                           "CAPTURE_SOURCE_DRIFT")
    capture_plugin = _file(capture_root / "plugins/declassica_b38_basis/plugin"
                           / "declassica_b38_basis.cmxs",
                           spec["capture"]["plugin_sha256"], "CAPTURE_PLUGIN_DRIFT")
    bridge_plugin = generation / "bridge/_build/install/default/lib" / (
        "declassica_b22/assumptions/declassica_assumption_bridge.cmxs")
    bridge_origin = bridge_plugin.resolve(strict=True)
    require(bridge_origin.is_relative_to(generation / "bridge/_build")
            and bridge_origin.is_file()
            and digest(bridge_origin) == spec["assumption_bridge_plugin_sha256"],
            "ASSUMPTION_BRIDGE_DRIFT")
    expected: dict[str, str] = {}
    for row in spec["foundation_artifacts"]:
        logical, relative = row["logical"], row["vo"]
        require(relative == logical.replace(".", "/") + ".vo"
                and logical not in expected, "FOUNDATION_MANIFEST_SCOPE")
        _file(prefix / row["origin_under_toolchain"], row["source_sha256"],
              "FOUNDATION_ORIGIN_DRIFT:" + logical)
        _file(foundation / row["source"], row["source_sha256"],
              "FOUNDATION_SOURCE_DRIFT:" + logical)
        _file(foundation / relative, row["vo_sha256"],
              "FOUNDATION_ARTIFACT_DRIFT:" + logical)
        expected[logical] = row["vo_sha256"]
    require(len(expected) == 209, "FOUNDATION_CLOSURE_SIZE")
    for row in spec["generated_artifacts"]:
        logical, relative = row["logical"], row["vo"]
        require(relative == logical.replace(".", "/") + ".vo"
                and logical not in expected, "GENERATION_MANIFEST_SCOPE")
        _file(repository / row["origin_in_companion"], row["source_sha256"],
              "GENERATION_ORIGIN_DRIFT:" + logical)
        _file(generation / "theories" / row["source"], row["source_sha256"],
              "GENERATION_SOURCE_DRIFT:" + logical)
        _file(generation / "theories" / relative, row["vo_sha256"],
              "GENERATION_ARTIFACT_DRIFT:" + logical)
        expected[logical] = row["vo_sha256"]
    require(len(expected) == 261, "GENERATION_CLOSURE_SIZE")
    flags, mapping = _maps(prefix, foundation, generation)
    base_env = dict(os.environ, PATH=f"{prefix}/bin:/usr/bin:/bin",
                    OCAMLPATH=f"{prefix}/lib",
                    CAML_LD_LIBRARY_PATH=f"{prefix}/lib/stublibs:{prefix}/lib/ocaml/stublibs:{prefix}/lib/ocaml")
    output.mkdir(parents=True)
    kernel = _run([str(rocq), "check", "-o", *flags, *spec["kernel_targets"]],
                  base_env, output / "kernel.log", 180)
    loaded = checked_artifacts(kernel, mapping, required=set(spec["kernel_targets"]))
    require(set(loaded) == set(expected)
            and all(loaded[name]["sha256"] == value for name, value in expected.items()),
            "KERNEL_LOADED_CLOSURE_DRIFT")
    environment_report = parse_kernel_environment(kernel)
    require(set(environment_report["index"]) == set(spec["basis_declarations"])
            and environment_report["axioms"] == spec["kernel_closure_axioms"]
            and not environment_report["unsafe"],
            "KERNEL_BASIS_OR_AXIOMS")
    cap_dir = output / "capture"
    cap_dir.mkdir()
    local = cap_dir / "CaptureFive.v"
    shutil.copyfile(capture_source, local)
    cap_env = dict(base_env, OCAMLPATH=f"{capture_plugin.parent.parent.parent}:{prefix}/lib")
    cap_flags = ["-boot"]
    for name in ("Corelib", "Ltac2", "Stdlib"):
        cap_flags.extend(("-Q", str(foundation / name), name))
    cap_flags.extend(("-Q", str(cap_dir), "B38"))
    cap_log = _run([str(rocq), "c", "-q", *cap_flags, str(local)], cap_env,
                   cap_dir / "capture.log", 120)
    records = parse_capture(cap_log, frozenset(spec["basis_declarations"]))
    graphs = parse_basis_graphs(cap_log, frozenset(spec["basis_declarations"]))
    _check_basis_graphs(graphs, frozenset(spec["basis_declarations"]))
    for name, pin in spec["basis_declarations"].items():
        record = records[name]
        for field in ("declaration_sha256", "content_sha256", "universe_sha256",
                      "typing_flags_sha256"):
            require(record[field] == pin[field], "BASIS_DECLARATION_DRIFT:" + name)
        require(canonical(graphs[name]) == canonical(pin["graph"])
                and not graphs[name]["classical_paths"]
                and not graphs[name]["other_assumption_paths"]
                and loaded[name.rsplit(".", 1)[0]]["sha256"] == pin["module_sha256"],
                "BASIS_GRAPH_OR_MODULE_DRIFT:" + name)
    cap_kernel = _run([str(rocq), "check", "-o", *cap_flags, "B38.CaptureFive"],
                      cap_env, cap_dir / "kernel.log", 180)
    cap_loaded = checked_artifacts(cap_kernel, {**{name: foundation / name for name in
                                                   ("Corelib", "Ltac2", "Stdlib")},
                                                "B38": cap_dir},
                                   required={"B38.CaptureFive"})
    cap_environment = parse_kernel_environment(cap_kernel)
    require(all(cap_loaded[name]["sha256"] == expected[name] for name in cap_loaded
                if name != "B38.CaptureFive")
            and cap_environment["axioms"] == spec["capture_closure_axioms"]
            and set(cap_environment["index"]) == set(spec["basis_declarations"])
            and not cap_environment["unsafe"],
            "CAPTURE_CLOSURE_DRIFT")
    bridge_env = dict(base_env, OCAMLPATH=f"{bridge_plugin.parents[2]}:{prefix}/lib")
    texts = {name: _audit(repository, spec, name, output / name, rocq, flags, bridge_env)
             for name in ("AuditThree", "AuditSources", "AuditExpected")}
    graphs = [read_dependency_graph(line) for line in texts["AuditThree"].splitlines()
              if line.startswith("DECLASSICA_NATIVE_DEPENDENCIES ")]
    require(len(graphs) == 3 and {g["root"] for g in graphs} == set(spec["probe_targets"])
            and all(g["budget_complete"] is True and not g["classical_paths"]
                    and not g["other_assumption_paths"]
                    and not any(status in {"assumption", "unavailable", "section_variable"}
                                for status in g["nodes"].values()) for g in graphs),
            "PROBE_DEPENDENCY_GRAPH")
    declarations = []
    for actual_label, source_label, expected_label in LABELS:
        actual = read_declaration(texts["AuditThree"], actual_label)
        original = read_declaration(texts["AuditSources"], source_label)
        candidate = read_declaration(texts["AuditExpected"], expected_label)
        require(actual.canonical in spec["probe_targets"]
                and actual.public_type.tree == original.public_type.tree
                and actual.constraints == original.constraints
                and actual.public_type.tree == candidate.public_type.tree
                and actual.constraints == candidate.constraints
                and actual.body_type.tree == candidate.body_type.tree
                and actual.body.tree == candidate.body.tree,
                "PROBE_TYPE_UNIVERSE_OR_BODY_DRIFT:" + actual.canonical)
        declarations.append({"source": original.canonical, "target": actual.canonical,
                             "public_type_sha256": hashlib.sha256(canonical(actual.public_type.tree)).hexdigest(),
                             "opaque_body_sha256": hashlib.sha256(canonical(actual.body.tree)).hexdigest(),
                             "constraints": actual.constraints})
    require([row["target"] for row in declarations] == spec["probe_targets"],
            "PROBE_ORDER_DRIFT")
    return {"schema": "declassica.release-basis93-check.v1", "status": STATUS,
            "anchor_sha256": anchor_sha256, "environment_id": anchor["environment_id"],
            "generation_id": anchor["generation_id"], "spec_sha256": anchor["spec_sha256"],
            "toolchain_installation_sha256": fixed["installation_sha256"],
            "foundation_artifact_count": 209, "generation_artifact_count": 52,
            "loaded_artifacts_sha256": hashlib.sha256(canonical(expected)).hexdigest(),
            "basis_declarations": sorted(spec["basis_declarations"]),
            "declarations": declarations,
            "gates": {name: "PASS" for name in ("G-TYPE", "G-ASSUMPTIONS", "G-COMPLETE",
                                                 "G-REPLAY", "G-COVERAGE", "G-CLOSURE",
                                                 "G-COMPUTATION")},
            "scope": "fixed V4 foundation and three named B34-G probes only"}


def issue(repository: Path, environment: Path, anchor_path: Path,
          anchor_sha256: str, output: Path) -> Path:
    result = check(repository, environment, anchor_path, anchor_sha256, output)
    receipt = {"schema": SCHEMA, "status": STATUS, "check": result,
               "check_sha256": hashlib.sha256(canonical(result)).hexdigest()}
    path = output / "receipt.json"
    path.write_bytes(canonical(receipt) + b"\n")
    return path


def reverify(repository: Path, environment: Path, receipt: Path,
             anchor_path: Path, anchor_sha256: str, output: Path) -> dict:
    saved = strict_json(receipt.read_bytes())
    require(saved.get("schema") == SCHEMA and saved.get("status") == STATUS
            and saved.get("check_sha256") == hashlib.sha256(canonical(saved.get("check"))).hexdigest()
            and saved["check"].get("anchor_sha256") == anchor_sha256,
            "RECEIPT_SCHEMA_OR_BINDING")
    actual = check(repository, environment, anchor_path, anchor_sha256, output)
    require(canonical(actual) == canonical(saved["check"]),
            "RECEIPT_CONTENT_DRIFT")
    return actual
