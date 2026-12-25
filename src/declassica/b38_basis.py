"""B38 research-only basis capture and frozen-candidate comparison.

Nothing in this module participates in native-typed acceptance or receipts.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import os
import shutil
import subprocess

from .isolation import require_run_destination
from .native_dependencies import assumption_paths, read_dependency_graph
from .rocq import Toolchain
from .toolchain_lock import validate_installation


NAMES = frozenset(("Corelib.Init.Logic.eq", "Corelib.Init.Datatypes.eq_true"))
R_NAMES = NAMES | frozenset(("Stdlib.Sets.Ensembles.Empty_set",
                            "Stdlib.Sets.Ensembles.Singleton",
                            "Stdlib.Logic.EqdepFacts.eq_dep"))
PREFIX = "DECLASSICA_B38_CAPTURE "
FIELDS = {"name", "packet", "block_bytes", "index_bit", "kind",
          "parameters", "indices", "constructors", "universe_bytes",
          "universe_kind", "relevance_kind", "squash_kind",
          "relevance_bytes", "squash_bytes", "variance_bytes",
          "typing_flags_bytes", "declaration"}


def _digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical(data: dict) -> bytes:
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def _check_declaration(item: dict) -> None:
    """Check the fixed 9.3 structural codec before assigning an identity hash."""
    value = item.get("declaration")
    if (not isinstance(value, list) or len(value) != 12
            or value[0] != "b38-inductive-struct-v2"
            or value[1] != item["name"].encode().hex()
            or value[2] != item["packet"] or value[3] != "finite"
            or value[4] != item["parameters"] or value[5] > value[4]
            or not isinstance(value[6], list) or value[7] != "monomorphic"
            or not isinstance(value[9], list) or len(value[9]) != 1
            or value[11] not in (None, True, False)):
        raise ValueError("B38_CAPTURE_STRUCTURE")
    template = value[8]
    if template is not None and (not isinstance(template, list) or len(template) != 5
                                 or template[0] != "template"
                                 or not isinstance(template[1], list)
                                 or not isinstance(template[3], list)
                                 or len(template[3]) != 5
                                 or template[3][0] != "abstract_context"
                                 or not isinstance(template[4], list)
                                 or len(template[4]) != 2):
        raise ValueError("B38_CAPTURE_STRUCTURE")
    packet = value[9][0]
    if (not isinstance(packet, list) or len(packet) != 15
            or packet[0] != "packet"
            or packet[1] != item["name"].rsplit(".", 1)[-1].encode().hex()
            or not isinstance(packet[2], list) or not isinstance(packet[6], list)
            or packet[6] != [x.encode().hex() for x in item["constructors"]]
            or not isinstance(packet[7], list) or len(packet[7]) != len(packet[6])
            or packet[12] != item["squash_kind"]
            or packet[13] != item["relevance_kind"]
            or packet[14] is not True):
        raise ValueError("B38_CAPTURE_STRUCTURE")
    flags = value[10]
    if (not isinstance(flags, list) or len(flags) != 13
            or flags[0] != "typing_flags"
            or any(type(x) is not bool for x in flags[1:])
            or not all(flags[i] for i in (1, 2, 3, 4))
            or any(flags[i] for i in (9, 10, 12))):
        raise ValueError("B38_CAPTURE_STRUCTURE")


def parse_capture(log: str, names: frozenset[str] = NAMES) -> dict[str, dict]:
    """Read exactly the selected fixed 9.3 kernel-object records; fail closed."""
    records: dict[str, dict] = {}
    for line in log.splitlines():
        if not line.startswith(PREFIX):
            continue
        item = json.loads(line[len(PREFIX):])
        if "declaration" not in item:
            raise ValueError("B38_CAPTURE_STRUCTURE")
        if (set(item) != FIELDS
                or item["name"] not in names or item["name"] in records
                or item["packet"] != 0 or item["index_bit"] is not True
                or item["kind"] != "inductive"
                or type(item["parameters"]) is not int or item["parameters"] < 0
                or type(item["indices"]) is not int or item["indices"] < 0
                or item["universe_kind"] not in {"monomorphic", "polymorphic"}
                or item["relevance_kind"] not in {"relevant", "irrelevant", "variable"}
                or item["squash_kind"] not in {"none", "always", "sometimes"}
                or not isinstance(item["constructors"], list)
                or (not item["constructors"]
                    and item["name"] != "Stdlib.Sets.Ensembles.Empty_set")
                or any(not isinstance(x, str) or not x for x in item["constructors"])):
            raise ValueError("B38_CAPTURE_IDENTITY")
        try:
            content = bytes.fromhex(item["block_bytes"])
            details = {key: bytes.fromhex(item[key]) for key in (
                "universe_bytes", "relevance_bytes", "squash_bytes",
                "variance_bytes", "typing_flags_bytes")}
        except (TypeError, ValueError) as error:
            raise ValueError("B38_CAPTURE_CONTENT") from error
        if not content or any(not value for value in details.values()):
            raise ValueError("B38_CAPTURE_CONTENT")
        _check_declaration(item)
        records[item["name"]] = {
            "name": item["name"], "packet": 0, "kind": "inductive",
            "index_bit": True, "parameters": item["parameters"],
            "indices": item["indices"], "constructors": item["constructors"],
            "universe_kind": item["universe_kind"],
            "relevance_kind": item["relevance_kind"],
            "squash_kind": item["squash_kind"],
            "declaration": item["declaration"],
            "declaration_sha256": _digest(_canonical(item["declaration"])),
            "content_sha256": _digest(content),
            **{key.removesuffix("_bytes") + "_sha256": _digest(value)
               for key, value in details.items()},
        }
    if set(records) != names:
        raise ValueError("B38_CAPTURE_INCOMPLETE")
    return records


def checked_artifacts(log: str, load_paths: dict[str, Path], *,
                      required: set[str]) -> dict[str, dict]:
    """Bind each library named by the successful checker to one loaded .vo."""
    lines = log.splitlines()
    if (sum(line == "Modules were successfully checked" for line in lines) != 1
            or any(line.strip() and (line.startswith("Error:")
                      or line.startswith("Anomaly:") or line.startswith("Fatal error:"))
                   for line in lines)
            or not any(line == "Modules were successfully checked" for line in lines)):
        raise ValueError("B38_KERNEL_SCOPE")
    tail = lines[lines.index("Modules were successfully checked") + 1:]
    if (not tail or any(line.strip() and not (
            line in {"CONTEXT SUMMARY", "==============="}
            or line.startswith("* ") or line.startswith("    ")) for line in tail)):
        raise ValueError("B38_KERNEL_SCOPE")
    try:
        parse_kernel_environment(log)
    except ValueError as error:
        raise ValueError("B38_KERNEL_SCOPE") from error
    modules = [line.removeprefix("Checking library: ") for line in lines
               if line.startswith("Checking library: ")]
    if not modules or len(modules) != len(set(modules)) or not required <= set(modules):
        raise ValueError("B38_KERNEL_SCOPE")
    result = {}
    physical = set()
    for logical in modules:
        parts = logical.split(".")
        if (len(parts) < 2 or any(not p or p in {".", ".."} for p in parts)
                or parts[0] not in load_paths):
            raise ValueError("B38_KERNEL_SCOPE")
        try:
            root = load_paths[parts[0]].resolve(strict=True)
        except (FileNotFoundError, NotADirectoryError) as error:
            raise ValueError("B38_CHECKED_ARTIFACT") from error
        path = (root.joinpath(*parts[1:])).with_suffix(".vo")
        if not path.is_file():
            raise ValueError("B38_CHECKED_ARTIFACT")
        origin = path.resolve(strict=True)
        if not origin.is_relative_to(root) or origin in physical:
            raise ValueError("B38_CHECKED_ARTIFACT")
        physical.add(origin)
        result[logical] = {"path": str(origin), "sha256": _digest(origin.read_bytes())}
    return result


def parse_basis_graphs(log: str, names: frozenset[str] = NAMES) -> dict[str, dict]:
    rows = [line for line in log.splitlines()
            if line.startswith("DECLASSICA_NATIVE_DEPENDENCIES ")]
    if len(rows) != len(names):
        raise ValueError("B38_BASIS_GRAPH")
    graphs = {}
    for row in rows:
        graph = read_dependency_graph(row)
        root = graph["root"]
        name, sep, packet = root.partition("#")
        if (not sep or packet != "0" or name not in names or name in graphs
                or graph["budget_complete"] is not True
                or graph["nodes"].get(root) != "inductive"
                or any(status in {"unavailable", "section_variable", "assumption"}
                       for status in graph["nodes"].values())):
            raise ValueError("B38_BASIS_GRAPH")
        graphs[name] = graph
    if set(graphs) != names:
        raise ValueError("B38_BASIS_GRAPH")
    return graphs


def _check_basis_graphs(graphs: object, names: frozenset[str] = NAMES) -> None:
    if not isinstance(graphs, dict) or set(graphs) != names:
        raise ValueError("B38_BASIS_GRAPH")
    for name, graph in graphs.items():
        if not isinstance(graph, dict):
            raise ValueError("B38_BASIS_GRAPH")
        nodes = graph.get("nodes")
        if (graph.get("root") != name + "#0"
                or graph.get("budget_complete") is not True
                or not isinstance(nodes, dict) or nodes.get(name + "#0") != "inductive"
                or any(status not in {"inductive", "constructor", "transparent",
                                      "opaque", "primitive"} for status in nodes.values())
                or any(len(edge) != 3 or edge[0] not in {"public_type", "body_term"}
                       or edge[1] not in nodes or edge[2] not in nodes
                       for edge in graph.get("edges", []))):
            raise ValueError("B38_BASIS_GRAPH")


def match_capture_evidence(candidate: dict, capture_log: str, kernel_log: str,
                           load_paths: dict[str, Path]) -> None:
    """Reconcile a candidate with the two raw Rocq transcripts and live .vo bytes."""
    if parse_capture(capture_log) != candidate.get("records"):
        raise ValueError("B38_CAPTURE_DRIFT")
    if _canonical(parse_basis_graphs(capture_log)) != _canonical(candidate.get("basis_graphs")):
        raise ValueError("B38_BASIS_GRAPH_DRIFT")
    commands = {row.get("label"): row for row in candidate.get("commands", [])}
    if (set(commands) != {"build", "capture", "kernel"}
            or commands["capture"].get("log_sha256") != _digest(capture_log.encode())
            or commands["kernel"].get("log_sha256") != _digest(kernel_log.encode())):
        raise ValueError("B38_COMMAND_LOG_DRIFT")
    checked = checked_artifacts(kernel_log, load_paths, required={
        "Corelib.Init.Logic", "Corelib.Init.Datatypes", "B38.Capture"})
    if checked != candidate.get("checked_artifacts"):
        raise ValueError("B38_CHECKED_ARTIFACT_DRIFT")


def verify_candidate(candidate: dict, frozen: dict) -> str:
    """Compare a generated candidate to an independently supplied test freeze.

    A match is a research result, never a production approval or VERIFIED.
    """
    if (candidate.get("schema") != "b38-basis-candidate-v2"
            or candidate.get("status") != "CANDIDATE"
            or candidate.get("scope") != "RESEARCH_ONLY_ROCQ_93_CORELIB_TWO"
            or set(candidate.get("records", {})) != NAMES
            or set(candidate.get("artifacts", {})) != {
                "Corelib.Init.Logic", "Corelib.Init.Datatypes", "B38.Capture"}
            or [x.get("label") for x in candidate.get("commands", [])]
            != ["build", "capture", "kernel"]
            or any(x.get("exit_code") != 0 for x in candidate["commands"])):
        raise ValueError("B38_CANDIDATE_SCHEMA")
    def digest(value):
        return (isinstance(value, str) and len(value) == 64
                and all(char in "0123456789abcdef" for char in value))

    for field in ("lock_sha256", "installation_sha256", "compiler_sha256",
                  "checker_sha256", "plugin_sha256"):
        if not digest(candidate.get(field)):
            raise ValueError("B38_CANDIDATE_PROVENANCE")
    for name, record in candidate["records"].items():
        if (record.get("name") != name or record.get("index_bit") is not True
                or not digest(record.get("content_sha256"))):
            raise ValueError("B38_CANDIDATE_RECORD")
        try:
            _check_declaration(record)
        except (KeyError, TypeError, ValueError) as error:
            raise ValueError("B38_CANDIDATE_RECORD") from error
        if record.get("declaration_sha256") != _digest(_canonical(record["declaration"])):
            raise ValueError("B38_CANDIDATE_RECORD")
    _check_basis_graphs(candidate.get("basis_graphs"))
    checked = candidate.get("checked_artifacts")
    if (not isinstance(checked, dict) or not checked
            or not set(candidate["artifacts"]) <= set(checked)):
        raise ValueError("B38_KERNEL_SCOPE")
    if any(checked[name] != artifact for name, artifact in candidate["artifacts"].items()):
        raise ValueError("B38_ARTIFACT_ORIGIN")
    if (frozen.get("schema") != "b38-basis-review-v1"
            or frozen.get("status") != "RESEARCH_TEST_FROZEN"
            or frozen.get("candidate_sha256") != _digest(_canonical(candidate))):
        raise ValueError("B38_NOT_INDEPENDENTLY_FROZEN")
    seen_paths = set()
    for artifact in checked.values():
        if not isinstance(artifact, dict) or not digest(artifact.get("sha256")):
            raise ValueError("B38_ARTIFACT_SCHEMA")
        path = Path(artifact["path"])
        if not path.is_absolute() or path in seen_paths:
            raise ValueError("B38_ARTIFACT_ORIGIN")
        seen_paths.add(path)
        if not path.is_file() or _digest(path.read_bytes()) != artifact["sha256"]:
            raise ValueError("B38_ARTIFACT_DRIFT")
    return "RESEARCH_TEST_MATCH"


def capture_basis(repository: Path, lock_path: Path, output: Path, *,
                  expanded: bool = False) -> dict:
    """Capture fixed Rocq 9.3 inductives into a non-approved candidate.

    This function never writes to the production contract or receipt store.
    """
    repository = repository.resolve(strict=True)
    lock_path = lock_path.resolve(strict=True)
    lock = json.loads(lock_path.read_text())
    if lock.get("rocq") != "9.3.0":
        raise ValueError("B38_ONLY_ROCQ_93")
    toolchain = Toolchain.from_lock(lock_path)
    output = require_run_destination(output, (repository / "native/b38_basis", lock_path,
                                              toolchain.prefix))
    if output.exists():
        raise FileExistsError(output)
    validate_installation(lock)
    output.mkdir(parents=True)
    source = repository / "native/b38_basis"
    capture_name = "CaptureFive" if expanded else "Capture"
    names = R_NAMES if expanded else NAMES
    for name in ("dune", "dune-project", "basis.ml", capture_name + ".v"):
        shutil.copyfile(source / name, output / name)
    env = toolchain.environment()
    env["LANG"] = "C"
    commands = []

    def execute(label: str, argv: list[str], *, use_plugins=False) -> str:
        actual_env = dict(env)
        if use_plugins:
            actual_env["OCAMLPATH"] = os.pathsep.join((str(output / "plugins"),
                                                        actual_env["OCAMLPATH"]))
        proc = subprocess.run(argv, cwd=output, env=actual_env, text=True,
                              capture_output=True, timeout=180)
        log = proc.stdout + proc.stderr
        (output / f"{label}.log").write_text(log)
        commands.append({"label": label, "argv": argv, "exit_code": proc.returncode,
                         "log_sha256": _digest(log.encode())})
        if proc.returncode:
            raise RuntimeError(f"B38_{label.upper()}_FAILED: {log[-1200:]}")
        return log

    execute("build", [str(toolchain.bin / "dune"), "build", "--root", str(output),
                      "--no-config", "--cache=disabled", "-j1", "@install"])
    built = output / "_build/install/default/lib/declassica_b38_basis"
    package = output / "plugins/declassica_b38_basis"
    (package / "plugin").mkdir(parents=True)
    shutil.copyfile(built / "META", package / "META")
    plugin = package / "plugin/declassica_b38_basis.cmxs"
    shutil.copyfile(built / "plugin/declassica_b38_basis.cmxs", plugin)
    ltac2 = toolchain.prefix / "lib/coq/user-contrib/Ltac2"
    paths = ["-Q", str(output), "B38", "-Q", str(ltac2), "Ltac2"]
    if expanded:
        paths += ["-Q", str(toolchain.stdlib), "Stdlib"]
    capture = execute("capture", [str(toolchain.bin / "rocq"), "c", "-q", *paths,
                                  str(output / (capture_name + ".v"))], use_plugins=True)
    records = parse_capture(capture, names)
    basis_graphs = parse_basis_graphs(capture, names)
    _check_basis_graphs(basis_graphs, names)
    check_paths = ["-Q", str(toolchain.corelib), "Corelib", *paths]
    kernel_log = execute("kernel", [str(toolchain.bin / "rocq"), "check", "-o", "-boot",
                                    *check_paths, "B38." + capture_name], use_plugins=True)
    module_names = {name.rsplit(".", 1)[0] for name in names}
    module_names.add("B38." + capture_name)
    checked = checked_artifacts(kernel_log, {
        "Corelib": toolchain.corelib, "Stdlib": toolchain.stdlib,
        "Ltac2": ltac2, "B38": output}, required=module_names)
    artifacts = {}
    for logical in sorted(module_names):
        prefix, *parts = logical.split(".")
        root = {"Corelib": toolchain.corelib, "Stdlib": toolchain.stdlib,
                "B38": output}[prefix]
        file = root.joinpath(*parts).with_suffix(".vo")
        artifacts[logical] = {"path": str(file.resolve(strict=True)),
                              "sha256": _digest(file.read_bytes())}
    candidate = {
        "schema": "b38-r-basis-candidate-v1" if expanded else "b38-basis-candidate-v2",
        "status": "CANDIDATE",
        "scope": "RESEARCH_ONLY_ROCQ_93_FIVE" if expanded else "RESEARCH_ONLY_ROCQ_93_CORELIB_TWO",
        "lock_sha256": _digest(lock_path.read_bytes()),
        "installation_sha256": lock["installation_sha256"],
        "compiler_sha256": _digest((toolchain.bin / "rocq").read_bytes()),
        "checker_sha256": _digest((toolchain.bin / "rocq").read_bytes()),
        "plugin_sha256": _digest(plugin.read_bytes()),
        "artifacts": artifacts, "checked_artifacts": checked,
        "records": records, "basis_graphs": basis_graphs, "commands": commands,
    }
    (output / "candidate.json").write_text(json.dumps(candidate, indent=2) + "\n")
    return candidate


def audit_scopes(environment: dict, roots: dict[str, dict], basis_records: dict) -> dict:
    """Keep module-closure findings separate from each kernel-term root.

    The source role records its classical paths; target and client reject them.
    Existing module-load restrictions remain the caller's separate gate.
    """
    if set(environment) != {"index", "axioms", "unsafe"}:
        raise ValueError("B38_ENVIRONMENT_SCHEMA")
    if environment["unsafe"]:
        raise ValueError("B38_UNSAFE_ENVIRONMENT")
    if not isinstance(basis_records, dict) or any(
        name not in NAMES or record.get("name") != name
        or record.get("index_bit") is not True
        or not isinstance(record.get("content_sha256"), str)
        or len(record["content_sha256"]) != 64
        for name, record in basis_records.items()
    ):
        raise ValueError("B38_BASIS_CANDIDATE_RECORD")
    unknown = set(environment["index"]) - basis_records.keys()
    if unknown:
        raise ValueError("B38_UNCERTIFIED_ENVIRONMENT_INDEX")
    result = {"environment_index": sorted(set(environment["index"])),
              "environment_axioms": sorted(set(environment["axioms"])),
              "roots": {}}
    root_index: set[str] = set()
    for role, graph in roots.items():
        if role not in {"source", "target", "client"}:
            raise ValueError("B38_ROOT_ROLE")
        nodes = graph.get("nodes", {})
        if (graph.get("budget_complete") is not True or not isinstance(nodes, dict)
                or graph.get("root") not in nodes
                or any(status not in {"assumption", "transparent", "opaque",
                                      "primitive", "inductive", "constructor"}
                       for status in nodes.values())):
            raise ValueError("B38_INCOMPLETE_GRAPH")
        edges = graph.get("edges", [])
        if any(len(edge) != 3 or edge[0] not in {"public_type", "body_term"}
               or edge[1] not in nodes or edge[2] not in nodes
               for edge in edges):
            raise ValueError("B38_INCOMPLETE_GRAPH")
        indices = sorted({name.split("#", 1)[0] for name, status in nodes.items()
                          if status in {"inductive", "constructor"}
                          and name.split("#", 1)[0] in NAMES})
        if set(indices) - basis_records.keys():
            raise ValueError("B38_UNCERTIFIED_ROOT_INDEX")
        roots_axioms = {name for name, status in nodes.items() if status == "assumption"}
        paths = assumption_paths(graph, roots_axioms)
        if roots_axioms and not paths:
            raise ValueError("B38_INCOMPLETE_GRAPH")
        if role != "source" and paths:
            raise ValueError("B38_TARGET_AXIOM")
        root_index.update(indices)
        result["roots"][role] = {"root": graph["root"], "index": indices,
                                 "forbidden_axiom_paths": paths,
                                 "node_count": len(nodes), "edge_count": len(edges)}
    result["environment_only_index"] = sorted(set(environment["index"]) - root_index)
    return result


def parse_kernel_environment(log: str) -> dict:
    """Parse the fixed 9.3 checker categories without merging axioms/indexes."""
    if log.count("CONTEXT SUMMARY") != 1:
        raise ValueError("B38_KERNEL_SUMMARY")
    summary: dict[str, list[str]] = {}
    current = None
    for line in log.split("CONTEXT SUMMARY", 1)[1].splitlines():
        if line.startswith("* "):
            key, sep, value = line[2:].partition(":")
            if not sep or (key != "Theory" and key in summary):
                raise ValueError("B38_KERNEL_SUMMARY")
            summary.setdefault(key, []).append(value.strip())
            current = key
        elif line.startswith("    ") and line.strip() and current:
            summary[current].append(line.strip())
    unsafe_labels = ("Constants/Inductives relying on type-in-type",
                     "Constants/Inductives relying on unsafe (co)fixpoints",
                     "Inductives whose positivity is assumed")
    if (set(summary) != {"Theory", "Axioms", "Inductives relying on indices not mattering",
                         *unsafe_labels}
            or set(summary["Theory"]) != {"Set is predicative",
                                              "Rewrite rules are not allowed"}):
        raise ValueError("B38_KERNEL_SUMMARY")

    def entries(label):
        values = summary[label]
        if values and values[0] == "":
            values = values[1:]
        if values == ["<none>"]:
            return []
        if not values or "<none>" in values or any(not value for value in values):
            raise ValueError("B38_KERNEL_SUMMARY")
        return values

    return {"index": entries("Inductives relying on indices not mattering"),
            "axioms": entries("Axioms"),
            "unsafe": [item for label in unsafe_labels for item in entries(label)]}
