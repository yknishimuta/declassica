"""Builder for the fixed opt-in selective Sets profile."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import uuid

REPO = Path(__file__).resolve().parents[2]
from declassica.native_dependencies import read_dependency_graph  # noqa: E402
from declassica.native_materialize import (  # noqa: E402
    SectionBinder, read_declaration, render_section_body,
)


class PipelineError(RuntimeError):
    pass


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_revision(root: Path) -> str:
    """Bind checkout or verified source archive provenance without requiring .git."""
    release = root / "RELEASE_ENVIRONMENT.json"
    if release.is_file() and not release.is_symlink():
        marker = json.loads(release.read_text())
        archive = json.loads((root / "SNAPSHOT.json").read_text())
        commit = archive.get("commit", "")
        if (marker.get("schema") != "declassica.release-sets92-materialization.v1"
                or marker.get("source_commit") != commit
                or marker.get("selection_sha256") != sha(
                    root / "src/declassica/data/selective_sets92/selection.json")
                or archive.get("sha256", {}).get("src/declassica/selective_builder.py")
                != sha(root / "src/declassica/selective_builder.py")
                or not re.fullmatch(r"[0-9a-f]{40}", commit)):
            raise PipelineError("RELEASE_SOURCE_MATERIALIZATION_DRIFT")
        return commit
    archive = root / "SNAPSHOT.json"
    if archive.is_file() and not archive.is_symlink():
        marker = json.loads(archive.read_text())
        commit = marker.get("commit", "")
        hashes = marker.get("sha256", {})
        for relative in ("src/declassica/selective_builder.py",
                         "src/declassica/data/selective_sets92/selection.json"):
            if hashes.get(relative) != sha(root / relative):
                raise PipelineError(f"SOURCE_ARCHIVE_DRIFT:{relative}")
        if not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise PipelineError("SOURCE_ARCHIVE_COMMIT")
        return commit
    result = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, text=True,
                            capture_output=True, timeout=10, check=False)
    commit = result.stdout.strip()
    if result.returncode or not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise PipelineError("SOURCE_REVISION_UNPINNED")
    return commit


def pinned(path: str, expected: str) -> Path:
    resolved = Path(path)
    if not resolved.is_absolute():
        resolved = REPO / resolved
    if not re.fullmatch(r"[0-9a-f]{64}", expected) or not resolved.is_file() or resolved.is_symlink():
        raise PipelineError(f"UNPINNED_INPUT:{path}")
    if sha(resolved) != expected:
        raise PipelineError(f"INPUT_HASH_DRIFT:{path}")
    return resolved


def validate_spec(spec: dict) -> None:
    if spec.get("schema") != "declassica.b63-selective-input.v1" or spec.get("profile") != "NATIVE_CIC_STRICT":
        raise PipelineError("INPUT_SCHEMA_OR_PROFILE")
    namespace = spec.get("destination_namespace", "")
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", namespace) or namespace in {"Stdlib", "Corelib"}:
        raise PipelineError("NAMESPACE_COLLISION")
    selected = spec.get("selected", [])
    if not selected or len(selected) != len(set(selected)):
        raise PipelineError("DUPLICATE_TARGET")
    if not set(selected) <= set(spec.get("targets", {})):
        raise PipelineError("UNKNOWN_TARGET")
    if spec.get("mode") not in {"verified_candidate_reuse", "fresh_synthesis"}:
        raise PipelineError("UNSUPPORTED_CANDIDATE_MODE")
    budget = spec.get("budget", {})
    if (not 1 <= budget.get("command_seconds", 0) <= 600
            or not 1 <= budget.get("module_builds", 0) <= 30):
        raise PipelineError("INVALID_BUDGET")
    for item in [spec.get("toolchain_lock", {}), *spec.get("components", {}).values(),
                 *(spec.get("targets", {}).values()
                   if spec.get("mode") == "verified_candidate_reuse" else ())]:
        if not re.fullmatch(r"[0-9a-f]{64}", item.get("sha256", "")):
            raise PipelineError("UNPINNED_INPUT")
    for name in selected:
        target = spec["targets"][name]
        keys = (("audit_sha256", "client_sha256", "original_audit_sha256")
                if spec["mode"] == "verified_candidate_reuse" else ("client_sha256",))
        for key in keys:
            if not re.fullmatch(r"[0-9a-f]{64}", target.get(key, "")):
                raise PipelineError("UNPINNED_INPUT")
        if (not target.get("original_universe_display", "").startswith("Type@{")
                or not target.get("candidate_universe_display", "").startswith("Type@{")):
            raise PipelineError("UNIVERSE_MAPPING_MISSING")
        if spec["mode"] == "fresh_synthesis" and not target.get("synthesis"):
            raise PipelineError("NO_SYNTHESIS_ADAPTER")
        if spec["mode"] == "fresh_synthesis":
            audit = target.get("original_audit_source", {})
            if not re.fullmatch(r"[0-9a-f]{64}", audit.get("sha256", "")):
                raise PipelineError("ORIGINAL_AUDIT_SOURCE_UNPINNED")
    if len(selected) > 1 and not re.fullmatch(
            r"[0-9a-f]{64}", spec.get("combined_client", {}).get("sha256", "")):
        raise PipelineError("UNPINNED_COMBINED_CLIENT")


def module_of(reference: str) -> str:
    # Kernel graph references can carry constructor indices such as cardinal#0.
    parts = reference.split("#", 1)[0].split(".")
    return ".".join(parts[:-1])


def plan(spec: dict, graph: dict[str, set[str]]) -> dict:
    validate_spec(spec)
    components = spec["components"]
    needed = set()
    for target in spec["selected"]:
        for reference in graph[target]:
            if not reference.startswith("Stdlib.Sets."):
                continue
            module = module_of(reference)
            if module not in components:
                raise PipelineError(f"MISSING_COMPONENT:{reference}")
            needed.add(module)
    visiting, done, order = set(), set(), []

    def visit(module: str) -> None:
        if module in done:
            return
        if module in visiting:
            raise PipelineError(f"COMPONENT_CYCLE:{module}")
        if module not in components:
            raise PipelineError(f"MISSING_COMPONENT:{module}")
        visiting.add(module)
        for predecessor in components[module].get("requires", []):
            visit(predecessor)
        visiting.remove(module)
        done.add(module)
        order.append(module)

    for module in sorted(needed):
        visit(module)
    if (len(order) + 2 * len(spec["selected"]) + (len(spec["selected"]) > 1)
            > spec["budget"]["module_builds"]):
        raise PipelineError("MODULE_BUDGET")
    return {"modules": order, "needed_references": sorted(set().union(*graph.values()))}


def replan(spec: dict, before: dict[str, set[str]], after: dict[str, set[str]]) -> dict:
    """Report the exact generated modules invalidated by a changed typed graph."""
    old, new = plan(spec, before), plan(spec, after)
    prior, current = set(old["modules"]), set(new["modules"])
    changed = prior ^ current
    reverse: dict[str, set[str]] = {name: set() for name in spec["components"]}
    for module, component in spec["components"].items():
        for required in component.get("requires", []):
            if required not in reverse:
                raise PipelineError(f"MISSING_COMPONENT:{required}")
            reverse[required].add(module)
    impacted, pending = set(changed), list(changed)
    while pending:
        for consumer in reverse[pending.pop()]:
            if consumer not in impacted:
                impacted.add(consumer)
                pending.append(consumer)
    return {"before": old["modules"], "after": new["modules"],
            "added": sorted(current - prior), "removed": sorted(prior - current),
            "invalidated": sorted(impacted & current),
            "rebuild_order": [module for module in new["modules"] if module in impacted]}


def validate_candidate_graph(graph: dict, expected_root: str) -> None:
    if graph["root"] != expected_root or not graph["budget_complete"]:
        raise PipelineError("CANDIDATE_GRAPH_INCOMPLETE")
    if any(status == "assumption" for status in graph["nodes"].values()):
        raise PipelineError("CANDIDATE_AXIOM_DEPENDENCY")


def command(args: list[str], run: Path, label: str, seconds: int, *, env=None) -> str:
    log = run / f"{label}.log"
    receipt = run / f"{label}.json"
    if log.exists() or receipt.exists():
        raise PipelineError(f"IMMUTABLE_RESULT_EXISTS:{label}")
    with log.open("w") as output:
        try:
            p = subprocess.run(args, stdout=output, stderr=subprocess.STDOUT,
                               timeout=seconds, env=env, cwd=REPO, check=False)
            result = {"exit_code": p.returncode}
        except subprocess.TimeoutExpired:
            result = {"timeout_seconds": seconds}
    receipt.write_text(json.dumps({"argv": args, **result}, indent=2) + "\n")
    if result.get("exit_code") != 0:
        raise PipelineError(f"COMMAND_FAILED:{label}:{result}")
    return log.read_text()


def load_evidence(spec: dict) -> tuple[dict, dict]:
    graphs, originals = {}, {}
    for name in spec["selected"]:
        target = spec["targets"][name]
        source = pinned(target["candidate_source"], target["sha256"])
        text = pinned(target["audit_log"], target["audit_sha256"]).read_text()
        declaration = read_declaration(text, target["audit_label"])
        graph = read_dependency_graph(text)
        if declaration.canonical != target["candidate_name"] or graph["root"] != declaration.canonical:
            raise PipelineError(f"CANDIDATE_ORIGIN:{name}")
        if not graph["budget_complete"] or any(s == "assumption" for s in graph["nodes"].values()):
            raise PipelineError(f"CANDIDATE_AXIOM_OR_INCOMPLETE_GRAPH:{name}")
        if declaration.canonical.rsplit(".", 1)[-1] != name.rsplit(".", 1)[-1]:
            raise PipelineError(f"CANDIDATE_NAME:{name}")
        if not source.read_text().strip():
            raise PipelineError(f"EMPTY_CANDIDATE:{name}")
        graphs[name] = set(graph["nodes"])
        originals[name] = declaration
    return graphs, originals


def load_path(opam: Path, run: Path, namespace: str, selected: list[str], target_specs: dict) -> list[str]:
    stdlib = opam / "lib/coq/user-contrib/Stdlib"
    mapping = ["-boot", "-Q", str(opam / "lib/coq/theories"), "Corelib"]
    for directory in sorted(stdlib.iterdir()):
        if directory.is_dir() and directory.name != "Sets":
            mapping += ["-Q", str(directory), f"Stdlib.{directory.name}"]
    mapping += ["-Q", str(run / "Stdlib/Sets"), "Stdlib.Sets",
                "-Q", str(run / namespace), namespace]
    return mapping


def copy_source(source: Path, destination: Path) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        raise PipelineError(f"OUTPUT_EXISTS:{destination}")
    shutil.copyfile(source, destination)


def generate_component(item: dict, destination: Path) -> str:
    """Apply a pinned source transform; unsupported structure has no fallback."""
    producer = item.get("producer", {"kind": "pinned_provider"})
    kind = producer["kind"]
    if kind == "pinned_provider":
        source = pinned(item["path"], item["sha256"])
        copy_source(source, destination)
    elif kind in {"exact_replace", "exact_prefix"}:
        source = pinned(producer["original_path"], producer["original_sha256"])
        data = source.read_bytes()
        if kind == "exact_replace":
            for change in producer["changes"]:
                before = change["before"].encode()
                if data.count(before) != 1:
                    raise PipelineError("UNSAFE_SOURCE_REWRITE")
                data = data.replace(before, change["after"].encode())
        else:
            length = producer["prefix_bytes"]
            if not isinstance(length, int) or not 0 < length <= len(data):
                raise PipelineError("UNSAFE_SOURCE_PREFIX")
            data = data[:length]
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
        if sha(destination) != item["sha256"]:
            raise PipelineError("SLICED_SOURCE_HASH_DRIFT")
    else:
        raise PipelineError(f"UNSUPPORTED_SOURCE_PRODUCER:{kind}")
    return kind


def copy_certified_component(spec: dict, module: str, destination: Path,
                             foundation: dict) -> str:
    """Use the separately certified bytes; never rebuild a second basis generation."""
    from .selective_foundation_certify import source_from_producer

    item = spec["components"][module]
    root = Path(foundation["root"])
    relative = Path(*module.split("."))
    source = root / relative.with_suffix(".v")
    artifact = root / relative.with_suffix(".vo")
    if (source.read_bytes() != source_from_producer(item)
            or sha(source) != foundation["source_sha256"][module]
            or sha(artifact) != foundation["vo_sha256"][module]):
        raise PipelineError(f"CERTIFIED_BASIS_DRIFT:{module}")
    copy_source(source, destination)
    copy_source(artifact, destination.with_suffix(".vo"))
    return item["producer"]["kind"]


def fresh_synthesis(spec: dict, target: dict, run: Path, name: str) -> Path:
    adapter = target.get("synthesis", {})
    if adapter.get("kind") == "b46_rocq_probe":
        return b46_probe_synthesis(spec, target, run, name)
    if adapter.get("kind") != "b57_native_project":
        raise PipelineError(f"UNSUPPORTED_SYNTHESIS_ADAPTER:{name}")
    case = Path(adapter["case"])
    for item in adapter["pinned_inputs"]:
        pinned(item["path"], item["sha256"])
    template = pinned(adapter["template"], adapter["template_sha256"]).read_text()
    if template.count("{{BODY}}") != 1:
        raise PipelineError("SYNTHESIS_TEMPLATE_AMBIGUOUS")
    with tempfile.TemporaryDirectory(prefix="declassica-b63-synthesis-", dir="/private/tmp") as temp:
        mirror = Path(temp)
        (mirror / "toolchains").mkdir()
        shutil.copyfile(pinned(spec["toolchain_lock"]["path"],
                               spec["toolchain_lock"]["sha256"]),
                        mirror / "toolchains/native-dev.lock.json")
        for part in ("native", "docs/baseline", str(case)):
            shutil.copytree(REPO / part, mirror / part)
        if case == Path("src/declassica/data/release_sets92/b57"):
            # Preserve the reviewed B57 activation bytes. Its source and client
            # paths use the former package-data name; both resolve to the same
            # pinned files in this disposable synthesis mirror.
            legacy = Path("src/declassica/data/selective_sets92/b57")
            shutil.copytree(REPO / case, mirror / legacy)
        project = run / "synthesis-project"
        args = [sys.executable, "-m", "declassica", "run", "--repository", str(mirror),
                "--activation", str(mirror / case / "activation.json"),
                "--strategy", "native-typed", "--output", str(project),
                "--run-seconds", str(adapter["run_seconds"]),
                "--command-seconds", str(adapter["command_seconds"]),
                "--candidates", str(adapter["candidates"])]
        env = dict(os.environ)
        env["PYTHONPATH"] = str(REPO / "src")
        # A project-level failure after the selected proposal is expected in B57;
        # only an actual typed proposal can be used here.
        try:
            command(args, run, "synthesis-driver", adapter["run_seconds"] + 30, env=env)
        except PipelineError as exc:
            if not str(exc).startswith("COMMAND_FAILED:synthesis-driver:"):
                raise
    proof = project / adapter["proposal_relative"]
    if not proof.is_file():
        raise PipelineError(f"SYNTHESIS_NO_PROPOSAL:{name}")
    request = json.loads((proof.parent / "request.json").read_text())["sha256"]
    proposal = read_declaration(proof.read_text(), request)
    if proposal.canonical != name:
        raise PipelineError(f"SYNTHESIS_ORIGIN:{name}")
    body = proposal.body.gallina
    old_universe = adapter["universe_from"]
    if body.count(old_universe) != 1:
        raise PipelineError("SYNTHESIS_UNIVERSE_MAPPING")
    body = body.replace(old_universe, adapter["universe_to"])
    if name.rsplit(".", 1)[0] in body:
        raise PipelineError("SYNTHESIS_OLD_SOURCE_REFERENCE")
    source = run / "synthesized" / (target["module"] + ".v")
    source.parent.mkdir()
    source.write_text(template.replace("{{BODY}}", body))
    project_result = project / "result.json"
    if not project_result.is_file():
        raise PipelineError("SYNTHESIS_PROJECT_RESULT_MISSING")
    (run / f"synthesis-origin-{name.rsplit('.', 1)[-1]}.json").write_text(json.dumps({
        "method": "b57_native_project",
        "original": name, "proposal": str(proof.relative_to(run)),
        "proposal_sha256": sha(proof), "generated_source_sha256": sha(source),
        "direct_references": sorted({r.canonical for term in
                                     (proposal.public_type, proposal.body)
                                     for r in term.references}),
        "project_driver_accepted": json.loads(project_result.read_text())["accepted"],
    }, indent=2) + "\n")
    return source


def prepare_original_audits(spec: dict, run: Path) -> None:
    """Read original objects from pinned sources; never consume old audit logs."""
    opam = Path(spec["toolchain_root"])
    bridge = Path(spec["audit_bridge_root"])
    flags = ["-boot", "-Q", str(opam / "lib/coq/theories"), "Corelib",
             "-Q", str(opam / "lib/coq/user-contrib/Stdlib"), "Stdlib",
             "-Q", str(opam / "lib/coq/user-contrib/Ltac2"), "Ltac2"]
    for index in range(21, 32):
        flags += ["-Q", str(bridge / "theories" / f"B{index}"), f"B{index}"]
    environment = dict(os.environ)
    environment["OCAMLPATH"] = str(bridge / "bridge/_build/install/default/lib")
    for name in spec["selected"]:
        target = spec["targets"][name]
        source_ref = target["original_audit_source"]
        source = pinned(source_ref["path"], source_ref["sha256"])
        short = name.rsplit(".", 1)[-1]
        destination = run / f"OriginalAudit_{short}.v"
        copy_source(source, destination)
        label = f"original-audit-{short}"
        text = command([str(opam / "bin/rocq"), "c", "-q", *flags,
                        str(destination)], run, label,
                       spec["budget"]["command_seconds"], env=environment)
        declaration = read_declaration(text, target["original_audit_label"])
        if declaration.canonical != name:
            raise PipelineError(f"ORIGINAL_AUDIT_IDENTITY:{name}")
        target["original_audit_log"] = str(run / (label + ".log"))
        target["original_audit_sha256"] = sha(run / (label + ".log"))


def b46_probe_synthesis(spec: dict, target: dict, run: Path, name: str) -> Path:
    """Re-run the B46 typed generator on the pinned original kernel object."""
    adapter = target["synthesis"]
    for item in adapter["pinned_inputs"]:
        pinned(item["path"], item["sha256"])
    probe_item = adapter["probe_source"]
    probe = pinned(probe_item["path"], probe_item["sha256"])
    template = pinned(adapter["template"], adapter["template_sha256"]).read_text()
    if template.count("{{BODY}}") != 1:
        raise PipelineError("SYNTHESIS_TEMPLATE_AMBIGUOUS")
    original_artifact = spec["source_library"]["artifacts"]["Finite_sets_facts"]
    pinned(original_artifact["path"], original_artifact["sha256"])
    probe_target = run / "probe" / "B46YTests" / "CardProbeY.v"
    copy_source(probe, probe_target)
    opam = Path(spec["toolchain_root"])
    bridge = Path(spec["audit_bridge_root"])
    args = [str(opam / "bin/rocq"), "c", "-q", "-boot",
            "-Q", str(opam / "lib/coq/theories"), "Corelib",
            "-Q", str(opam / "lib/coq/user-contrib/Stdlib"), "Stdlib",
            "-Q", str(opam / "lib/coq/user-contrib/Ltac2"), "Ltac2"]
    for index in range(21, 32):
        args += ["-Q", str(bridge / "theories" / f"B{index}"), f"B{index}"]
    if sha(probe_target) != probe_item["sha256"]:
        raise PipelineError("PROBE_ORIGIN_DRIFT")
    args += ["-Q", str(probe_target.parent), "B46YTests", str(probe_target)]
    environment = dict(os.environ)
    environment["OCAMLPATH"] = str(Path(spec["audit_bridge_root"]) /
                                   "bridge/_build/install/default/lib")
    log = command(args, run, "synthesis-probe-" + name.rsplit(".", 1)[-1],
                  adapter["run_seconds"], env=environment)
    original = read_declaration(log, adapter["original_label"])
    proposal = read_declaration(log, adapter["proposal_label"])
    if original.canonical != name or proposal.canonical != name:
        raise PipelineError("SYNTHESIS_ORIGIN")
    record = adapter["section_binder"]
    start, end = record["offsets"]
    original_source = pinned(adapter["pinned_inputs"][-1]["path"],
                             adapter["pinned_inputs"][-1]["sha256"]).read_bytes()
    if hashlib.sha256(original_source[start:end]).hexdigest() != record["command_sha256"]:
        raise PipelineError("SYNTHESIS_SECTION_ORIGIN")
    binder = SectionBinder(record["name"], start, end,
                           record["command_sha256"], record["kind"])
    body = render_section_body(proposal.body, proposal.public_type, (binder,), original.body)
    generated = run / "synthesized" / (target["module"] + ".v")
    generated.parent.mkdir(parents=True, exist_ok=True)
    generated.write_text(template.replace("{{BODY}}", body))
    (run / f"synthesis-origin-{name.rsplit('.', 1)[-1]}.json").write_text(json.dumps({
        "method": "b46_rocq_probe", "original": name,
        "original_body_sha256": original.body.sha256,
        "proposal_body_sha256": proposal.body.sha256,
        "probe_log_sha256": sha(run / ("synthesis-probe-" + name.rsplit(".", 1)[-1] + ".log")),
        "generated_source_sha256": sha(generated),
        "direct_references": sorted({r.canonical for term in
                                     (proposal.public_type, proposal.body)
                                     for r in term.references}),
        "section_binder": record,
    }, indent=2) + "\n")
    return generated


def build_candidate_stage(spec: dict, run: Path, modules: list[str],
                          generation: int, foundation: dict | None = None) -> Path:
    """Build a clean provider generation before auditing synthesized proofs."""
    stage = run / f"candidate-stage-{generation}"
    namespace = spec["destination_namespace"]
    mapping = load_path(Path(spec["toolchain_root"]), stage, namespace,
                        spec["selected"], spec["targets"])
    for index, module in enumerate(modules):
        source = stage.joinpath(*module.split(".")).with_suffix(".v")
        if foundation is not None:
            copy_certified_component(spec, module, source, foundation)
            continue
        generate_component(spec["components"][module], source)
        command([str(Path(spec["toolchain_root"]) / "bin/rocq"), "c", "-q",
                 *mapping, str(source)], run,
                f"candidate-stage-{generation}-component-{index:02d}",
                spec["budget"]["command_seconds"])
    return stage


def audit_fresh_candidate(spec: dict, target: dict, run: Path,
                          name: str, source: Path, stage_root: Path,
                          generation: int) -> tuple[dict, object, str]:
    """Audit a fresh proof against the clean generated provider generation."""
    namespace = spec["destination_namespace"]
    stage = stage_root / namespace
    staged_source = stage / (target["module"] + ".v")
    copy_source(source, staged_source)
    opam = Path(spec["toolchain_root"])
    stdlib = opam / "lib/coq/user-contrib/Stdlib"
    mapping = load_path(opam, stage_root, namespace, spec["selected"], spec["targets"])
    short = name.rsplit(".", 1)[-1]
    command([str(opam / "bin/rocq"), "c", "-q", *mapping, str(staged_source)],
            run, f"candidate-stage-{generation}-build-{short}",
            spec["budget"]["command_seconds"])
    bridge = Path(spec["audit_bridge_root"])
    audit_mapping = [*mapping, "-Q", str(stdlib.parent / "Ltac2"), "Ltac2"]
    for index in range(21, 32):
        audit_mapping += ["-Q", str(bridge / "theories" / f"B{index}"), f"B{index}"]
    canonical = namespace + "." + target["module"] + "." + short
    audit_source = run / (f"CandidateAudit_{generation}_" + short + ".v")
    audit_source.write_text(
        "From Corelib Require Import Init.Prelude.\n"
        "From Ltac2 Require Import Ltac2 List String.\n"
        'Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".\n'
        'Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".\n'
        'Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".\n'
        f"Require {namespace}.{target['module']}.\n"
        f'Goal True. emit "candidate" constr:({canonical}) constr:({canonical}) false; exact I. Qed.\n'
        f'Goal True. dependency_graph constr:({canonical}); exact I. Qed.\n')
    environment = dict(os.environ)
    environment["OCAMLPATH"] = str(bridge / "bridge/_build/install/default/lib")
    audit_label = f"candidate-stage-{generation}-audit-{short}"
    log = command([str(opam / "bin/rocq"), "c", "-q", *audit_mapping,
                   str(audit_source)], run, audit_label,
                  spec["budget"]["command_seconds"], env=environment)
    declaration = read_declaration(log, "candidate")
    graph = read_dependency_graph(log)
    try:
        validate_candidate_graph(graph, canonical)
    except PipelineError as error:
        raise PipelineError(f"FRESH_CANDIDATE_UNSAFE:{name}:{error}") from error
    if declaration.canonical != canonical:
        raise PipelineError(f"FRESH_CANDIDATE_UNSAFE:{name}")
    original_log = pinned(target["original_audit_log"], target["original_audit_sha256"])
    if original_log.suffix == ".gz":
        import gzip
        with gzip.open(original_log, "rt") as stream:
            original_text = stream.read()
    else:
        original_text = original_log.read_text()
    original = read_declaration(original_text, target["original_audit_label"])
    if original.canonical != name:
        raise PipelineError(f"ORIGINAL_ORIGIN:{name}")
    expected = mapped_universe_tree(original.public_type.tree,
        name.rsplit(".", 1)[0], canonical.rsplit(".", 1)[0],
        target["original_universe_display"], target["candidate_universe_display"])
    if declaration.public_type.tree != expected or declaration.constraints != original.constraints:
        raise PipelineError(f"FRESH_CANDIDATE_TYPE:{name}")
    return graph, declaration, audit_label + ".log"


def mapped_universe_tree(tree, old_module: str, new_module: str,
                         display_from: str = "", display_to: str = ""):
    """Only rename the kernel's global universe binder owner for module relocation."""
    if isinstance(tree, (list, tuple)):
        if len(tree) == 4 and tree[0] == "global" and tree[1] == old_module:
            return ("global", new_module, tree[2], tree[3])
        return tuple(mapped_universe_tree(x, old_module, new_module,
                                          display_from, display_to) for x in tree)
    if isinstance(tree, str):
        if display_from and tree == display_from:
            return display_to
        old_prefix = "Type@{" + old_module.rsplit(".", 1)[-1] + "."
        if tree.startswith(old_prefix):
            return "Type@{" + new_module.rsplit(".", 1)[-1] + "." + tree[len(old_prefix):]
    return tree


def run_pipeline(spec: dict, output: Path, *, foundation_anchor: Path | None = None,
                 foundation_anchor_sha256: str | None = None) -> dict:
    validate_spec(spec)
    if output.exists():
        raise PipelineError("IMMUTABLE_RUN_EXISTS")
    pinned(spec["toolchain_lock"]["path"], spec["toolchain_lock"]["sha256"])
    for info in spec["source_library"]["artifacts"].values():
        pinned(info["path"], info["sha256"])
    opam = Path(spec["toolchain_root"])
    if not (opam / "bin/rocq").is_file() or not (opam / "bin/rocqchk").is_file():
        raise PipelineError("TOOLCHAIN_MISSING")
    version = subprocess.check_output([str(opam / "bin/rocq"), "--version"], text=True)
    if "The Rocq Prover, version 9.2" not in version:
        raise PipelineError("TOOLCHAIN_VERSION_DRIFT")
    for info in spec["audit_bridge_artifacts"]:
        pinned(info["path"], info["sha256"])
    output.mkdir(parents=True)
    foundation = None
    foundation_binding = None
    if foundation_anchor is not None:
        from .selective_foundation_verify import verify as verify_foundation
        if foundation_anchor_sha256 is None:
            raise PipelineError("FOUNDATION_ANCHOR_HASH_MISSING")
        verified = verify_foundation(foundation_anchor, foundation_anchor_sha256,
                                     output / "foundation-precheck")
        certificate = json.loads(Path(
            json.loads(foundation_anchor.read_text())["certificate"]["path"]).read_text())
        if (verified["status"] != "FOUNDATION_CERTIFIED"
                or set(certificate["modules"]) != set(spec["components"])):
            raise PipelineError("FOUNDATION_CERTIFICATION_INCOMPLETE")
        foundation = certificate
        foundation_binding = {
            "anchor_sha256": foundation_anchor_sha256,
            "certificate_sha256": verified["certificate_sha256"],
            "module_vo_sha256": verified["module_vo_sha256"],
            "precheck_result_sha256": sha(output / "foundation-precheck/result.json"),
        }
    if spec["mode"] == "fresh_synthesis":
        prepare_original_audits(spec, output)
    generated_sources = {}
    graph_evidence = {}
    if spec["mode"] == "fresh_synthesis":
        direct = {}
        for name in spec["selected"]:
            target = spec["targets"][name]
            generated_sources[name] = fresh_synthesis(spec, target, output, name)
            origin = json.loads((output / f"synthesis-origin-{name.rsplit('.', 1)[-1]}.json").read_text())
            if origin["generated_source_sha256"] != sha(generated_sources[name]):
                raise PipelineError(f"SYNTHESIS_SOURCE_DRIFT:{name}")
            direct[name] = set(origin["direct_references"])
        seed = plan(spec, direct)
        graphs, old = {}, {}
        # Every audit runs against a fresh, internally coherent provider generation.
        # A changed closure is rebuilt in a new directory, never overlaid on old .vo.
        for generation in range(1, 4):
            stage = build_candidate_stage(spec, output, seed["modules"], generation,
                                          foundation)
            graphs, old, graph_evidence = {}, {}, {}
            for name in spec["selected"]:
                typed_graph, declaration, audit_log = audit_fresh_candidate(
                    spec, spec["targets"][name], output, name,
                    generated_sources[name], stage, generation)
                graphs[name], old[name] = set(typed_graph["nodes"]), declaration
                graph_evidence[name] = {
                    "audit_log": audit_log, "audit_sha256": sha(output / audit_log),
                    "root": typed_graph["root"],
                }
            revised = plan(spec, graphs)
            if revised["modules"] == seed["modules"]:
                break
            seed = revised
        else:
            raise PipelineError("REPLAN_BUDGET")
        change = replan(spec, direct, graphs)
        change["direct_seed_modules"] = plan(spec, direct)["modules"]
        change["stage_generation"] = generation
    else:
        graphs, old = load_evidence(spec)
        change = None
    chosen = plan(spec, graphs)
    (output / "preflight.json").write_text(json.dumps({
        "input": spec, "input_sha256": hashlib.sha256(json.dumps(spec, sort_keys=True).encode()).hexdigest(),
        "base_commit": source_revision(REPO),
        "runner_sha256": sha(Path(__file__)),
        "mode": spec["mode"], "plan": chosen, "replanning": change,
        "foundation_certification": foundation_binding,
    }, indent=2) + "\n")
    namespace = spec["destination_namespace"]
    source_producers = {}
    for module in chosen["modules"]:
        item = spec["components"][module]
        destination = output.joinpath(*module.split(".")).with_suffix(".v")
        source_producers[module] = (copy_certified_component(spec, module, destination,
                                                            foundation)
                                    if foundation is not None else
                                    generate_component(item, destination))
    for name in spec["selected"]:
        target = spec["targets"][name]
        source = (generated_sources[name] if spec["mode"] == "fresh_synthesis" else
                  pinned(target["candidate_source"], target["sha256"]))
        copy_source(source, output / namespace / (target["module"] + ".v"))
        client = pinned(target["client"], target["client_sha256"]).read_text()
        old_name = target["candidate_name"]
        new_name = namespace + "." + target["module"] + "." + name.rsplit(".", 1)[-1]
        if old_name not in client:
            raise PipelineError(f"CLIENT_MAPPING:{name}")
        path = output / namespace / (target["module"] + "Client.v")
        path.write_text(client.replace(old_name, new_name).replace(
            "Require " + old_name.rsplit(".", 1)[0],
            "Require " + new_name.rsplit(".", 1)[0]))
    if len(spec["selected"]) > 1:
        combined = spec["combined_client"]
        text = pinned(combined["path"], combined["sha256"]).read_text()
        for name in spec["selected"]:
            target = spec["targets"][name]
            old_name = target["candidate_name"]
            new_name = namespace + "." + target["module"] + "." + name.rsplit(".", 1)[-1]
            if old_name not in text:
                raise PipelineError(f"COMBINED_CLIENT_MAPPING:{name}")
            text = text.replace(old_name, new_name).replace(
                old_name.rsplit(".", 1)[0], new_name.rsplit(".", 1)[0])
        (output / namespace / "CombinedClient.v").write_text(text)
    mapping = load_path(opam, output, namespace, spec["selected"], spec["targets"])
    builds = ([] if foundation is not None else
              [output.joinpath(*module.split(".")).with_suffix(".v")
               for module in chosen["modules"]])
    builds += [output / namespace / (spec["targets"][name]["module"] + ".v")
               for name in spec["selected"]]
    builds += [output / namespace / (spec["targets"][name]["module"] + "Client.v")
               for name in spec["selected"]]
    if len(spec["selected"]) > 1:
        builds.append(output / namespace / "CombinedClient.v")
    for i, source in enumerate(builds):
        command([str(opam / "bin/rocq"), "c", "-q", *mapping, str(source)],
                output, f"build-{i:02d}", spec["budget"]["command_seconds"])
    roots = [namespace + "." + spec["targets"][name]["module"] + "Client"
             for name in spec["selected"]]
    if len(spec["selected"]) > 1:
        roots.append(namespace + ".CombinedClient")
    kernel_log = command([str(opam / "bin/rocqchk"), "-o", *mapping, *roots], output,
                         "kernel", spec["budget"]["command_seconds"])
    if "Modules were successfully checked" not in kernel_log or "Axioms: <none>" not in kernel_log:
        raise PipelineError("KERNEL_OR_CONTEXT_AXIOMS")
    loaded = sorted(set(re.findall(r"^Checking library: (\S+)$", kernel_log, re.M)))
    for module in loaded:
        if module.startswith("Stdlib.Sets.") and module not in chosen["modules"]:
            raise PipelineError(f"OLD_GENERATION_LOADED:{module}")
    bridge = Path(spec["audit_bridge_root"])
    if not (bridge / "bridge/_build/install/default/lib").is_dir():
        raise PipelineError("AUDIT_BRIDGE_MISSING")
    stdlib = opam / "lib/coq/user-contrib/Stdlib"
    audit_mapping = [*mapping, "-Q", str(stdlib.parent / "Ltac2"), "Ltac2"]
    for index in range(21, 32):
        audit_mapping += ["-Q", str(bridge / "theories" / f"B{index}"), f"B{index}"]
    audit_env = dict(os.environ)
    audit_env["OCAMLPATH"] = str(bridge / "bridge/_build/install/default/lib")
    comparisons = {}
    for index, name in enumerate(spec["selected"]):
        target = spec["targets"][name]
        new_name = namespace + "." + target["module"] + "." + name.rsplit(".", 1)[-1]
        audit_source = output / f"Audit{index}.v"
        audit_source.write_text(
            "From Corelib Require Import Init.Prelude.\n"
            "From Ltac2 Require Import Ltac2 List String.\n"
            'Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".\n'
            'Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".\n'
            'Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".\n'
            f"Require {namespace}.{target['module']}.\n"
            f'Goal True. emit "actual" constr:({new_name}) constr:({new_name}) false; exact I. Qed.\n'
            f'Goal True. dependency_graph constr:({new_name}); exact I. Qed.\n')
        audit_text = command([str(opam / "bin/rocq"), "c", "-q", *audit_mapping,
                              str(audit_source)], output, f"audit-{index}",
                             spec["budget"]["command_seconds"], env=audit_env)
        actual = read_declaration(audit_text, "actual")
        graph = read_dependency_graph(audit_text)
        original_log = pinned(target["original_audit_log"], target["original_audit_sha256"])
        if original_log.suffix == ".gz":
            import gzip
            with gzip.open(original_log, "rt") as stream:
                source_text = stream.read()
        else:
            source_text = original_log.read_text()
        original = read_declaration(source_text, target["original_audit_label"])
        if original.canonical != name:
            raise PipelineError(f"ORIGINAL_DECLARATION_ORIGIN:{name}")
        old_module = target["candidate_name"].rsplit(".", 1)[0]
        new_module = new_name.rsplit(".", 1)[0]
        expected_type = mapped_universe_tree(old[name].public_type.tree, old_module, new_module)
        expected_body = mapped_universe_tree(old[name].body.tree, old_module, new_module)
        original_type = mapped_universe_tree(
            original.public_type.tree, name.rsplit(".", 1)[0], new_module,
            target["original_universe_display"], target["candidate_universe_display"])
        if (actual.canonical != new_name or actual.public_type.tree != expected_type
                or actual.public_type.tree != original_type
                or actual.body.tree != expected_body
                or actual.constraints != old[name].constraints
                or not graph["budget_complete"]
                or any(status == "assumption" for status in graph["nodes"].values())):
            raise PipelineError(f"TYPED_BODY_OR_AXIOM_MISMATCH:{name}")
        comparisons[name] = {"target": new_name, "public_type_tree_exact": True,
                             "original_public_type_tree_exact_under_explicit_universe_mapping": True,
                             "opaque_body_tree_exact": True, "universe_constraints_exact": True,
                             "term_graph_complete": True, "transitive_assumptions": [],
                             "body_sha256": actual.body.sha256}
    artifact_inventory = []
    stdlib_root = opam / "lib/coq/user-contrib/Stdlib"
    for module in loaded:
        parts = module.split(".")
        if parts[0] == "Corelib":
            path = (opam / "lib/coq/theories").joinpath(*parts[1:]).with_suffix(".vo")
        elif parts[0] == "Stdlib":
            root = output / "Stdlib" if parts[1] == "Sets" else stdlib_root
            path = root.joinpath(*parts[1:]).with_suffix(".vo")
        else:
            path = output.joinpath(*parts).with_suffix(".vo")
        if not path.is_file():
            raise PipelineError(f"LOADED_ARTIFACT_MISSING:{module}")
        origin = ("certified-foundation" if foundation is not None and module in chosen["modules"]
                  else "generated" if path.is_relative_to(output) else "pinned-toolchain")
        artifact_inventory.append({"logical": module, "path": str(path.resolve()),
                                   "sha256": sha(path), "generation": origin})
    candidate_origin = {}
    candidate_records = {}
    for name in spec["selected"]:
        target = spec["targets"][name]
        if spec["mode"] == "fresh_synthesis":
            candidate_origin[name] = json.loads((output / f"synthesis-origin-{name.rsplit('.', 1)[-1]}.json").read_text())
        else:
            candidate_origin[name] = {
                "kind": "verified_candidate_reuse", "source": target["candidate_source"],
                "source_sha256": target["sha256"], "typed_audit": target["audit_log"],
                "typed_audit_sha256": target["audit_sha256"],
            }
        candidate_records[name] = {
            "original": name,
            "method": candidate_origin[name].get("method", candidate_origin[name].get("kind")),
            "source_sha256": sha(generated_sources[name] if spec["mode"] == "fresh_synthesis"
                                 else pinned(target["candidate_source"], target["sha256"])),
            "public_type_sha256": old[name].public_type.sha256,
            "candidate_body_sha256": old[name].body.sha256,
            "universe_constraints": old[name].constraints,
            "direct_references": sorted({r.canonical for term in
                                         (old[name].public_type, old[name].body)
                                         for r in term.references}),
            "typed_check": "passed", "complete_graph_and_axiom_audit": "passed",
        }
    result = {"schema": "declassica.b63-selective-manifest.v1", "status": "RESEARCH_LOCAL",
              "mode": spec["mode"], "selected": spec["selected"], "modules": chosen["modules"],
              "source_library": spec["source_library"], "toolchain_lock": spec["toolchain_lock"],
              "foundation_certification": foundation_binding,
              "candidate_origin": candidate_origin,
              "candidate_records": candidate_records,
              "candidate_graph_evidence": graph_evidence,
              "replanning": change,
              "dependency_references": chosen["needed_references"],
              "component_source_producers": source_producers,
              "excluded": sorted(set(spec["components"]) - set(chosen["modules"])),
              "declaration_disposition": {
                  **{module: ("retained_prefix" if kind == "exact_prefix" else
                              "axiom_removed_slice" if kind == "exact_replace" else
                              "constructive_provider")
                     for module, kind in source_producers.items()},
                  **{name: "constructive_candidate" for name in spec["selected"]},
              },
              "full_public_interface_preserved": False,
              "omitted_declarations": "not_enumerated",
              "mapping": {name: namespace + "." + spec["targets"][name]["module"] + "." + name.rsplit(".", 1)[-1]
                          for name in spec["selected"]},
              "loaded_artifacts": artifact_inventory, "kernel_context_axioms": [],
              "fixed_clients": roots,
              "kernel_log_sha256": sha(output / "kernel.log"),
              "generated": {str(p.relative_to(output)): sha(p) for p in output.rglob("*.vo")},
              "type_body_comparison": comparisons,
              "acceptance_contract": "NOT_ACTIVATED"}
    (output / "manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def verify_manifest(spec: dict, run: Path) -> dict:
    """Check a research manifest against immutable files, not a formal receipt."""
    manifest = json.loads((run / "manifest.json").read_text())
    if (manifest.get("schema") != "declassica.b63-selective-manifest.v1"
            or manifest.get("status") != "RESEARCH_LOCAL"
            or manifest.get("selected") != spec["selected"]
            or manifest.get("mode") != spec["mode"]
            or manifest.get("acceptance_contract") != "NOT_ACTIVATED"):
        raise PipelineError("MANIFEST_SCOPE_MISMATCH")
    if spec["mode"] == "fresh_synthesis" and manifest.get("candidate_graph_evidence"):
        evidence = manifest["candidate_graph_evidence"]
        if set(evidence) != set(spec["selected"]):
            raise PipelineError("MANIFEST_CANDIDATE_GRAPH_SCOPE")
        graphs, audited = {}, {}
        for name, entry in evidence.items():
            short = name.rsplit(".", 1)[-1]
            expected_log = entry.get("audit_log", "")
            if not re.fullmatch(rf"candidate-stage-[1-3]-audit-{re.escape(short)}\.log", expected_log):
                raise PipelineError("MANIFEST_CANDIDATE_GRAPH_ORIGIN")
            log = run / expected_log
            if not log.is_file() or sha(log) != entry.get("audit_sha256"):
                raise PipelineError("MANIFEST_CANDIDATE_GRAPH_DRIFT")
            graph = read_dependency_graph(log.read_text())
            audited[name] = read_declaration(log.read_text(), "candidate")
            try:
                validate_candidate_graph(graph, entry.get("root"))
            except PipelineError as error:
                raise PipelineError("MANIFEST_CANDIDATE_GRAPH_UNSAFE") from error
            graphs[name] = set(graph["nodes"])
    else:
        graphs, _ = load_evidence(spec)
        audited = {}
    chosen = plan(spec, graphs)
    if (manifest.get("source_library") != spec["source_library"]
            or manifest.get("toolchain_lock") != spec["toolchain_lock"]
            or manifest.get("modules") != chosen["modules"]
            or manifest.get("dependency_references") != chosen["needed_references"]
            or manifest.get("full_public_interface_preserved") is not False
            or manifest.get("omitted_declarations") != "not_enumerated"):
        raise PipelineError("MANIFEST_DEPENDENCY_SCOPE_MISMATCH")
    for name in spec["selected"]:
        target = spec["targets"][name]
        expected = (spec["destination_namespace"] + "." + target["module"] + "."
                    + name.rsplit(".", 1)[-1])
        if manifest["mapping"].get(name) != expected:
            raise PipelineError("MANIFEST_MAPPING_MISMATCH")
        if "candidate_records" in manifest:
            record = manifest["candidate_records"].get(name)
            if (not isinstance(record, dict) or record.get("original") != name
                    or record.get("source_sha256") != manifest["candidate_origin"][name].get(
                        "generated_source_sha256",
                        manifest["candidate_origin"][name].get("source_sha256"))
                    or record.get("typed_check") != "passed"
                    or record.get("complete_graph_and_axiom_audit") != "passed"):
                raise PipelineError("MANIFEST_CANDIDATE_RECORD_DRIFT")
            if name in audited:
                declaration = audited[name]
                observed_refs = sorted({r.canonical for term in
                                        (declaration.public_type, declaration.body)
                                        for r in term.references})
                if (record.get("public_type_sha256") != declaration.public_type.sha256
                        or record.get("candidate_body_sha256") != declaration.body.sha256
                        or record.get("universe_constraints") != json.loads(json.dumps(declaration.constraints))
                        or record.get("direct_references") != observed_refs
                        or record.get("method") != manifest["candidate_origin"][name].get("method")):
                    raise PipelineError("MANIFEST_CANDIDATE_RECORD_DRIFT")
    generated = {str(p.relative_to(run)): sha(p) for p in run.rglob("*.vo")}
    if generated != manifest.get("generated"):
        raise PipelineError("GENERATED_ARTIFACT_DRIFT")
    kernel = run / "kernel.log"
    if sha(kernel) != manifest.get("kernel_log_sha256"):
        raise PipelineError("KERNEL_LOG_DRIFT")
    observed = sorted(set(re.findall(r"^Checking library: (\S+)$", kernel.read_text(), re.M)))
    declared = sorted(row["logical"] for row in manifest["loaded_artifacts"])
    if observed != declared or len(declared) != len(set(declared)):
        raise PipelineError("MANIFEST_LOAD_CLOSURE_MISMATCH")
    for row in manifest["loaded_artifacts"]:
        logical = row["logical"]
        parts = logical.split(".")
        if parts[0] == "Corelib":
            expected = Path(spec["toolchain_root"]) / "lib/coq/theories"
            expected = expected.joinpath(*parts[1:]).with_suffix(".vo")
        elif parts[0] == "Stdlib" and parts[1] != "Sets":
            expected = Path(spec["toolchain_root"]) / "lib/coq/user-contrib/Stdlib"
            expected = expected.joinpath(*parts[1:]).with_suffix(".vo")
        else:
            expected = run.joinpath(*parts).with_suffix(".vo")
        if (Path(row["path"]) != expected.resolve() or not expected.is_file()
                or sha(expected) != row["sha256"]):
            raise PipelineError(f"LOADED_ARTIFACT_DRIFT:{logical}")
    if manifest["kernel_context_axioms"] or "Axioms: <none>" not in kernel.read_text():
        raise PipelineError("CONTEXT_AXIOM_DRIFT")
    return manifest


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("spec", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--select", action="append", help="select a pinned fully qualified declaration")
    parser.add_argument("--mode", choices=("verified_candidate_reuse", "fresh_synthesis"))
    parser.add_argument("--verify", type=Path, help="verify a saved research manifest")
    args = parser.parse_args()
    spec = json.loads(args.spec.read_text())
    if args.select:
        spec["selected"] = args.select
    if args.mode:
        spec["mode"] = args.mode
    if args.verify:
        try:
            verify_manifest(spec, args.verify)
        except PipelineError as error:
            raise SystemExit(str(error))
        print("B63_MANIFEST_VERIFIED", args.verify)
        return
    output = args.output or REPO / "reports/b63/runs" / (
        datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ") + "-" + uuid.uuid4().hex[:8])
    try:
        result = run_pipeline(spec, output)
        print(output, result["status"])
    except PipelineError as error:
        if output.exists():
            (output / "failure.json").write_text(json.dumps({"error": str(error)}) + "\n")
        raise SystemExit(str(error))


if __name__ == "__main__":
    main()
