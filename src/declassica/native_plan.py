"""Generate and replay restricted native project proofs with separate load paths."""

from __future__ import annotations

from dataclasses import asdict, dataclass, replace
import json
from pathlib import Path
import shutil

from .checkpoint import atomic_json
from .graph import DependencyEdge, DependencyKind, EvidenceOrigin, LazyDependencyGraph
from .native_engine import NativeEngineError, build_engine
from .native_dependencies import (CLASSIC, assumption_paths, dependency_graph_diagnostics,
                                  bind_declaration_evidence,
                                  read_dependency_graph, reconstruction_frontier)
from .native_materialize import (MaterializationError, NativeDeclaration, ProofSpan,
                                 NATIVE_CODEC, source_declarations, match_source_inventory, qualified_name,
                                 read_declaration, replace_proofs)
from .native_subproof import unique_changed_subtree
from .native_protocol import canonical, digest, validate_binding
from .native_reconstruction import (ReconstructionError, classical_uses,
                                    classical_dependency_sites,
                                    typed_reconstruction_scopes, EXTENSIONALITY,
                                    reconstruction_routes,
                                    verify_target_dependency_origins)
from .package_probe import checked_origins
from .rocq import Toolchain
from .toolchain_lock import validate_installation


class NativePlanError(RuntimeError):
    def __init__(self, status: str, reason: str, declaration: str | None = None):
        super().__init__(reason)
        self.status = status
        self.declaration = declaration


@dataclass(frozen=True)
class PlannedProof:
    module: str
    name: str
    source: NativeDeclaration
    expected: NativeDeclaration
    span: ProofSpan | None
    disposition: str
    source_vo_sha256: str
    source_audit_sha256: str
    request_sha256: str | None = None
    route: str | None = None
    dependency_audit_sha256: str | None = None
    source_origin_sha256: str | None = None


def _hash(path: Path) -> str:
    return digest(path.read_bytes())


def _discovery_blocks(log: str) -> dict[str, list[str]]:
    """Keep Rocq's multiline checked type presentations intact."""
    blocks: dict[str, list[str]] = {}
    key = None
    value: list[str] = []
    def flush():
        if key is not None:
            blocks.setdefault(key, []).append("\n".join(value))
    for line in log.splitlines():
        if line.startswith("NATIVE_DISCOVERY_"):
            flush()
            key, _, first = line.partition(" ")
            value = [first]
        elif key is not None and line.startswith(" "):
            value.append(line)
        else:
            flush()
            key, value = None, []
    flush()
    return blocks


def _native_edges(graph: LazyDependencyGraph, declaration: NativeDeclaration) -> None:
    for kind, term in ((DependencyKind.BODY_TERM, declaration.body),
                       (DependencyKind.BODY_TYPE, declaration.body_type),
                       (DependencyKind.PUBLIC_TYPE, declaration.public_type)):
        for item in term.references:
            graph.add(DependencyEdge(declaration.canonical, item.canonical, kind,
                                     EvidenceOrigin.NATIVE_KERNEL_TERM))


_INSPECTION = '''From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2 List String.
Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit :=
  "declassica_b22.transport" "emit".
Ltac2 @ external emit_preserved : string -> constr -> unit :=
  "declassica_b22.transport" "emit_preserved".
Ltac2 @ external assumptions : constr -> (string * string * constant option) list :=
  "declassica_b22.assumptions" "assumptions".
'''
_DEPENDENCY_INSPECTION = '''Ltac2 @ external dependency_graph : constr -> unit :=
  "declassica_b22.transport" "dependency_graph".
'''


def _evidence(declaration: NativeDeclaration) -> dict:
    return {"user": declaration.user, "canonical": declaration.canonical,
            "universe_context_sha256": digest(canonical(declaration.constraints)),
            "public_type_sha256": declaration.public_type.sha256,
            "body_type_sha256": declaration.body_type.sha256, "body_sha256": declaration.body.sha256}


class NativePlan:
    def __init__(self, repository, adapter, project, baseline_project, baseline, target, work, budget,
                 *, installed_source: Path | None = None):
        self.adapter = adapter
        self.project = project
        self.baseline_project = baseline_project
        self.baseline = baseline
        self.installed_source = installed_source.resolve() if installed_source else None
        self.source_root = self.installed_source or baseline
        self.source_project = (replace(project, logical_root="Stdlib", external_load_paths=(),
                                       native_baseline_preloads=())
                               if self.installed_source else baseline_project)
        self.target = target
        self.work = work
        self.budget = budget
        self.records: dict[str, PlannedProof] = {}
        self.source_dependency_evidence: dict[str, dict] = {}
        self.module_loads: dict[str, list[str]] = {}
        self.structure_plan: dict | None = None
        self.local_region_plans: dict[str, dict] = {}
        self.target_actuals: dict[str, NativeDeclaration] = {}
        self.target_dependency_graphs: dict[str, dict] = {}
        self.local_proposals: dict[str, object] = {}
        self.target_preloads: set[str] = set()
        if (project.native_local_execution and adapter.toolchain.expected["rocq"] != "9.2.0"):
            raise NativePlanError("UNSUPPORTED", "NATIVE_LOCAL_FIXED_92_SCOPE")

        lock_path = repository / "toolchains/native-dev.lock.json"
        try:
            lock = json.loads(lock_path.read_text())
            if Toolchain.from_lock(lock_path) != adapter.toolchain:
                raise ValueError("native compiler configuration differs from the pinned lock")
            validate_installation(lock)
            self.engine = build_engine(repository, adapter.toolchain, work / "engine", budget=budget,
                                       local_solver=project.native_local_execution)
        except (ValueError, OSError, NativeEngineError) as error:
            raise NativePlanError("UNSUPPORTED", str(error)) from error
        self.engine_hashes = {
            str(path.relative_to(self.engine.root)): _hash(path)
            for path in sorted(self.engine.root.rglob("*"))
            if path.is_file() and not path.is_symlink() and path.suffix in {".v", ".vo", ".ml", ".cmxs"}
        }
        self.lock_sha256 = _hash(lock_path)
        self.toolchain_sha256 = lock["installation_sha256"]
        self.profile_sha256 = _hash(repository / "docs/baseline/references/target_profiles.json")
        self.policy_sha256 = digest(canonical({"route": "B57.DriverSynthesis.first/final/audit",
                                               "term_fuel": 18000,
                                               "quote_nodes": 120000,
                                               "quote_depth": 256,
                                               **({"local_route": "B81-T5-R.typed-project-suffix.v1"}
                                                  if project.native_local_execution else {})}))
        self.codec_sha256 = digest(canonical({
            "transport.ml": _hash(repository / "native/bridge/transport.ml"),
            "native_materialize.py": _hash(Path(__file__).with_name("native_materialize.py")),
            **({"native_local_execution.py": _hash(Path(__file__).with_name("native_local_execution.py")),
                "native_subproof.py": _hash(Path(__file__).with_name("native_subproof.py"))}
               if project.native_local_execution else {}),
        }))
        self.engine_sha256 = digest(canonical(self.engine_hashes))
        self.plugin_sha256 = digest(canonical({
            name: sha for name, sha in self.engine_hashes.items() if name.endswith(".cmxs")
        }))
        self.observer = work / "observer"
        self.observer.mkdir()
        marker = self.observer / "Enable.v"
        marker.write_text('Declare ML Module "declassica_b22.transport".\n')
        self._compile(marker, self.observer, self.target, project, "enable_ast", source_side=False)

    def _compile(self, path, cwd, root, project, label, *, source_side: bool, scan=False):
        role = self.engine.load_paths if source_side else self.engine.ltac2_path
        extra = (*project.external_load_paths, (self.observer, "NativeObserver"))
        # In a span replay, the input module is the explicit primary -Q root,
        # while baseline project dependencies are visible separately.
        primary = cwd if scan else root
        if scan:
            extra = ((root, project.logical_root), *extra)
        flags = self.adapter._load_path(primary, project.logical_root, extra)
        env = self.engine.environment()
        more = []
        if scan:
            env["DECLASSICA_NATIVE_SPAN_SOURCE"] = str(path)
            env["DECLASSICA_NATIVE_SPAN_OUTPUT"] = "native-spans.txt"
            more = [*(flag for module in project.native_baseline_preloads
                      for flag in ("-require-import", module)),
                    "-require-import", "NativeObserver.Enable"]
        cmd = [self.adapter.toolchain.bin / "rocq", "c", "-q", *flags, *role, *more, path]
        from .budget import run_command
        from .isolation import compiler_process
        argv, env = compiler_process(list(map(str, cmd)), root=cwd, env=env)
        proc = run_command(argv, budget=self.budget, env=env, cwd=cwd)
        log = proc.stdout + proc.stderr
        (cwd / f"{label}.log").write_text(log)
        atomic_json(cwd / f"{label}.command.json",
                    {"args": argv, "returncode": proc.returncode})
        if proc.returncode:
            state = "REJECTED" if label in {"proposal", "target-readback"} else "UNSUPPORTED"
            lines = log.splitlines()
            errors = [index for index, line in enumerate(lines) if line.strip().startswith("Error:")]
            if not errors:
                detail = "Rocq failed"
            else:
                index = errors[-1]
                detail = lines[index].strip()
                if detail == "Error:":
                    detail = " ".join(line.strip() for line in lines[index:index + 3] if line.strip())
            raise NativePlanError(state, f"{label}: {detail}")
        return log

    def _scan(self, file, directory):
        root = directory / "span"
        replay = root / file.relative_path
        replay.parent.mkdir(parents=True)
        baseline_source = self.baseline / file.relative_path
        data = baseline_source.read_bytes()
        if digest(data) != file.expected_sha256:
            raise NativePlanError("BLOCKED", "NATIVE_STALE_SOURCE", file.logical_module)
        replay.write_bytes(data)
        self._compile(replay, root, self.baseline, self.baseline_project, "scan",
                      source_side=True, scan=True)
        ranges = root / "native-spans.txt"
        if not ranges.is_file() or ranges.is_symlink():
            raise NativePlanError("UNSUPPORTED", "NATIVE_SPAN_EVIDENCE_MISSING", file.logical_module)
        try:
            return match_source_inventory(data, file.inventory,
                                          source_declarations(data, ranges.read_text()))
        except MaterializationError as error:
            raise NativePlanError("UNSUPPORTED", str(error), file.logical_module) from error

    def record_module_dependencies(self, dependencies):
        # Keep compiler load dependencies separate from logical references.
        self.module_loads = {str(src.relative_to(self.baseline)): [
            str(dst.relative_to(self.baseline)) if dst.is_relative_to(self.baseline) else str(dst)
            for dst in children]
            for src, children in dependencies.dependencies.items()}
        atomic_json(self.work / "module-load-dependencies.json", {
            "origin": dependencies.origin,
            "files": self.module_loads,
            "external_artifacts": list(map(str, dependencies.external_artifacts)),
        })

    def _verify_source_origin(self, module: str, source_vo: Path, directory: Path) -> None:
        """Bind the source term to the installed object and its checked closure."""
        flags = self.adapter._load_path(self.source_root, self.source_project.logical_root,
                                        self.source_project.external_load_paths)
        proc = self.adapter._run([str(self.adapter.toolchain.bin / "rocq"), "check", "-o",
                                  *flags, module], write_root=directory)
        trace = proc.stdout + proc.stderr
        (directory / "source-origin.log").write_text(trace)
        if proc.returncode or "Modules were successfully checked" not in trace:
            raise NativePlanError("BLOCKED", "NATIVE_SOURCE_VO_ORIGIN", module)
        roots = {"Corelib": self.adapter.toolchain.corelib,
                 "Stdlib": (self.source_root if self.installed_source else
                            self.source_project.external_load_paths[0][0])}
        if not self.installed_source:
            roots["source"] = self.source_root
        try:
            origins = checked_origins(trace, roots)
        except ValueError as error:
            raise NativePlanError("BLOCKED", "NATIVE_SOURCE_VO_ORIGIN", module) from error
        namespace = "Stdlib" if self.installed_source else "source"
        key = f"{namespace}/{source_vo.relative_to(self.source_root)}"
        if origins.get(key) != _hash(source_vo):
            raise NativePlanError("BLOCKED", "NATIVE_SOURCE_VO_ORIGIN", module)
        atomic_json(directory / "source-origin.json", {"module": module,
                    "artifact_key": key,
                    "source_vo": str(source_vo), "source_vo_sha256": origins[key],
                    "checked_origins": origins, "trace_sha256": digest(trace.encode())})

    def _inspect(self, directory, module, declaration, *, source_side, transparent=False,
                 include_target_graph=False):
        path = directory / ("SourceInspection.v" if source_side else "TargetInspection.v")
        dependency_import = _DEPENDENCY_INSPECTION if source_side or include_target_graph else ""
        dependency_goal = (f"Goal True. dependency_graph constr:({declaration}); exact I. Qed.\n"
                           if source_side or include_target_graph else "")
        emit_command = (f'emit_preserved "actual" constr:({declaration}); exact I. Qed.\n'
                        if transparent else
                        f'emit "actual" constr:({declaration}) constr:({declaration}) false; exact I. Qed.\n')
        path.write_text(f"{_INSPECTION}{dependency_import}\nRequire {module}.\n"
                        f'Goal True. let rows := assumptions constr:({declaration}) in\n'
                        '(\n'
                        'if List.is_empty rows then Message.print (Message.of_string "DECLASSICA_AXIOMS_EMPTY")\n'
                        'else Message.print (Message.of_string "DECLASSICA_AXIOMS_PRESENT"));\n'
                        + emit_command
                        + dependency_goal)
        return self._compile(path, directory, self.source_root if source_side else self.target,
                             self.source_project if source_side else self.project,
                             "source-inspection" if source_side else "target-readback",
                             source_side=source_side)

    def _dependency_audit(self, directory, module, original, planned):
        # Treat converted project declarations as a frontier. Assess the
        # remaining constants transitively using Rocq's assumption inspector,
        # without substituting their opaque bodies into the consumer.
        references = {ref for term in (original.public_type, original.body_type, original.body)
                      for ref in term.references}
        frontier = sorted(ref.canonical for ref in references if ref.canonical in planned)
        constants = sorted({ref.user for ref in references
                            if ref.kind == "const" and ref.canonical not in planned})
        excluded = sorted({ref.user for ref in references if
                           ref.user.rsplit(".", 1)[0] in self.project.filtered_stdlib_modules})
        path = directory / "DependencyAudit.v"
        goals = [f"Goal True. dependency_graph constr:({original.user}); exact I. Qed.\n"]
        for name in constants:
            goals.append(
                f'Goal True. let rows := assumptions constr:({qualified_name(name)}) in '
                f'List.iter (fun (kind, dep, _) => Message.print (Message.of_string '
                f'(String.concat " " ["DECLASSICA_DEPENDENCY"; "{name}"; kind; dep]))) rows; '
                'exact I. Qed.\n'
            )
        path.write_text(f"{_INSPECTION}{_DEPENDENCY_INSPECTION}\nRequire {module}.\n" + "".join(goals))
        problem = None
        try:
            log = self._compile(path, directory, self.source_root, self.source_project,
                                "dependency-audit", source_side=True)
        except NativePlanError as error:
            problem = str(error)
            log = (directory / "dependency-audit.log").read_text()
        items = [line.split(" ", 3)[1:] for line in log.splitlines()
                 if line.startswith("DECLASSICA_DEPENDENCY ")]
        try:
            graph = read_dependency_graph(log)
            remaining_classical_paths = assumption_paths(graph, {CLASSIC}, stop=frontier)
        except ValueError as error:
            graph = None
            remaining_classical_paths = []
            problem = problem or str(error)
        discovery = None
        source_guided_scopes = None
        typed_probes = []
        if graph is not None:
            try:
                source_guided_scopes = typed_reconstruction_scopes(
                    original, graph, {name for name in (CLASSIC, EXTENSIONALITY)
                                      if name in graph["nodes"]})
            except ReconstructionError as error:
                source_guided_scopes = {"status": str(error), "complete": False}
            try:
                discovery = classical_dependency_sites(original, graph)
                for number, reference in enumerate(sorted({row["reference"]
                                                            for row in discovery["sites"]})):
                    site_dir = directory / "typed-sites" / f"reference-{number}"
                    site_dir.mkdir(parents=True, exist_ok=True)
                    probe = site_dir / "TypedSite.v"
                    probe.write_text(
                        f"{_INSPECTION}\nRequire {module}.\n"
                        "From B31 Require Import Discovery.\n"
                        "Goal True. Discovery.Discovery.inspect "
                        f"constr:({original.canonical}) [constr:({reference})] 18000; "
                        "exact I. Qed.\n")
                    site_log = self._compile(probe, site_dir, self.source_root,
                                             self.source_project, "typed-site",
                                             source_side=True)
                    counts = [line.removeprefix("NATIVE_DISCOVERY_COUNT ")
                              for line in site_log.splitlines()
                              if line.startswith("NATIVE_DISCOVERY_COUNT ")]
                    expected = sum(row["reference"] == reference
                                   for row in discovery["sites"])
                    if len(counts) != 1 or counts[0] != str(expected):
                        raise NativePlanError("UNSUPPORTED", "NATIVE_TYPED_SITE_COUNT", reference)
                    blocks = _discovery_blocks(site_log)
                    if (len(blocks.get("NATIVE_DISCOVERY_SITE", ())) != expected
                            or len(blocks.get("NATIVE_DISCOVERY_REFERENCE_TYPE", ())) != expected
                            or len(blocks.get("NATIVE_DISCOVERY_TYPED_TELESCOPE", ())) != expected):
                        raise NativePlanError("UNSUPPORTED", "NATIVE_TYPED_SITE_EVIDENCE", reference)
                    typed_probes.append({"reference": reference,
                                         "occurrences": expected,
                                         "log_sha256": digest(site_log.encode()),
                                         "kernel_report": blocks,
                                         "individual_type_binding": expected == 1})
                    if expected == 1:
                        site = next(row for row in discovery["sites"]
                                    if row["reference"] == reference)
                        site["kernel_typed_telescope"] = blocks["NATIVE_DISCOVERY_TYPED_TELESCOPE"][0]
                        site["kernel_reference_type"] = blocks["NATIVE_DISCOVERY_REFERENCE_TYPE"][0]
                        site["kernel_application_type"] = (
                            blocks["NATIVE_DISCOVERY_APPLICATION_TYPE"][0]
                            if len(blocks.get("NATIVE_DISCOVERY_APPLICATION_TYPE", ())) == 1
                            else None)
                        site["typed_obligation_status"] = "KERNEL_CHECKED_DISCOVERY"
            except (ReconstructionError, NativePlanError) as error:
                problem = problem or str(error)
        try:
            reconstruction = reconstruction_frontier(original, graph, items)
        except ValueError as error:
            problem = problem or str(error)
            reconstruction = reconstruction_frontier(original, None, items)
        reconstruction["typed_sites"] = discovery["sites"] if discovery else []
        report = {"converted_frontier": frontier, "inspected_constants": constants,
                  "excluded_modules_references": excluded, "transitive_assumptions": items,
                  "declaration_graph": graph, "remaining_classical_paths": remaining_classical_paths,
                  "graph_diagnostics": dependency_graph_diagnostics(graph) if graph else None,
                  "classical_dependency_sites": discovery,
                  "source_guided_scopes": source_guided_scopes,
                  "typed_site_probes": typed_probes,
                  "reconstruction_frontier": reconstruction,
                  "typed_classical_uses": classical_uses(original),
                  "reconstruction_routes": reconstruction_routes(reconstruction, {}),
                  "audit_error": problem, "log_sha256": digest(log.encode())}
        evidence = directory / "dependency-audit.json"
        atomic_json(evidence, report)
        viable = bool(frontier) and not (excluded or items or problem or remaining_classical_paths)
        return viable, _hash(evidence)

    def _guided_references(self, original, graph):
        """Pass only complete, body-quoted first hops to the typed region route."""
        forbidden = {name for name in (CLASSIC, EXTENSIONALITY)
                     if name in graph.get("nodes", {})}
        if not forbidden:
            return ()
        try:
            scopes = typed_reconstruction_scopes(original, graph, forbidden)
        except ReconstructionError:
            return ()
        if not scopes["complete"]:
            return ()
        paths = assumption_paths(graph, forbidden)
        direct = {path[0][2] for path in paths
                  if path and path[0][0] == "body_term"
                  and path[0][1] == original.canonical}
        quoted = {ref.canonical for ref in original.body.references if ref.kind == "const"}
        if not direct <= quoted:
            raise NativePlanError("UNSUPPORTED", "NATIVE_GUIDED_FIRST_HOP_MISMATCH",
                                  original.canonical)
        return tuple(sorted(direct))

    def _propose(self, directory, module, declaration, original, span,
                 source_vo_sha256, guided_references=()):
        self.budget.consume_candidate(declaration)
        dependencies = sorted({ref.canonical for term in (original.public_type, original.body_type,
                                                           original.body) for ref in term.references})
        binding = {
            "strategy": "native-typed",
            "declaration_id": {"user": original.user, "canonical": original.canonical,
                               "kind": "opaque_prop_qed"},
            "source_generation": digest(canonical({"activation": _hash(self.project.activation_path),
                                                   "source_vo": source_vo_sha256,
                                                   "source": span.source_sha256})),
            "target_prefix_generation": digest(canonical({
                name: {"body": proof.expected.body.sha256, "type": proof.expected.public_type.sha256}
                for name, proof in self.records.items()
            })),
            "source_vo_sha256": source_vo_sha256,
            "source_file_sha256": span.source_sha256,
            "source_body_sha256": original.body.sha256,
            "source_type_sha256": original.public_type.sha256,
            "universe_context_sha256": digest(canonical(original.constraints)),
            "public_interface_sha256": digest(canonical({
                "type": original.public_type.sha256, "span": asdict(span),
            })),
            "contract_sha256": _hash(self.project.contract_path),
            "profile_sha256": self.profile_sha256,
            "load_path_sha256": digest(canonical(self.adapter._load_path(
                self.source_root, self.source_project.logical_root,
                self.source_project.external_load_paths))),
            "dependencies_sha256": digest(canonical(dependencies)),
            "toolchain_sha256": self.toolchain_sha256,
            "native_engine_sha256": self.engine_sha256,
            "native_plugin_sha256": self.plugin_sha256,
            "codec_sha256": self.codec_sha256,
            "route_policy_sha256": self.policy_sha256,
            "budget_sha256": digest(canonical({
                "run_seconds": self.budget.run_seconds, "command_seconds": self.budget.command_seconds,
                "candidate_attempts": self.budget.candidate_attempts,
            })),
        }
        request = validate_binding(binding)
        atomic_json(directory / "request.json", {"binding": binding, "sha256": request})
        references = "[" + "; ".join(
            f"constr:({qualified_name(name)})" for name in guided_references) + "]"
        path = directory / "Proposal.v"
        path.write_text(f"{_INSPECTION}\nRequire {module}.\nFrom B57 Require Import DriverSynthesis.\n"
                        f"Definition first_stage : ltac:(let T := type of {declaration} in exact T).\n"
                        "Proof. let term := DriverSynthesis.DriverSynthesis.first "
                        f"constr:({declaration}) {references} 18000 in exact $term. Qed.\n"
                        f"Definition proposed_proof : ltac:(let T := type of {declaration} in exact T).\n"
                        "Proof. let term := DriverSynthesis.DriverSynthesis.final "
                        f"constr:({declaration}) constr:(first_stage) {references} 18000 in exact $term. Qed.\n"
                        "Goal True. DriverSynthesis.DriverSynthesis.audit "
                        f'constr:({declaration}) constr:(first_stage) constr:(proposed_proof) {references} 18000;\n'
                        f'emit "{request}" constr:({declaration}) constr:(proposed_proof) true; exact I. Qed.\n')
        log = self._compile(path, directory, self.source_root, self.source_project,
                            "proposal", source_side=True)
        candidate = read_declaration(log, request)
        if (candidate.canonical != original.canonical or candidate.user != original.user
                or candidate.public_type.tree != original.public_type.tree
                or candidate.constraints != original.constraints):
            raise NativePlanError("REJECTED", "NATIVE_PROPOSAL_IDENTITY_OR_INTERFACE", declaration)
        prefix = "DECLASSICA_NATIVE_ROUTE "
        routes = [line[len(prefix):] for line in log.splitlines() if line.startswith(prefix)]
        if len(routes) != 1 or routes[0] not in {
            "Image", "Literal", "Motive", "Bridge", "Dependent", "Equality", "Mixed", "StableCase",
            "SourceGuided", "GoalDirectedSource",
        }:
            raise NativePlanError("REJECTED", "NATIVE_PROPOSAL_ROUTE_EVIDENCE", declaration)
        return candidate, digest(log.encode()), request, routes[0]

    def _propose_local(self, directory, module, declaration, original, span, source, ast_log):
        """Try the bounded typed local route before whole-proof reconstruction."""
        from .native_local_execution import LocalExecutionError, execute_local
        try:
            proposal = execute_local(self.engine, source, module, declaration, original,
                                     span, ast_log, directory / "local-execution", self.budget,
                                     project_root=(self.baseline if self.installed_source is None else None),
                                     logical_root=self.project.logical_root,
                                     stdlib_root=self.project.external_load_paths[0][0])
        except LocalExecutionError as error:
            raise NativePlanError("UNSUPPORTED", str(error), declaration) from error
        if proposal is None:
            atomic_json(directory / "local-route.json", {"status": "NO_TYPED_LOCAL_CANDIDATE"})
            return None
        self.target_preloads.update(proposal.added_modules)
        atomic_json(directory / "local-route.json", {
            "status": "TYPED_LOCAL_PROPOSED", "start": proposal.start, "end": proposal.end,
            "goal_sha256": proposal.goal_sha256,
            "local_term_sha256": proposal.local_term_sha256,
            "expected_body_sha256": proposal.expected.body.sha256,
            "added_modules": proposal.added_modules,
            "selection": asdict(proposal.selection),
        })
        return proposal

    def materialize(self, file_order):
        if {item.source.resolve() for item in self.project.files} & {
            (self.target / item.relative_path).resolve() for item in self.project.files
        }:
            raise NativePlanError("BLOCKED", "NATIVE_TARGET_OVERLAPS_SOURCE")
        graph = LazyDependencyGraph()
        planned = set()
        attempts = {}
        converted = 0
        names = {qualified_name(decl.id.qualified)
                 for file in self.project.files for decl in file.inventory.declarations}
        for index, file in enumerate(file_order):
            item_dir = self.work / f"module-{index}"
            item_dir.mkdir()
            module = qualified_name(file.logical_module)
            spans = self._scan(file, item_dir)
            if spans.keys() != {".".join((*decl.module_path, decl.id.name))
                                for decl in file.inventory.declarations}:
                raise NativePlanError("UNSUPPORTED", "NATIVE_AST_INVENTORY_MISMATCH", module)
            source_vo = (self.installed_source / Path(*file.logical_module.split(".")[1:]).with_suffix(".vo")
                         if self.installed_source else self.baseline / file.relative_path.with_suffix(".vo"))
            if not source_vo.is_file() or source_vo.is_symlink():
                raise NativePlanError("BLOCKED", "NATIVE_SOURCE_VO_ORIGIN", module)
            self._verify_source_origin(module, source_vo, item_dir)
            source_origin_sha256 = _hash(item_dir / "source-origin.json")
            source_origin = json.loads((item_dir / "source-origin.json").read_text())
            updates = []
            local_updates = []
            for ordinal, decl in enumerate(file.inventory.declarations):
                name = qualified_name(decl.id.qualified)
                span_key = ".".join((*decl.module_path, decl.id.name))
                proof_work = item_dir / f"proof-{ordinal}"
                proof_work.mkdir()
                before_log = self._inspect(proof_work, module, name, source_side=True,
                                           transparent=spans[span_key] is None)
                original = read_declaration(before_log, "actual")
                if original.canonical != name or original.user != name:
                    raise NativePlanError("UNSUPPORTED", "NATIVE_SOURCE_IDENTITY", name)
                source_graph = None
                try:
                    source_graph = read_dependency_graph(before_log)
                    bound = bind_declaration_evidence(
                        original, source_graph, artifact=source_vo,
                        artifact_key=source_origin["artifact_key"],
                        checked_origins=source_origin["checked_origins"],
                        generation=source_origin_sha256,
                        module_loads=self.module_loads.get(str(file.relative_path), []),
                        basis_axioms=set(self.project.contract.get("native_ambient_axioms", ())),
                        expected_root_status="transparent" if spans[span_key] is None else "opaque")
                except ValueError as error:
                    atomic_json(proof_work / "source-graph-diagnostics.json",
                                dependency_graph_diagnostics(source_graph)
                                if source_graph is not None else {"readback_error": str(error)})
                    raise NativePlanError("UNSUPPORTED", str(error), name) from error
                self.source_dependency_evidence[name] = bound
                if self.project.native_local_planning and spans[span_key] is not None:
                    from .native_local_regions import plan_local_regions
                    forbidden = {identity for identity, status in source_graph["nodes"].items()
                                 if status == "assumption"}
                    if forbidden:
                        local_plan = plan_local_regions(
                            (self.baseline / file.relative_path).read_bytes(), spans[span_key],
                            (item_dir / "span/native-spans.txt").read_text(), original,
                            source_graph, forbidden)
                        self.local_region_plans[name] = local_plan
                        atomic_json(proof_work / "local-region-plan.json", local_plan)
                _native_edges(graph, original)
                local_deps = {edge.target for edge in graph.edges() if edge.source == name
                              and edge.target in names}
                if local_deps - self.records.keys():
                    raise NativePlanError("BLOCKED", "NATIVE_UNBUILT_DECLARATION_DEPENDENCY", name)
                span = spans.get(span_key)
                evidence = digest(before_log.encode())
                request = None
                route = None
                audit_sha = None
                source_vo_sha256 = _hash(source_vo)
                if "DECLASSICA_AXIOMS_EMPTY" in before_log.splitlines():
                    candidate, disposition = original, "PRESERVED"
                elif "DECLASSICA_AXIOMS_PRESENT" not in before_log.splitlines():
                    raise NativePlanError("UNSUPPORTED", "NATIVE_ASSUMPTION_REPORT_MISSING", name)
                else:
                    rebound = False
                    if local_deps & planned:
                        rebound, audit_sha = self._dependency_audit(proof_work, module, original, planned)
                    if rebound:
                        self.records[name] = PlannedProof(module, name, original, original, span,
                                                          "REBOUND", source_vo_sha256, evidence,
                                                          dependency_audit_sha256=audit_sha,
                                                          source_origin_sha256=source_origin_sha256)
                        planned.add(name)
                        continue
                    if span is None:
                        raise NativePlanError("UNSUPPORTED", "NATIVE_SOURCE_PROOF_SPAN", name)
                    local = None
                    if self.project.native_local_execution:
                        fixed_source = (self.source_root / Path(*module.split(".")[1:]).with_suffix(".v")
                                        if self.installed_source else self.baseline / file.relative_path)
                        local = self._propose_local(
                            proof_work, module, name, original, span, fixed_source.read_bytes(),
                            (item_dir / "span/native-spans.txt").read_text())
                    if local is not None:
                        candidate, route = local.expected, "LocalTypedSource"
                        evidence, request = _hash(proof_work / "local-route.json"), None
                        self.local_proposals[name] = local
                        local_updates.append(local)
                    else:
                        try:
                            candidate, evidence, request, route = self._propose(
                                proof_work, module, name, original, span, source_vo_sha256,
                                self._guided_references(original, source_graph))
                        except NativePlanError:
                            if audit_sha is None:
                                self._dependency_audit(proof_work, module, original, planned)
                            raise
                    if _hash(source_vo) != source_vo_sha256:
                        raise NativePlanError("BLOCKED", "NATIVE_STALE_SOURCE_VO", name)
                    disposition = "CONVERTED"
                    for term in (candidate.public_type, candidate.body_type, candidate.body):
                        for reference in term.references:
                            module_name = reference.user.rsplit(".", 1)[0]
                            if (reference.canonical == name
                                or reference.user.split(".")[0] in {
                                    *(f"B{i}" for i in range(21, 32)), "B75", "B81", "NativeObserver",
                                }
                                or module_name in self.project.filtered_stdlib_modules):
                                raise NativePlanError("BLOCKED", "NATIVE_UNRESOLVED_OR_FORBIDDEN_REFERENCE", name)
                    if local is None:
                        updates.append((span, candidate.body, candidate.public_type, original.body))
                    converted += 1
                    attempts.setdefault(module, []).append(
                        {"candidate_id": route if local is not None else "native-typed",
                         "status": "PROPOSED", "declaration": name})
                if disposition != "PRESERVED":
                    planned.add(name)
                self.records[name] = PlannedProof(module, name, original, candidate, span,
                                                  disposition, source_vo_sha256, evidence,
                                                  request, route, audit_sha, source_origin_sha256)
            target = self.target / file.relative_path
            target.parent.mkdir(parents=True, exist_ok=True)
            original_source = (self.baseline / file.relative_path).read_bytes()
            if local_updates:
                from .native_local_execution import merge_replays
                target.write_bytes(merge_replays(original_source, updates, local_updates))
            else:
                target.write_bytes(replace_proofs(original_source, updates))
        if self.project.native_structure_plan:
            from .native_structure_plan import regeneration_plan
            try:
                self.structure_plan = regeneration_plan(
                    self.project.files, self.module_loads, self.records, self.baseline)
            except ValueError as error:
                raise NativePlanError("BLOCKED", str(error)) from error
            atomic_json(self.work / "structure-regeneration-plan.json", self.structure_plan)
        return tuple(self.target / file.relative_path for file in self.project.files), converted, attempts

    def certify(self, work, staging):
        """Requote actual Qed bodies in a process whose project paths are target-only."""
        target_graph = LazyDependencyGraph()
        source_graph = LazyDependencyGraph()
        proof_dir = work / "readback"
        proof_dir.mkdir()
        files = {file.logical_module: self.target / file.relative_path.with_suffix(".vo")
                 for file in self.project.files}
        ledger = {}
        for index, (name, record) in enumerate(self.records.items()):
            directory = proof_dir / f"proof-{index}"
            directory.mkdir()
            log = self._inspect(directory, record.module, name, source_side=False,
                                transparent=record.span is None,
                                include_target_graph=self.project.native_lemma_index)
            actual = read_declaration(log, "actual")
            if ("DECLASSICA_AXIOMS_EMPTY" not in log.splitlines()
                    or actual.canonical != name or actual.user != name
                    or actual.constraints != record.expected.constraints
                    or actual.public_type.tree != record.source.public_type.tree
                    or actual.body_type.tree != record.expected.body_type.tree
                    or actual.body.tree != record.expected.body.tree):
                raise NativePlanError("REJECTED", "NATIVE_ACTUAL_READBACK_OR_ASSUMPTIONS", name)
            if name in self.local_proposals:
                try:
                    changed_path = unique_changed_subtree(record.source.body.tree,
                                                           actual.body.tree)
                except MaterializationError as error:
                    raise NativePlanError("REJECTED", str(error), name) from error
            else:
                changed_path = None
            if self.project.native_lemma_index:
                self.target_actuals[name] = actual
                try:
                    self.target_dependency_graphs[name] = read_dependency_graph(log)
                except ValueError as error:
                    raise NativePlanError("REJECTED", "NATIVE_TARGET_DEPENDENCY_GRAPH", name) from error
            _native_edges(target_graph, actual)
            _native_edges(source_graph, record.source)
            ledger[name] = {
                "disposition": record.disposition, "source": _evidence(record.source),
                "route": record.route,
                "expected": _evidence(record.expected), "actual": _evidence(actual),
                "span": asdict(record.span) if record.span else None,
                "source_vo_sha256": record.source_vo_sha256,
                "target_vo_sha256": _hash(files[record.module]),
                "target_artifact_key": "target/theories/" + str(files[record.module].relative_to(self.target)),
                "source_audit_sha256": record.source_audit_sha256,
                "source_origin_sha256": record.source_origin_sha256,
                "dependency_audit_sha256": record.dependency_audit_sha256,
                "request_sha256": record.request_sha256,
                "readback_sha256": digest(log.encode()),
                **({"local_changed_subtree_path": changed_path,
                    "local_source_region": [self.local_proposals[name].start,
                                            self.local_proposals[name].end]}
                   if changed_path is not None else {}),
            }
        for name, row in ledger.items():
            row["target_dependency_vo_sha256"] = {
                edge.target: ledger[edge.target]["target_vo_sha256"]
                for edge in target_graph.edges() if edge.source == name and edge.target in ledger
            }
        report = {
            "schema": "declassica.native-readback.v1", "codec": NATIVE_CODEC,
            "route_policy": "B57.DriverSynthesis", "lock_sha256": self.lock_sha256,
            "toolchain_sha256": self.toolchain_sha256, "engine_sha256": self.engine_hashes,
            "profile_sha256": self.profile_sha256, "codec_sha256": self.codec_sha256,
            "route_policy_sha256": self.policy_sha256,
            "declarations": ledger, "source_edges": [asdict(edge) for edge in source_graph.edges()],
            "target_edges": [asdict(edge) for edge in target_graph.edges()],
            "source_dependency_evidence": self.source_dependency_evidence,
            "module_load_dependencies_sha256": _hash(self.work / "module-load-dependencies.json"),
            **({"structure_regeneration_plan": self.structure_plan}
               if self.structure_plan is not None else {}),
            **({"local_region_plans": self.local_region_plans}
               if self.project.native_local_planning else {}),
            **({"local_route_scope": "existing contract gates only; no new acceptance scope"}
               if self.local_proposals else {}),
            **({"local_target_preloads": sorted(self.target_preloads)}
               if self.local_proposals else {}),
        }
        atomic_json(staging / "native-readback.json", report)
        return {"path": "native-readback.json", "sha256": _hash(staging / "native-readback.json"),
                "declarations": len(ledger),
                "summary": {status: sum(row["disposition"] == status for row in ledger.values())
                            for status in ("CONVERTED", "PRESERVED", "REBOUND")}}

    def check_closure(self, staging, client_root):
        external = self.project.external_load_paths
        clients = tuple(dict.fromkeys((client_root, client.logical_root)
                                       for client in self.project.clients))
        flags = self.adapter._load_path(self.target, self.project.logical_root, (*external, *clients))
        modules = [*(item.logical_module for item in self.project.files),
                   *(item.logical_module for item in self.project.clients)]
        proc = self.adapter._run([str(self.adapter.toolchain.bin / "rocq"), "check", "-o",
                                  *flags, *modules], write_root=staging)
        trace = proc.stdout + proc.stderr
        (self.work / "target-kernel.log").write_text(trace)
        if proc.returncode or "Modules were successfully checked" not in trace:
            raise NativePlanError("REJECTED", "NATIVE_TARGET_KERNEL")
        origins = checked_origins(trace, {"target": staging, "Corelib": self.adapter.toolchain.corelib,
                                          "Stdlib": external[0][0]})
        try:
            readback = json.loads((staging / "native-readback.json").read_text())
            verify_target_dependency_origins(readback["declarations"],
                                             readback["target_edges"], origins)
        except (ValueError, KeyError) as error:
            raise NativePlanError("REJECTED", "NATIVE_TARGET_DEPENDENCY_ORIGIN") from error
        if self.project.native_lemma_index:
            from .native_lemma_index import build_index, find
            from .native_lemma_application import application_source, verify_application
            try:
                index = build_index(self.target_actuals, self.target_dependency_graphs,
                                    readback["declarations"], origins)
                index["downstream_discovery"] = {
                    name: find(index, actual, loaded_origins=origins,
                               generation_content_sha256=index["generation_content_sha256"])
                    for name, actual in self.target_actuals.items()
                    if readback["declarations"][name]["disposition"] == "REBOUND"}
            except (ValueError, KeyError) as error:
                raise NativePlanError("REJECTED", "NATIVE_LEMMA_INDEX_ORIGIN") from error
            trials = {}
            for number, (name, candidates) in enumerate(index["downstream_discovery"].items()):
                if not candidates:
                    trials[name] = {"status": "NO_INDEX_CANDIDATE"}
                    continue
                candidate = candidates[0]
                directory = self.work / "lemma-applications" / f"item-{number}"
                directory.mkdir(parents=True)
                source = directory / "IndexedApplication.v"
                try:
                    source.write_text(application_source(name, candidate))
                    trial_project = replace(self.project, external_load_paths=(
                        *self.project.external_load_paths, (directory, "B81IndexTrial")))
                    log = self._compile(source, directory, self.target, trial_project,
                                        "indexed-application", source_side=False)
                    verified = verify_application(log, self.target_actuals[name], candidate)
                    flags = self.adapter._load_path(
                        self.target, self.project.logical_root,
                        (*self.project.external_load_paths, (directory, "B81IndexTrial")))
                    checked = self.engine.run(
                        [self.adapter.toolchain.bin / "rocq", "check", "-o", *flags,
                         *self.engine.ltac2_path, "B81IndexTrial.IndexedApplication"],
                        budget=self.budget, work=directory, label="indexed-kernel")
                    trace = checked.stdout + checked.stderr
                    if checked.returncode or "Modules were successfully checked" not in trace:
                        raise ValueError("NATIVE_INDEX_APPLICATION_KERNEL")
                    roots = {"target": staging, "Corelib": self.adapter.toolchain.corelib,
                             "Ltac2": self.adapter.toolchain.prefix / "lib/coq/user-contrib/Ltac2",
                             "application": directory,
                             **{logical: path for path, logical in self.project.external_load_paths}}
                    application_origins = checked_origins(trace, roots)
                    row = next(row for row in index["entries"] if row["name"] == candidate)
                    if application_origins.get(row["artifact_key"]) != row["artifact_sha256"]:
                        raise ValueError("NATIVE_INDEX_APPLICATION_ORIGIN")
                    trials[name] = {"status": "TYPED_APPLICATION_CHECKED", "candidate": candidate,
                                    "source_sha256": _hash(source), "vo_sha256": _hash(source.with_suffix(".vo")),
                                    "compile_log_sha256": _hash(directory / "indexed-application.log"),
                                    "kernel_log_sha256": _hash(directory / "indexed-kernel.log"),
                                    **verified}
                except (NativePlanError, ValueError, KeyError, OSError, StopIteration) as error:
                    trials[name] = {"status": "APPLICATION_UNVERIFIED", "candidate": candidate,
                                    "reason": str(error)}
            index["application_trials"] = trials
            atomic_json(staging / "native-lemma-index.json", index)
        required = {*(f"target/theories/{file.relative_path.with_suffix('.vo')}"
                      for file in self.project.files),
                    *(f"target/client/{client.source.with_suffix('.vo').name}"
                      for client in self.project.clients)}
        if not required <= origins.keys():
            raise NativePlanError("REJECTED", "NATIVE_TARGET_CLOSURE_ARTIFACTS")
        if trace.count("CONTEXT SUMMARY") != 1:
            raise NativePlanError("REJECTED", "NATIVE_KERNEL_SUMMARY")
        summary = {}
        current = None
        for line in trace.split("CONTEXT SUMMARY", 1)[1].splitlines():
            if line.startswith("* "):
                key, separator, value = line[2:].partition(":")
                if not separator or (key != "Theory" and key in summary):
                    raise NativePlanError("REJECTED", "NATIVE_KERNEL_SUMMARY")
                summary.setdefault(key, []).append(value.strip())
                current = key
            elif line.startswith("    ") and line.strip() and current is not None:
                summary[current].append(line.strip())
        unsafe_labels = ("Constants/Inductives relying on type-in-type",
                         "Constants/Inductives relying on unsafe (co)fixpoints",
                         "Inductives whose positivity is assumed")
        expected_labels = {"Theory", "Axioms", *unsafe_labels}
        if self.adapter.toolchain.expected["rocq"] == "9.3.0":
            expected_labels.add("Inductives relying on indices not mattering")
        if summary.keys() != expected_labels:
            raise NativePlanError("REJECTED", "NATIVE_KERNEL_SUMMARY")
        for label in unsafe_labels:
            if summary.get(label) != ["<none>"]:
                raise NativePlanError("REJECTED", "NATIVE_UNSAFE_KERNEL_SUMMARY")
        if set(summary.get("Theory", ())) != {"Set is predicative", "Rewrite rules are not allowed"}:
            raise NativePlanError("REJECTED", "NATIVE_TARGET_THEORY")

        for label, policy in (("Axioms", "native_ambient_axioms"),
                              ("Inductives relying on indices not mattering", "native_pinned_index_policy")):
            observed = set(summary.get(label, ())) - {"", "<none>"}
            allowed = set(self.project.contract.get(policy, ()))
            if (not observed <= allowed
                    or any(not name.startswith(("Corelib.", "Stdlib.")) for name in allowed)):
                raise NativePlanError("REJECTED", f"NATIVE_KERNEL_BASIS_{policy.upper()}")

        for client in self.project.clients:
            # Recheck the fixed client's exported statements as well. The kernel
            # summary may include pinned declarations that the client never uses.
            from .inventory import inventory_source
            staged_client = client_root / client.source.name
            if _hash(staged_client) != client.expected_sha256:
                raise NativePlanError("BLOCKED", "NATIVE_STALE_CLIENT_SOURCE", client.logical_module)
            declarations = inventory_source(staged_client, client.logical_module).declarations
            commands = [f"Require {qualified_name(client.logical_module)}."]
            commands.extend(f"Print Assumptions {qualified_name(item.id.qualified)}."
                            for item in declarations)
            audit = self.adapter.query(client_root, client.logical_root, "\n".join(commands) + "\n",
                                       extra_load_paths=((self.target, self.project.logical_root), *external))
            if (not declarations or audit.returncode
                    or audit.stdout.count("Closed under the global context") != len(declarations)):
                raise NativePlanError("REJECTED", "NATIVE_CLIENT_ASSUMPTIONS")
            (self.work / f"client-{client.logical_module}.assumptions.log").write_text(audit.stdout)

        atomic_json(staging / "native-closure.json",
                    {"summary": summary, "actual_artifacts": origins, "trace_sha256": digest(trace.encode())})
        return proc, origins
