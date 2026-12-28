from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import tempfile
from dataclasses import dataclass, replace
from pathlib import Path

from .auto import (
    DEFAULT_RULES,
    AutoTransformer,
    constructive_reproof_rules,
    internal_specialization_rule,
)
from .budget import BudgetFailure, CandidateBudgetExceeded, RunBudget, RunCancelled
from .checkpoint import Checkpoint, atomic_json, read_snapshot, verified_parent
from .inventory import SourceInventory, inventory_source
from .incremental import ModuleReuse
from .finalizer import GenerationManifest, _digest, atomic_publish, validate_audits
from .outcome import EvidenceConflict, OutcomeScope, StopController
from .proposals import r5_proposal
from .rocq import RocqCliAdapter
from .rules import RuleRejected, eliminate_fin_rel_dec_eqdep
from .run import EventJournal, RunWorkspace
from .transform import TransformationError, eliminate_redundant_em


class ProjectContractError(ValueError):
    pass


class ProjectPipelineError(RuntimeError):
    pass


class AutoSearchExhausted(ProjectPipelineError):
    pass


class WorkerFailure(ProjectPipelineError):
    pass


_PROOF_REJECTION = re.compile(
    r"Error:\s*(?:No such assumption\b|Tactic failure\b|"
    r"Attempt to save an incomplete proof\b|Cannot solve this goal\b)"
)


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


@dataclass(frozen=True)
class ProjectFile:
    relative_path: Path
    logical_module: str
    source: Path
    expected_sha256: str
    inventory: SourceInventory
    transformation: str | None = None


@dataclass(frozen=True)
class ProjectClient:
    source: Path
    expected_sha256: str
    logical_module: str
    logical_root: str


@dataclass(frozen=True)
class Project:
    case_id: str
    logical_root: str
    source_root: Path
    files: tuple[ProjectFile, ...]
    clients: tuple[ProjectClient, ...]
    activation_path: Path
    contract_path: Path
    contract: dict[str, object]
    profile: str
    baseline_uses_ambient_stdlib: bool
    classical_audit_declarations: tuple[str, ...]
    external_load_paths: tuple[tuple[Path, str], ...]
    filtered_stdlib_modules: tuple[str, ...]
    native_baseline_preloads: tuple[str, ...] = ()
    native_fixed_stdlib_overlay: bool = False
    native_structure_plan: bool = False
    native_local_planning: bool = False
    native_lemma_index: bool = False
    native_local_execution: bool = False
    native_target_preloads: tuple[str, ...] = ()

    @property
    def client(self) -> Path:
        """Compatibility accessor for pre-M3 single-client callers."""
        return self.clients[0].source

    @property
    def source_classical_axiom_declarations(self) -> tuple[str, ...]:
        return tuple(
            declaration.id.qualified
            for project_file in self.files
            for declaration in project_file.inventory.declarations
            if declaration.kind == "Axiom"
            or declaration.id.name in {"classic", "NNPP", "excluded_middle"}
        )


def load_project(repository: Path, activation_path: Path) -> Project:
    activation = json.loads(activation_path.read_text())
    contract_path = activation_path.with_name("contract.json")
    contract = json.loads(contract_path.read_text())
    if contract["case_id"] != activation["case_id"]:
        raise ProjectContractError("activation and contract case IDs differ")
    source_root = (repository / activation["source_root"]).resolve()
    files = []
    for entry in activation["files"]:
        relative_path = Path(entry["path"])
        source = source_root / relative_path
        if not source.is_file():
            raise ProjectContractError(f"missing project source: {relative_path}")
        observed_hash = _sha256(source)
        if observed_hash != entry["sha256"]:
            raise ProjectContractError(
                f"source snapshot hash mismatch for {relative_path}: {observed_hash}"
            )
        files.append(
            ProjectFile(
                relative_path=relative_path,
                logical_module=entry["logical_module"],
                source=source,
                expected_sha256=entry["sha256"],
                inventory=inventory_source(source, entry["logical_module"]),
                transformation=entry.get("transformation"),
            )
        )
    declaration_count = sum(len(item.inventory.declarations) for item in files)
    setting_count = sum(len(item.inventory.settings) for item in files)
    if declaration_count != contract["required_declaration_count"]:
        raise ProjectContractError(
            f"contract declaration count mismatch: {declaration_count}"
        )
    if setting_count != contract["required_setting_count"]:
        raise ProjectContractError(f"contract setting count mismatch: {setting_count}")
    if "clients" in activation:
        clients = []
        for entry in activation["clients"]:
            source = (repository / entry["path"]).resolve()
            if not source.is_file() or _sha256(source) != entry["sha256"]:
                raise ProjectContractError(
                    f"client snapshot mismatch: {entry['path']}"
                )
            logical_module = entry["logical_module"]
            clients.append(
                ProjectClient(
                    source=source,
                    expected_sha256=entry["sha256"],
                    logical_module=logical_module,
                    logical_root=logical_module.split(".", 1)[0],
                )
            )
    else:
        source = (repository / activation["client"]).resolve()
        clients = [
            ProjectClient(
                source=source,
                expected_sha256=_sha256(source),
                logical_module="Client.Client",
                logical_root="Client",
            )
        ]
    external_load_paths = []
    filtered_stdlib_modules = []
    overlay = activation.get("native_fixed_stdlib_overlay", False)
    if type(overlay) is not bool:
        raise ProjectContractError("FIXED_STDLIB_OVERLAY_FLAG")
    structure_plan = activation.get("native_structure_plan", False)
    if type(structure_plan) is not bool or (structure_plan and activation.get("track") != "native"):
        raise ProjectContractError("NATIVE_STRUCTURE_PLAN_FLAG")
    local_planning = activation.get("native_local_planning", False)
    if type(local_planning) is not bool or (local_planning and activation.get("track") != "native"):
        raise ProjectContractError("NATIVE_LOCAL_PLANNING_FLAG")
    lemma_index = activation.get("native_lemma_index", False)
    if type(lemma_index) is not bool or (lemma_index and activation.get("track") != "native"):
        raise ProjectContractError("NATIVE_LEMMA_INDEX_FLAG")
    local_execution = activation.get("native_local_execution", False)
    if (type(local_execution) is not bool or
            (local_execution and (activation.get("track") != "native" or not local_planning))):
        raise ProjectContractError("NATIVE_LOCAL_EXECUTION_FLAG")
    for entry in activation.get("external_dependencies", ()):
        if entry["kind"] == "filtered_toolchain_stdlib":
            filtered_stdlib_modules.extend(entry["excluded_modules"])
            continue
        if entry["kind"] != "toolchain_stdlib":
            raise ProjectContractError(
                f"unsupported external dependency kind: {entry['kind']}"
            )
        external_load_paths.append(
            (
                Path(json.loads((repository / "toolchains/native-dev.lock.json").read_text())["prefix"])
                / "lib/coq/user-contrib/Stdlib",
                entry["logical_root"],
            )
        )
    return Project(
        case_id=activation["case_id"],
        logical_root=activation["logical_root"],
        source_root=source_root,
        files=tuple(files),
        clients=tuple(clients),
        activation_path=activation_path.resolve(),
        contract_path=contract_path.resolve(),
        contract=contract,
        profile=activation["profile"],
        baseline_uses_ambient_stdlib=activation.get(
            "baseline_uses_ambient_stdlib", False
        ),
        classical_audit_declarations=tuple(
            activation.get("classical_audit_declarations", ())
        ),
        external_load_paths=tuple(external_load_paths),
        filtered_stdlib_modules=tuple(filtered_stdlib_modules),
        native_baseline_preloads=tuple(activation.get("native_baseline_preloads", ())),
        native_fixed_stdlib_overlay=overlay,
        native_structure_plan=structure_plan,
        native_local_planning=local_planning,
        native_lemma_index=lemma_index,
        native_local_execution=local_execution,
    )


def validate_fixed_stdlib_overlay(project: Project, installed: Path) -> tuple[str, ...]:
    """Bind an isolated same-name overlay to the installed, pinned source bytes."""
    if not project.logical_root.startswith("Stdlib.") or not project.files:
        raise ProjectContractError("FIXED_STDLIB_ROOT")
    modules = []
    for item in project.files:
        path = item.relative_path
        expected_module = project.logical_root + "." + ".".join(path.with_suffix("").parts)
        if (path.is_absolute() or ".." in path.parts or path.suffix != ".v"
                or item.logical_module != expected_module):
            raise ProjectContractError("FIXED_STDLIB_MODULE_LAYOUT")
        installed_path = installed.joinpath(*item.logical_module.split(".")[1:]).with_suffix(".v")
        if (item.source.is_symlink() or installed_path.is_symlink()
                or not installed_path.is_file()
                or _sha256(item.source) != item.expected_sha256
                or _sha256(installed_path) != item.expected_sha256):
            raise ProjectContractError("FIXED_STDLIB_SOURCE_MISMATCH")
        modules.append(item.logical_module)
    if len(set(modules)) != len(modules):
        raise ProjectContractError("FIXED_STDLIB_MODULE_LAYOUT")
    return tuple(modules)


def _declaration_fingerprint(
    inventory: SourceInventory, excluded: frozenset[str] = frozenset()
) -> tuple[tuple[object, ...], ...]:
    return tuple(
        (
            declaration.id.qualified,
            declaration.kind,
            declaration.header,
            declaration.module_path,
            declaration.module_type_path,
            declaration.section_path,
            declaration.section_variables,
            declaration.universe_binders,
            declaration.opacity,
        )
        for declaration in inventory.declarations
        if declaration.id.qualified not in excluded
    )


def _setting_fingerprint(inventory: SourceInventory) -> tuple[tuple[str, str], ...]:
    return tuple((setting.kind.value, setting.text) for setting in inventory.settings)


def compare_project_inventory(project: Project, generated_root: Path) -> None:
    removable_internal = frozenset(
        project.contract.get("removable_internal_declarations", ())
    )
    for project_file in project.files:
        generated = generated_root / project_file.relative_path
        if not generated.is_file():
            raise ProjectContractError(
                f"required generated file is missing: {project_file.relative_path}"
            )
        actual = inventory_source(generated, project_file.logical_module)
        if _declaration_fingerprint(
            actual, removable_internal
        ) != _declaration_fingerprint(
            project_file.inventory, removable_internal
        ):
            raise ProjectContractError(
                f"public declarations differ: {project_file.logical_module}"
            )
        expected_settings = list(_setting_fingerprint(project_file.inventory))
        allowed_removed = set(
            project.contract.get("allowed_removed_public_settings", {}).get(
                project_file.logical_module, ()
            )
        )
        filtered_settings = [
            item for item in expected_settings if item[1] not in allowed_removed
        ]
        actual_settings = _setting_fingerprint(actual)
        if actual_settings not in (tuple(expected_settings), tuple(filtered_settings)):
            raise ProjectContractError(
                f"public settings differ: {project_file.logical_module}"
            )


class ProjectPipeline:
    def __init__(
        self,
        repository: Path,
        adapter: RocqCliAdapter,
        budget: RunBudget | None = None,
    ):
        self.repository = repository.resolve()
        self.adapter = adapter
        self.budget = budget
        self.checkpoint: Checkpoint | None = None
        self.stop_controller: StopController | None = None
        self.module_reuse: ModuleReuse | None = None
        self.native_parent_engine: dict[str, str] | None = None
        self.reused_modules: list[str] = []
        self.invalidated_modules: list[str] = []
        self.run_root: Path | None = None

    def _checkpoint_binding(self, project: Project) -> dict:
        toolchain = self.adapter.toolchain
        activation = json.loads(project.activation_path.read_text())
        for item in activation.get("files", []):
            item.pop("sha256", None)
        roots = [(toolchain.corelib, "Corelib"), (toolchain.stdlib, "Stdlib"),
                 *project.external_load_paths]
        for key in ("COQPATH", "ROCQPATH"):
            if os.environ.get(key):
                roots.extend((Path(item).resolve(), key)
                             for item in os.environ[key].split(os.pathsep))
        libraries = [
            (logical, str(root.resolve()), _digest({
                str(path.relative_to(root)): _sha256(path)
                for path in root.rglob("*")
                if path.is_file() and path.suffix in {".vo", ".vos", ".vok", ".v", ".cmxs"}
            })) for root, logical in roots
        ]
        return {
            "activation": _sha256(project.activation_path),
            "module_layout": _digest(activation),
            "module_paths": {str(item.relative_path): item.logical_module
                             for item in project.files},
            "contract": _sha256(project.contract_path),
            "profile": [project.profile, _sha256(
                self.repository / "docs/baseline/references/target_profiles.json"
            )],
            "source": {item.logical_module: _sha256(item.source) for item in project.files},
            "public_interface": _digest([(_declaration_fingerprint(item.inventory),
                                          _setting_fingerprint(item.inventory))
                                         for item in project.files]),
            "clients": {item.logical_module: _sha256(item.source) for item in project.clients},
            "toolchain": [_sha256(self.repository / "toolchains/native-dev.lock.json"),
                          self.adapter.versions(), _sha256(toolchain.bin / "rocq")],
            "dependencies": libraries,
            "transformer": _digest({
                name: _sha256(Path(__file__).with_name(name))
                for name in ("rules.py", "transform.py", "candidates.py", "auto.py")
            }),
            "checker": _digest({
                path.name: _sha256(path) for path in Path(__file__).parent.glob("*.py")
                if path.name not in {"rules.py", "transform.py", "candidates.py", "auto.py"}
            }),
        }

    def _prepare_external_dependencies(
        self, project: Project, run_root: Path
    ) -> Project:
        if not project.filtered_stdlib_modules and not project.native_fixed_stdlib_overlay:
            return project
        source = self.adapter.toolchain.stdlib.resolve()
        destination = (run_root / "external/Stdlib").resolve()
        overlay_modules = (
            validate_fixed_stdlib_overlay(project, source)
            if project.native_fixed_stdlib_overlay else ()
        )
        excluded = {
            Path(*module.split(".")[1:])
            for module in (*project.filtered_stdlib_modules, *overlay_modules)
        }

        def copy_filtered(path: Path, omitted: set[Path]) -> None:
            def ignore(directory: str, names: list[str]) -> set[str]:
                relative = Path(directory).resolve().relative_to(source)
                return {
                    name for name in names
                    if any(relative / name == module.with_suffix(suffix)
                           for module in omitted
                           for suffix in (".v", ".vo", ".vos", ".vok", ".glob"))
                }

            shutil.copytree(source, path, ignore=ignore)
            for module in omitted:
                for suffix in (".v", ".vo", ".vos", ".vok", ".glob"):
                    if (path / module.with_suffix(suffix)).exists():
                        raise ProjectPipelineError(
                            f"filtered dependency retained target artifact: {module}"
                        )

        copy_filtered(destination, excluded)
        if overlay_modules:
            copy_filtered(
                (run_root / "external/BaselineStdlib").resolve(),
                {Path(*module.split(".")[1:]) for module in overlay_modules},
            )
        return replace(
            project,
            external_load_paths=(
                *project.external_load_paths,
                (destination, "Stdlib"),
            ),
        )

    @staticmethod
    def _require_success(label: str, result) -> None:
        if result.returncode < 0:
            raise WorkerFailure(f"{label} terminated by signal {-result.returncode}")
        if result.returncode:
            raise ProjectPipelineError(
                f"{label} failed:\n{result.stdout}\n{result.stderr}"
            )

    def _materialize(
        self,
        project: Project,
        destination: Path,
        *,
        strategy: str = "identity",
    ) -> tuple[tuple[Path, ...], int, dict[str, list[dict[str, object]]]]:
        if strategy == "auto":
            overrides, rewrite_count, candidate_attempts = self._select_auto_project(
                project
            )
            paths = []
            for project_file in project.files:
                target = destination / project_file.relative_path
                target.parent.mkdir(parents=True, exist_ok=True)
                if project_file.relative_path in overrides:
                    target.write_text(overrides[project_file.relative_path])
                else:
                    shutil.copy2(project_file.source, target)
                paths.append(target)
            return tuple(paths), rewrite_count, candidate_attempts

        if strategy == "package-auto":
            paths = []
            rewrite_count = 0
            candidate_attempts = {}
            for project_file in project.files:
                source = project_file.source.read_text()
                try:
                    result = eliminate_fin_rel_dec_eqdep(source)
                except RuleRejected:
                    transformed = source
                else:
                    if self.budget is not None:
                        self.budget.consume_candidate(
                            f"{project_file.logical_module}:{result.rule}"
                        )
                    transformed = result.source
                    rewrite_count += result.rewrite_count
                    candidate_attempts[project_file.logical_module] = [
                        {
                            "candidate_id": result.rule,
                            "status": "ACCEPTED",
                            "reason": "scheduled for complete package gates",
                            "evidence": {
                                "rewrite_count": result.rewrite_count,
                                "details": dict(result.details),
                            },
                        }
                    ]
                target = destination / project_file.relative_path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(transformed)
                paths.append(target)
            return tuple(paths), rewrite_count, candidate_attempts

        paths = []
        rewrite_count = 0
        candidate_attempts: dict[str, list[dict[str, object]]] = {}
        for project_file in project.files:
            target = destination / project_file.relative_path
            target.parent.mkdir(parents=True, exist_ok=True)
            if strategy == "identity" or project_file.transformation is None:
                shutil.copy2(project_file.source, target)
            elif (
                strategy == "redundant-em"
                and project_file.transformation == "redundant-em"
            ):
                transformed, count = eliminate_redundant_em(
                    project_file.source.read_text()
                )
                target.write_text(transformed)
                rewrite_count += count
            else:
                raise ProjectPipelineError(
                    f"unsupported project transformation: {project_file.transformation}"
                )
            paths.append(target)
        return tuple(paths), rewrite_count, candidate_attempts

    def _rules_for(self, project: Project, project_file: ProjectFile):
        internal_names = frozenset(
            declaration.rsplit(".", 1)[-1]
            for declaration in project.contract.get(
                "removable_internal_declarations", ()
            )
            if declaration.startswith(project_file.logical_module + ".")
        )
        rules = DEFAULT_RULES
        if internal_names:
            rules = (*rules, internal_specialization_rule(internal_names))
        tactics = tuple(project.contract.get("reproof_tactics", ()))
        return (*rules, *constructive_reproof_rules(tactics))

    def _select_auto_project(self, project: Project):
        candidate_limit = int(project.contract.get("candidate_budget", 4))

        def visit(index, overrides, rewrite_count, evidence):
            if index == len(project.files):
                key = _digest(["full_interface", {str(path): _digest(text)
                                                  for path, text in overrides.items()}])
                checkpoint = self.checkpoint
                saved = None
                if checkpoint is not None:
                    checkpoint.plan({key: "whole candidate acceptance"})
                    saved = checkpoint.recall(key)
                if saved is not None:
                    accepted, reason = saved["state"] == "COMPILED", saved["reason"]
                else:
                    if checkpoint is not None:
                        checkpoint.mark(key, "RUNNING", "whole candidate check started")
                    accepted, reason = self._validate_auto_project_acceptance(project, overrides)
                    if checkpoint is not None:
                        specific_rejection = reason in {
                            "classical dependency remains", "candidate has global assumptions",
                            "candidate contains a proof hole",
                        }
                        state = ("COMPILED" if accepted else
                                 "REJECTED" if specific_rejection else "RETRYABLE")
                        checkpoint.mark(key, state, reason)
                return (overrides, rewrite_count, evidence, reason) if accepted else None
            project_file = project.files[index]
            source = project_file.source.read_text()
            discovered = AutoTransformer(
                max_attempts=candidate_limit,
                rules=self._rules_for(project, project_file),
            ).discover(source)
            if not discovered:
                return visit(index + 1, overrides, rewrite_count, evidence)
            attempts = []
            checkpoint = self.checkpoint
            context = {str(path): _digest(text) for path, text in overrides.items()}
            keys = {rule.rule_id: _digest([project_file.logical_module, rule.rule_id, context])
                    for rule in discovered}
            if checkpoint is not None:
                checkpoint.plan({key: f"{project_file.logical_module}:{rule}"
                                 for rule, key in keys.items()})
            for position, rule in enumerate(discovered):
                key = keys[rule.rule_id]
                saved = checkpoint.recall(key) if checkpoint is not None else None
                if saved is not None and saved["state"] == "REJECTED":
                    attempts.append({"candidate_id": rule.rule_id, "status": "REJECTED",
                                     "reason": saved["reason"], "evidence": None})
                    continue
                if self.budget is None and position >= candidate_limit:
                    attempts.append({"candidate_id": rule.rule_id, "status": "UNKNOWN", "reason": "candidate budget exhausted", "evidence": None})
                    continue
                try:
                    if self.budget is not None and saved is None:
                        self.budget.consume_candidate(
                            f"{project_file.logical_module}:{rule.rule_id}"
                        )
                except CandidateBudgetExceeded as error:
                    attempts.append(
                        {
                            "candidate_id": rule.rule_id,
                            "status": "UNKNOWN",
                            "reason": str(error),
                            "evidence": None,
                        }
                    )
                    continue
                try:
                    if checkpoint is not None and saved is None:
                        checkpoint.mark(key, "RUNNING", "candidate started")
                    proposal = (r5_proposal(source, rule.rule_id, checkpoint.proposals)
                                if checkpoint is not None else None)
                    if proposal is None:
                        result = rule.apply(source)
                    else:
                        result, hit = proposal
                        checkpoint.reused_proposals += int(hit)
                        checkpoint.save()
                except (RuleRejected, TransformationError) as error:
                    if checkpoint is not None:
                        checkpoint.mark(key, "REJECTED", str(error))
                    attempts.append({"candidate_id": rule.rule_id, "status": "REJECTED", "reason": str(error), "evidence": None})
                    continue
                candidate_overrides = dict(overrides)
                candidate_overrides[project_file.relative_path] = result.source
                artifact_digest = _digest(result.source)
                artifact = {"source": result.source, "sha256": artifact_digest}
                if saved is not None and saved["evidence"] != artifact:
                    raise ProjectPipelineError("replayed candidate text differs from checkpoint")
                if saved is not None:
                    ordinary, reason = True, saved["reason"]
                else:
                    try:
                        ordinary, reason = self._validate_auto_candidate(project, candidate_overrides)
                    except (BudgetFailure, WorkerFailure) as error:
                        if checkpoint is not None:
                            checkpoint.mark(key, "RETRYABLE", getattr(error, "status", str(error)))
                        raise
                    if checkpoint is not None:
                        if ordinary:
                            checkpoint.mark(key, "COMPILED", reason, evidence=artifact)
                        else:
                            state = "REJECTED" if _PROOF_REJECTION.search(reason) else "RETRYABLE"
                            checkpoint.mark(key, state, reason)
                if not ordinary:
                    attempts.append({"candidate_id": rule.rule_id, "status": "REJECTED", "reason": reason, "evidence": None})
                    continue
                child_evidence = dict(evidence)
                child_evidence[project_file.logical_module] = [*attempts, {"candidate_id": rule.rule_id, "status": "ACCEPTED", "reason": "whole-project acceptance passed", "evidence": {"rewrite_count": result.rewrite_count, "details": dict(result.details)}}]
                selected = visit(index + 1, candidate_overrides, rewrite_count + result.rewrite_count, child_evidence)
                if selected is not None:
                    return selected
                attempts.append({"candidate_id": rule.rule_id, "status": "REJECTED", "reason": "whole-project acceptance or downstream selection failed", "evidence": None})
            evidence = dict(evidence)
            evidence[project_file.logical_module] = attempts
            return None

        selected = visit(0, {}, 0, {})
        if selected is None:
            raise AutoSearchExhausted("auto candidates exhausted before whole-project acceptance")
        overrides, rewrite_count, evidence, _reason = selected
        return overrides, rewrite_count, evidence

    def _validate_auto_project_acceptance(self, project: Project, overrides: dict[Path, str]):
        try:
            with tempfile.TemporaryDirectory(prefix="declassica-auto-final-", dir=self.run_root) as tmp:
                base = Path(tmp).resolve()
                root = base / "theories"
                sources = []
                for project_file in project.files:
                    target = root / project_file.relative_path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_text(overrides.get(project_file.relative_path, project_file.source.read_text()))
                    sources.append(target)
                compare_project_inventory(project, root)
                self._compile_project(project, root, tuple(sources), ambient_stdlib=False)
                if any(self._classical_audit(project, root, ambient_stdlib=False).values()):
                    raise ProjectPipelineError("classical dependency remains")
                diagnostics = base / "diagnostics"
                diagnostics.mkdir()
                audit = self._audit(
                    project, root, diagnostics, "candidate", ambient_stdlib=False
                )
                if any(
                    marker in audit["assumptions"]
                    for marker in ("Axioms:", "Assumptions:")
                ):
                    raise ProjectPipelineError("candidate has global assumptions")
                if any(
                    token in source.read_text()
                    for source in sources
                    for token in ("Admitted.", "admit.")
                ):
                    raise ProjectPipelineError("candidate contains a proof hole")
                client_root = base / "client"
                client_root.mkdir()
                for project_client in project.clients:
                    client = client_root / project_client.source.name
                    shutil.copy2(project_client.source, client)
                    replay = self.adapter.compile(
                        client,
                        client_root,
                        project_client.logical_root,
                        extra_load_paths=(
                            (root, project.logical_root),
                            *project.external_load_paths,
                        ),
                    )
                    self._require_success("candidate fixed client replay", replay)
                for project_file in project.files:
                    self._require_success(
                        "candidate kernel check",
                        self.adapter.check(
                            root,
                            project.logical_root,
                            project_file.logical_module,
                            extra_load_paths=project.external_load_paths,
                        ),
                    )
            return True, "whole-project acceptance passed"
        except (BudgetFailure, WorkerFailure):
            raise
        except (ProjectContractError, ProjectPipelineError, RuntimeError) as error:
            return False, str(error)[:2000]

    def _validate_auto_candidate(
        self, project: Project, overrides: dict[Path, str]
    ) -> tuple[bool, str]:
        try:
            with tempfile.TemporaryDirectory(prefix="declassica-auto-", dir=self.run_root) as tmp:
                root = Path(tmp).resolve() / "theories"
                sources = []
                for project_file in project.files:
                    target = root / project_file.relative_path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    if project_file.relative_path in overrides:
                        target.write_text(overrides[project_file.relative_path])
                    else:
                        shutil.copy2(project_file.source, target)
                    sources.append(target)
                compare_project_inventory(project, root)
                self._compile_project(
                    project,
                    root,
                    tuple(sources),
                    ambient_stdlib=True,
                )
            return True, "ordinary Rocq project compilation passed"
        except (BudgetFailure, WorkerFailure):
            raise
        except (ProjectContractError, ProjectPipelineError, RuntimeError) as error:
            return False, f"ordinary Rocq project compilation failed: {str(error)[:2000]}"

    def _compile_project(
        self,
        project: Project,
        root: Path,
        sources: tuple[Path, ...],
        *,
        ambient_stdlib: bool = False,
        reuse: ModuleReuse | None = None,
    ) -> tuple[object, tuple[Path, ...], object]:
        dependencies = self.adapter.file_dependencies(
            sources,
            root,
            project.logical_root,
            extra_load_paths=project.external_load_paths,
            ambient_stdlib=ambient_stdlib,
        )
        compilations = []
        eligibility: dict[str, bool] = {}
        local_edges = {
            str(path.relative_to(root)): [str(dep.relative_to(root)) for dep in values]
            for path, values in dependencies.dependencies.items()
        } if reuse is not None else {}
        controller = self.stop_controller
        if controller is not None:
            controller.prepare([str(path.relative_to(root)) for path in dependencies.order])
        for source in dependencies.order:
            if self.budget is not None:
                self.budget.check()
            if reuse is not None:
                name = str(source.relative_to(root))
                if reuse.eligible(name, root, local_edges, _sha256, eligibility):
                    reuse.copy(source, root)
                    self.reused_modules.append(name)
                    if controller is not None:
                        controller.finish()
                    continue
                self.invalidated_modules.append(name)
            if controller is not None:
                controller.begin()
            compile_method = (
                self.adapter.compile_with_ambient_stdlib
                if ambient_stdlib
                else self.adapter.compile
            )
            if ambient_stdlib:
                result = compile_method(source, root, project.logical_root)
            elif project.native_baseline_preloads or project.native_target_preloads:
                flags = self.adapter._load_path(root, project.logical_root, project.external_load_paths)
                flags.extend(flag for module in project.native_baseline_preloads
                             for flag in ("-require-import", module))
                flags.extend(flag for module in project.native_target_preloads
                             for flag in ("-require", module))
                result = self.adapter.compile_in_workspace(source, root, flags)
            else:
                result = compile_method(
                    source,
                    root,
                    project.logical_root,
                    extra_load_paths=project.external_load_paths,
                )
            self._require_success(f"compile {source.name}", result)
            compilations.append(result)
            if controller is not None:
                controller.finish()
        return dependencies, tuple(dependencies.order), tuple(compilations)

    def _audit(
        self,
        project: Project,
        root: Path,
        diagnostics: Path,
        label: str,
        *,
        ambient_stdlib: bool = False,
    ) -> dict[str, str]:
        about_blocks = []
        assumption_blocks = []
        audited_declarations = []
        audit_records = {}
        for project_file in project.files:
            removable_internal = set(
                project.contract.get("removable_internal_declarations", ())
            )
            declarations = tuple(
                declaration
                for declaration in project_file.inventory.declarations
                if declaration.id.qualified not in removable_internal
            )
            if not declarations:
                continue
            about_commands = [
                f"Require {project_file.logical_module}.",
                "Set Printing Universes.",
                "Set Printing All.",
                *(f"About {item.id.qualified}." for item in declarations),
            ]
            query_method = (
                self.adapter.query_with_ambient_stdlib
                if ambient_stdlib
                else self.adapter.query
            )
            about = query_method(
                root,
                project.logical_root,
                "\n".join(about_commands) + "\n",
                **(
                    {}
                    if ambient_stdlib
                    else {"extra_load_paths": project.external_load_paths}
                ),
            )
            self._require_success(f"About audit {project_file.logical_module}", about)
            assumption_commands = [
                f"Require {project_file.logical_module}.",
                *(f"Print Assumptions {item.id.qualified}." for item in declarations),
            ]
            assumptions = query_method(
                root,
                project.logical_root,
                "\n".join(assumption_commands) + "\n",
                **(
                    {}
                    if ambient_stdlib
                    else {"extra_load_paths": project.external_load_paths}
                ),
            )
            self._require_success(
                f"assumption audit {project_file.logical_module}", assumptions
            )
            about_blocks.append(about.stdout)
            assumption_blocks.append(assumptions.stdout)
            for item in declarations:
                audited_declarations.append(item.id.qualified)
                audit_records[item.id.qualified] = assumptions.stdout
        about_text = "\n".join(about_blocks)
        assumptions_text = "\n".join(assumption_blocks)
        (diagnostics / f"{label}.types.txt").write_text(about_text)
        (diagnostics / f"{label}.assumptions.txt").write_text(assumptions_text)
        return {
            "about": about_text,
            "assumptions": assumptions_text,
            "audited_declarations": audited_declarations,
            "audit_records": audit_records,
        }

    def _classical_audit(
        self,
        project: Project,
        root: Path,
        *,
        ambient_stdlib: bool,
    ) -> dict[str, bool]:
        query_method = (
            self.adapter.query_with_ambient_stdlib
            if ambient_stdlib
            else self.adapter.query
        )
        result: dict[str, bool] = {}
        for declaration in project.classical_audit_declarations:
            module = declaration.rsplit(".", 1)[0]
            query = query_method(
                root,
                project.logical_root,
                f"Require {module}.\nPrint Assumptions {declaration}.\n",
                **(
                    {}
                    if ambient_stdlib
                    else {"extra_load_paths": project.external_load_paths}
                ),
            )
            self._require_success(f"classical audit {declaration}", query)
            result[declaration] = "classic" in query.stdout
        return result

    def _direct_classical_audit(
        self, project: Project, sources: tuple[Path, ...]
    ) -> dict[str, bool]:
        requested = set(project.classical_audit_declarations)
        result = {declaration: False for declaration in requested}
        for source in sources:
            for reference in self.adapter.compiled_references(
                source.with_suffix(".glob")
            ):
                if (
                    reference.source is not None
                    and reference.source.qualified in requested
                    and reference.target.name in {"classic", "NNPP"}
                ):
                    result[reference.source.qualified] = True
        return result

    def run(
        self,
        activation_path: Path,
        run_root: Path,
        *,
        strategy: str = "identity",
        parent_run: Path | None = None,
    ) -> dict[str, object]:
        project = load_project(self.repository, activation_path)
        if parent_run is not None and strategy not in {"auto", "native-typed"}:
            raise ProjectPipelineError("checkpoint resume requires auto or native-typed")
        run_root.mkdir(parents=True, exist_ok=True)
        if any(run_root.iterdir()):
            raise ProjectPipelineError(f"run output is already owned: {run_root}")
        with (run_root / ".owner").open("x"):
            pass
        self.run_root = run_root
        budget = self.budget or RunBudget(
            run_seconds=float(project.contract.get("run_seconds", 900)),
            command_seconds=float(project.contract.get("command_seconds", 120)),
            candidate_attempts=int(project.contract.get("candidate_budget", 4)),
        )
        previous_adapter_budget = self.adapter.budget
        previous_pipeline_budget = self.budget
        self.adapter.budget = budget
        self.budget = budget
        self.stop_controller = StopController(budget.cancel_token)
        self.reused_modules = []
        self.invalidated_modules = []
        try:
            from .native_plan import NativePlanError
            try:
                if strategy in {"auto", "native-typed"}:
                    binding = self._checkpoint_binding(project)
                    binding["strategy"] = strategy
                    if strategy == "native-typed":
                        binding["native_sources"] = _digest({
                            str(path.relative_to(self.repository)): _sha256(path)
                            for root in ("native/engine", "native/bridge")
                            for path in (self.repository / root).rglob("*") if path.is_file()
                        })
                    self.checkpoint = Checkpoint(
                        run_root / "checkpoint.json", binding,
                        ["baseline", "candidate_search", "seven_gates"],
                        parent_run / "checkpoint.json" if parent_run is not None else None,
                        measure=lambda: {
                            "candidate_attempt_count": budget.candidate_attempt_count,
                            "candidate_ids": list(budget.candidate_ids),
                            "elapsed_seconds": budget.elapsed,
                            "stage_seconds": dict(budget.stage_seconds),
                        },
                    )
                    if parent_run is not None:
                        previous = read_snapshot(parent_run / "checkpoint.json")
                        parent = verified_parent(parent_run, previous)
                        if parent and set(self.checkpoint.invalidated_by) <= {
                            "source", "public_interface", "activation",
                        }:
                            receipt, manifest = parent
                            old = previous["binding"]
                            if old.get("module_layout") == binding.get("module_layout"):
                                evidence = json.loads(receipt.read_text())["evidence"]
                                self.module_reuse = ModuleReuse(
                                    receipt.parent / "accepted", manifest, evidence["file_dependencies"],
                                )
                                if strategy == "native-typed":
                                    report = self.module_reuse.accepted / "native-readback.json"
                                    self.native_parent_engine = json.loads(report.read_text())["engine_sha256"]
                project = self._prepare_external_dependencies(project, run_root)
                result = self._run_impl(
                    activation_path, run_root, strategy=strategy, project=project
                )
            except (BudgetFailure, KeyboardInterrupt, AutoSearchExhausted) as error:
                cancelled = isinstance(error, (RunCancelled, KeyboardInterrupt))
                status = "CANCELLED" if cancelled else "UNKNOWN"
                kind = ("CANCELLED" if cancelled else
                        "CANDIDATES_EXHAUSTED" if isinstance(error, AutoSearchExhausted)
                        else error.status)
                if self.stop_controller.reason == "OBSTRUCTION_ADMITTED":
                    status, kind = "UNKNOWN", "OBSTRUCTION_ADMITTED"
                result = {
                    "schema_version": 1,
                    "status": status,
                    "case_id": project.case_id,
                    "reason": str(error),
                    "diagnostic_kind": kind,
                    "accepted": False,
                }
                events = run_root / "events.jsonl"
                if events.exists():
                    EventJournal(events).append("TERMINAL", {
                        "status": status, "diagnostic_kind": kind
                    })
            except NativePlanError as error:
                result = {"schema_version": 2, "status": error.status, "case_id": project.case_id,
                          "reason": str(error), "declaration": error.declaration,
                          "diagnostic_kind": str(error).split(":")[0], "accepted": False}
                events = run_root / "events.jsonl"
                if events.exists():
                    EventJournal(events).append("TERMINAL", {"status": error.status})
            except Exception as error:
                kind = "EVIDENCE_CONFLICT" if isinstance(error, EvidenceConflict) else type(error).__name__
                result = {
                    "schema_version": 1,
                    "status": "ERROR",
                    "case_id": project.case_id,
                    "reason": str(error),
                    "diagnostic_kind": kind,
                    "accepted": False,
                }
                events = run_root / "events.jsonl"
                if events.exists():
                    EventJournal(events).append("TERMINAL", {
                        "status": "ERROR", "diagnostic_kind": kind
                    })
            result["budget"] = {
                "run_seconds": budget.run_seconds,
                "command_seconds": budget.command_seconds,
                "candidate_attempts": budget.candidate_attempts,
                "candidate_attempt_count": budget.candidate_attempt_count,
                "candidate_ids": list(budget.candidate_ids),
                "elapsed_seconds": budget.elapsed,
                "stage_seconds": dict(budget.stage_seconds),
                "resource_measurement": "wall-clock monotonic",
                "resource_enforcement": (
                    "run and per-command wall-clock; Linux RLIMIT_AS" if budget.memory_bytes
                    else "run and per-command wall-clock"
                ),
                **budget.memory_report(),
            }
            result["compile_jobs"] = self.stop_controller.report()
            result["transformer_commit"] = self._transformer_commit()
            result["module_reuse"] = {"reused": self.reused_modules,
                                      "invalidated": self.invalidated_modules}
            if self.checkpoint is not None:
                self.checkpoint.state = result["status"]
                self.checkpoint.budget = result["budget"]
                if result["status"] == "VERIFIED":
                    self.checkpoint.complete.update(self.checkpoint.obligations)
                    self.checkpoint.verified_artifact = {
                        "receipt": result["receipt"], "generation": result["generation"]["generation_id"],
                        "receipt_file_sha256": _sha256(run_root / result["receipt"]),
                    }
                self.checkpoint.save()
            atomic_json(run_root / "result.json", result)
            return result
        finally:
            self.adapter.budget = previous_adapter_budget
            self.budget = previous_pipeline_budget
            self.checkpoint = None
            self.stop_controller = None
            self.run_root = None
            self.module_reuse = None
            self.native_parent_engine = None

    def _transformer_commit(self) -> str | None:
        from .source_identity import source_commit
        return source_commit(self.repository)

    def _run_impl(
        self,
        activation_path: Path,
        run_root: Path,
        *,
        strategy: str = "identity",
        project: Project | None = None,
    ) -> dict[str, object]:
        if strategy not in {"identity", "redundant-em", "auto", "package-auto", "native-typed"}:
            raise ProjectPipelineError(f"unsupported strategy: {strategy}")
        project = project or load_project(self.repository, activation_path)
        native = strategy == "native-typed"
        if project.native_fixed_stdlib_overlay and not native:
            raise ProjectContractError("FIXED_STDLIB_OVERLAY_REQUIRES_NATIVE_TYPED")
        if project.native_structure_plan and not native:
            raise ProjectContractError("NATIVE_STRUCTURE_PLAN_REQUIRES_NATIVE_TYPED")
        if project.native_local_planning and not native:
            raise ProjectContractError("NATIVE_LOCAL_PLANNING_REQUIRES_NATIVE_TYPED")
        if project.native_lemma_index and not native:
            raise ProjectContractError("NATIVE_LEMMA_INDEX_REQUIRES_NATIVE_TYPED")
        if project.native_local_execution and not native:
            raise ProjectContractError("NATIVE_LOCAL_EXECUTION_REQUIRES_NATIVE_TYPED")
        baseline_project = project
        if native:
            from .native_materialize import qualified_name
            from .native_plan import NativePlan, NativePlanError
            activation = json.loads(project.activation_path.read_text())
            if ((activation.get("track"), activation.get("mode"), activation.get("contract_mode"))
                    != ("native", "SAME_STATEMENT", "full_contract")
                    or project.profile != "NATIVE_CIC_STRICT" or project.baseline_uses_ambient_stdlib
                    or project.external_load_paths != ((run_root / "external/Stdlib", "Stdlib"),)
                    or not set(project.native_baseline_preloads) <= set(project.filtered_stdlib_modules)):
                raise NativePlanError("UNSUPPORTED", "NATIVE_REQUIRES_FILTERED_STDLIB_AND_STRICT_PROFILE")
            reserved = {"Corelib", "Stdlib", "Ltac2", "NativeObserver",
                        *(f"B{i}" for i in range(21, 32))}
            root_name = project.logical_root.split(".")[0]
            if root_name in reserved and not (root_name == "Stdlib" and project.native_fixed_stdlib_overlay):
                raise NativePlanError("UNSUPPORTED", "NATIVE_RESERVED_NAMESPACE")
            if project.native_fixed_stdlib_overlay:
                validate_fixed_stdlib_overlay(project, self.adapter.toolchain.stdlib)
            qualified_name(project.logical_root)
            if (not project.clients or len({client.source.name for client in project.clients}) != len(project.clients)
                    or len({client.logical_module for client in project.clients}) != len(project.clients)):
                raise NativePlanError("UNSUPPORTED", "NATIVE_FIXED_CLIENT_INVENTORY")
            for item in project.files:
                path = item.relative_path
                if (path.is_absolute() or ".." in path.parts or path.suffix != ".v"
                        or (project.logical_root + "." + ".".join(path.with_suffix("").parts))
                        != item.logical_module):
                    raise NativePlanError("UNSUPPORTED", "NATIVE_PROJECT_FILE_LAYOUT", item.logical_module)
                qualified_name(item.logical_module)
            for client in project.clients:
                qualified_name(client.logical_module)
                if client.logical_module != f"{client.logical_root}.{client.source.stem}":
                    raise NativePlanError("UNSUPPORTED", "NATIVE_CLIENT_FILE_LAYOUT", client.logical_module)
            for module in project.native_baseline_preloads:
                qualified_name(module)
            baseline_stdlib = (
                (run_root / "external/BaselineStdlib").resolve()
                if project.native_fixed_stdlib_overlay else self.adapter.toolchain.stdlib
            )
            baseline_project = replace(
                project, external_load_paths=((baseline_stdlib, "Stdlib"),))
            project = replace(project, native_baseline_preloads=())
        elif project.native_baseline_preloads:
            raise ProjectPipelineError("baseline-only imports require native-typed")
        workspace = RunWorkspace.create(run_root)
        journal = EventJournal(workspace.events)
        journal.append("CREATED", {"case_id": project.case_id})
        journal.append("RUNNING", {"obligation_origin": "REQUIRED_INTERFACE"})

        baseline_started = self.budget.clock() if self.budget is not None else 0.0
        baseline_root = (run_root / "baseline/theories").resolve()
        baseline_sources, _, _ = self._materialize(project, baseline_root)
        baseline_build_started = self.budget.clock() if self.budget is not None else 0.0
        baseline_deps, _, baseline_compilations = self._compile_project(
            baseline_project,
            baseline_root,
            baseline_sources,
            ambient_stdlib=project.baseline_uses_ambient_stdlib,
        )
        if self.budget is not None:
            self.budget.record_stage("baseline_build", baseline_build_started)
        baseline_audit_started = self.budget.clock() if self.budget is not None else 0.0
        baseline_audit = self._audit(
            baseline_project,
            baseline_root,
            workspace.diagnostics,
            "baseline",
            ambient_stdlib=project.baseline_uses_ambient_stdlib,
        )
        classical_before = self._classical_audit(
            baseline_project,
            baseline_root,
            ambient_stdlib=project.baseline_uses_ambient_stdlib,
        )
        direct_before = self._direct_classical_audit(project, baseline_sources)
        if self.budget is not None:
            self.budget.record_stage("baseline_audit", baseline_audit_started)
            self.budget.record_stage("baseline", baseline_started)
        if self.checkpoint is not None:
            self.checkpoint.complete.add("baseline")
            self.checkpoint.save()

        generation_started = self.budget.clock() if self.budget is not None else 0.0
        target_root = (workspace.staging / "theories").resolve()
        if native:
            from .native_materialize import MaterializationError
            target_root.mkdir()
            native_plan = NativePlan(self.repository, self.adapter, project, baseline_project,
                                     baseline_root, target_root, run_root / "native", self.budget,
                                     installed_source=(self.adapter.toolchain.stdlib
                                                       if project.native_fixed_stdlib_overlay else None))
            if self.module_reuse is not None and self.native_parent_engine != native_plan.engine_hashes:
                # The candidate and all its dependency observations are reissued
                # when native artifacts differ, including across plugin ABIs.
                self.module_reuse = None
                if self.checkpoint is not None:
                    self.checkpoint.invalidated_by.append("native_runtime_artifacts")
                    self.checkpoint.save()
            by_source = {baseline_root / item.relative_path: item for item in project.files}
            try:
                native_plan.record_module_dependencies(baseline_deps)
                target_sources, rewrite_count, candidate_attempts = native_plan.materialize(
                    [by_source[path] for path in baseline_deps.order])
                if native_plan.target_preloads:
                    project = replace(project,
                                      native_target_preloads=tuple(sorted(native_plan.target_preloads)))
            except MaterializationError as error:
                raise NativePlanError("UNSUPPORTED", str(error)) from error
        else:
            target_sources, rewrite_count, candidate_attempts = self._materialize(
                project, target_root, strategy=strategy
            )
        if self.budget is not None:
            self.budget.record_stage("candidate_materialization", generation_started)
        if self.checkpoint is not None:
            self.checkpoint.complete.add("candidate_search")
            self.checkpoint.save()
        compare_project_inventory(project, target_root)
        target_build_started = self.budget.clock() if self.budget is not None else 0.0
        try:
            target_deps, target_order, target_compilations = self._compile_project(
                project, target_root, target_sources, reuse=self.module_reuse
            )
        except ProjectPipelineError as error:
            if native:
                for module in project.filtered_stdlib_modules:
                    if f"Error: Cannot find library {module} in loadpath" in str(error):
                        raise NativePlanError("BLOCKED", f"NATIVE_EXCLUDED_TARGET_DEPENDENCY {module}") from error
            raise
        if native and project.native_structure_plan:
            from .native_structure_plan import require_no_affected_reuse
            try:
                require_no_affected_reuse(native_plan.structure_plan, self.reused_modules)
            except ValueError as error:
                raise NativePlanError("BLOCKED", str(error)) from error
        if self.budget is not None:
            self.budget.record_stage("target_build", target_build_started)
        target_audit_started = self.budget.clock() if self.budget is not None else 0.0
        target_audit = self._audit(
            project, target_root, workspace.diagnostics, "target"
        )
        classical_after = self._classical_audit(
            project, target_root, ambient_stdlib=False
        )
        direct_after = self._direct_classical_audit(project, target_sources)
        if self.budget is not None:
            self.budget.record_stage("target_audit", target_audit_started)
        if strategy in {"redundant-em", "auto"}:
            if not classical_before or not all(classical_before.values()):
                raise ProjectPipelineError(
                    "the artificial baseline lacks the required transitive classical dependency"
                )
            if any(classical_after.values()):
                raise ProjectPipelineError(
                    "the generated project retains a transitive classical dependency"
                )

        validate_audits(
            target_audit["audited_declarations"], target_audit["audit_records"]
        )
        forbidden_source = ("Admitted.", "admit.")
        if any(
            token in source.read_text()
            for source in target_sources
            for token in forbidden_source
        ):
            raise ProjectPipelineError("generated project contains a proof hole")

        kernel_checks = []
        kernel_started = self.budget.clock() if self.budget is not None else 0.0
        if native:
            try:
                native_evidence = native_plan.certify(run_root / "native", workspace.staging)
            except MaterializationError as error:
                raise NativePlanError("REJECTED", str(error)) from error
        elif len(project.files) > 20:
            checked = self.adapter.check_many(
                target_root,
                project.logical_root,
                tuple(item.logical_module for item in project.files),
                extra_load_paths=project.external_load_paths,
            )
            self._require_success("batched kernel check", checked)
            kernel_checks.append(checked)
        else:
            for project_file in project.files:
                checked = self.adapter.check(
                    target_root,
                    project.logical_root,
                    project_file.logical_module,
                    extra_load_paths=project.external_load_paths,
                )
                self._require_success(
                    f"kernel check {project_file.logical_module}", checked
                )
                kernel_checks.append(checked)
        if self.budget is not None:
            self.budget.record_stage("kernel_check", kernel_started)
            self.budget.record_stage("generation_and_gates", generation_started)

        client_started = self.budget.clock() if self.budget is not None else 0.0
        client_root = workspace.staging / "client"
        client_root.mkdir(parents=True)
        client_compilations = []
        generated_clients = []
        for project_client in project.clients:
            client = client_root / project_client.source.name
            shutil.copy2(project_client.source, client)
            if native and _sha256(client) != project_client.expected_sha256:
                raise NativePlanError("BLOCKED", "NATIVE_STALE_CLIENT_SOURCE", project_client.logical_module)
            client_compile = self.adapter.compile(
                client,
                client_root,
                project_client.logical_root,
                extra_load_paths=(
                    (target_root, project.logical_root),
                    *project.external_load_paths,
                ),
            )
            self._require_success(
                f"fixed client replay {project_client.logical_module}",
                client_compile,
            )
            generated_clients.append(client)
            client_compilations.append(client_compile)
        if self.budget is not None:
            self.budget.record_stage("clients", client_started)

        if native:
            native_checked, native_origins = native_plan.check_closure(workspace.staging, client_root)
            kernel_checks.append(native_checked)

        removable_internal = set(
            project.contract.get("removable_internal_declarations", ())
        )
        declaration_count = sum(
            len(item.inventory.declarations) for item in project.files
        ) - len(removable_internal)
        setting_count = sum(
            len(inventory_source(source, project_file.logical_module).settings)
            for project_file, source in zip(project.files, target_sources)
        )
        reference_count = sum(
            len(self.adapter.compiled_references(source.with_suffix(".glob")))
            for source in target_sources
        )
        load_paths = [
            str(self.adapter.toolchain.corelib),
            *(str(path) for path, _logical in project.external_load_paths),
            str(target_root),
        ]
        external_artifacts = {
            str(path): _sha256(path) for path in target_deps.external_artifacts
        }
        gates = {
            "G-TYPE": {
                "status": "PASS",
                "method": "unchanged declaration fingerprints plus fixed Rocq elaboration and kernel check",
                "pretty_print_only": False,
            },
            "G-ASSUMPTIONS": {
                "status": "PASS",
                "audit_sha256": hashlib.sha256(
                    target_audit["assumptions"].encode()
                ).hexdigest(),
                "audited_declaration_count": len(
                    target_audit["audited_declarations"]
                ),
            },
            "G-COMPLETE": {
                "status": "PASS",
                "kernel_checked_modules": [item.logical_module for item in project.files],
            },
            "G-REPLAY": {
                "status": "PASS",
                "client_vo_sha256": {
                    item.name: _sha256(item.with_suffix(".vo"))
                    for item in generated_clients
                },
            },
            "G-COVERAGE": {
                "status": "PASS",
                "declarations": declaration_count,
                "public_settings": setting_count,
            },
            "G-CLOSURE": {
                "status": "PASS",
                "load_paths": load_paths,
                "file_dependencies_origin": target_deps.origin,
                "compiled_reference_count": reference_count,
                "external_artifacts": external_artifacts,
            },
            "G-COMPUTATION": {
                "status": "PASS",
                "obligations": project.contract["computation_obligations"],
                "method": "fixed client compilation/proof replay",
            },
        }
        if native:
            gates["G-TYPE"]["native_evidence_sha256"] = native_evidence["sha256"]
            gates["G-ASSUMPTIONS"]["native_audited_declarations"] = native_evidence["declarations"]
            gates["G-COVERAGE"]["native_audited_declarations"] = native_evidence["declarations"]
            gates["G-CLOSURE"]["actual_artifacts"] = native_origins
            gates["G-CLOSURE"]["native_evidence_sha256"] = _sha256(
                workspace.staging / "native-closure.json")
            external_artifacts = {**external_artifacts,
                **{name: sha for name, sha in native_origins.items() if not name.startswith("target/")}}
            for attempts in candidate_attempts.values():
                for attempt in attempts:
                    attempt["status"] = "ACCEPTED"

        relative_order = [
            str(path.relative_to(target_root)) for path in target_order
        ]
        result = {
            "schema_version": 2,
            "case_id": project.case_id,
            "status": "VERIFIED",
            "strategy": strategy,
            "rewrite_count": rewrite_count,
            "selected_rules": {
                module: next(
                    (
                        attempt["candidate_id"]
                        for attempt in attempts
                        if attempt["status"] == "ACCEPTED"
                    ),
                    None,
                )
                for module, attempts in candidate_attempts.items()
                if attempts
            },
            "candidate_attempts": candidate_attempts,
            "project_file_count": len(project.files),
            "build_order": relative_order,
            "kernel_checks": [list(item.args) for item in kernel_checks],
            "kernel_checked_modules": [
                item.logical_module for item in project.files
            ],
            "inventory": {
                "declarations": declaration_count,
                "public_settings": setting_count,
                "compiled_references": reference_count,
            },
            "file_dependencies": {
                str(source.relative_to(target_root)): [
                    str(dependency.relative_to(target_root))
                    for dependency in dependencies
                ]
                for source, dependencies in target_deps.dependencies.items()
            },
            "classical_dependency": {
                "contains_classic": "classic" in target_audit["assumptions"],
                "before": classical_before,
                "after": classical_after,
                "direct_before": direct_before,
                "direct_after": direct_after,
                "baseline_sha256": hashlib.sha256(
                    baseline_audit["assumptions"].encode()
                ).hexdigest(),
                "target_sha256": hashlib.sha256(
                    target_audit["assumptions"].encode()
                ).hexdigest(),
            },
            "toolchain": self.adapter.versions(),
            "snapshot": {
                "activation": _sha256(project.activation_path),
                "contract": _sha256(project.contract_path),
                "clients": {
                    item.logical_module: item.expected_sha256
                    for item in project.clients
                },
                "sources": {
                    str(item.relative_path): item.expected_sha256
                    for item in project.files
                },
            },
            "commands": [
                *(list(item.args) for item in baseline_compilations),
                *(list(item.args) for item in target_compilations),
                *(list(item.args) for item in kernel_checks),
                *(list(item.args) for item in client_compilations),
            ],
            "gates": gates,
            "verification_scope": f"project_verified: {project.case_id} as one project",
            "reference_solution_accessed": False,
        }
        generated_hashes = {
            str(path.relative_to(workspace.staging)): _sha256(path)
            for path in sorted(workspace.staging.rglob("*"))
            if path.is_file()
        }
        manifest = GenerationManifest.create(
            case_id=project.case_id,
            contract_sha256=_sha256(project.contract_path),
            profile_sha256=hashlib.sha256(project.profile.encode()).hexdigest(),
            environment={**self.adapter.versions(),
                         **({"native_installation_sha256": native_plan.toolchain_sha256,
                             "native_lock_sha256": native_plan.lock_sha256} if native else {})},
            dependencies=external_artifacts,
            inputs={
                str(item.relative_path): item.expected_sha256
                for item in project.files
            },
            generated=generated_hashes,
            clients={
                item.logical_module: item.expected_sha256
                for item in project.clients
            },
            checker={"name": "rocq-cli", "version": "module-reuse-v1",
                     **({"native_codec": "native-term-v2", "native_gates_sha256": _digest(gates)}
                        if native else {}),
                     "implementation_sha256": _digest({
                         path.name: _sha256(path) for path in Path(__file__).parent.glob("*.py")
                     })},
        )
        result["generation"] = manifest.as_dict()
        if native:
            result["native"] = native_evidence
        scope = OutcomeScope(
            _digest({"inputs": manifest.inputs, "dependencies": manifest.dependencies,
                     "environment": manifest.environment, "clients": manifest.clients}),
            manifest.contract_sha256, project.profile,
        )

        def verify_publication():
            if self.stop_controller is not None:
                self.stop_controller.guard_publication(
                    run_root / "quarantine", scope, workspace.staging,
                    {"generation": manifest.as_dict(), "gates": gates},
                )
            if self.budget is not None:
                self.budget.check()

        finalization_started = self.budget.clock() if self.budget is not None else 0.0
        published = atomic_publish(
            workspace.staging,
            run_root / "publication",
            manifest,
            before_commit=verify_publication,
            evidence={
                "gates": gates,
                "verification_scope": result["verification_scope"],
                "classical_dependency": result["classical_dependency"],
                "inventory": result["inventory"],
                "file_dependencies": result["file_dependencies"],
                **({"native": native_evidence} if native else {}),
            },
        )
        workspace.accepted.symlink_to(
            Path("publication/current/accepted"), target_is_directory=True
        )
        result["receipt"] = "publication/current/receipt.json"
        if self.budget is not None:
            self.budget.record_stage("finalization", finalization_started)
        (run_root / "result.json").write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n"
        )
        journal.append("TERMINAL", {"status": "VERIFIED"})
        return result
