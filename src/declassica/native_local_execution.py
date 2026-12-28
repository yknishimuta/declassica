"""Opt-in native local proof execution using actual proof-state types.

AST tactic boundaries only propose sites. A successful proof-state compilation,
kernel readback and complete dependency graph are required to select a site.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path

from .b76_selection import Candidate, Details, Limits, LocalResult, choose
from .native_dependencies import read_dependency_graph
from .native_materialize import (MaterializationError, NativeDeclaration, ProofSpan,
                                 read_declaration, replace_proofs)
from .native_protocol import digest
from .native_subproof import read_goal, read_replacement


class LocalExecutionError(ValueError):
    pass


@dataclass(frozen=True)
class LocalProposal:
    source: bytes
    expected: NativeDeclaration
    start: int
    end: int
    selection: object
    goal_sha256: str
    local_term_sha256: str
    added_modules: tuple[str, ...]


def merge_replays(source: bytes, whole_updates: list[tuple],
                  local_updates: list[LocalProposal]) -> bytes:
    """Apply independently validated proof replacements at original source offsets."""
    patches: list[tuple[int, int, bytes]] = []
    for update in whole_updates:
        span = update[0]
        replay = replace_proofs(source, [update])
        tail = len(source) - span.end
        patches.append((span.start, span.end,
                        replay[span.start:len(replay)-tail if tail else len(replay)]))
    for proposal in local_updates:
        start, end = proposal.start, proposal.end
        if (not 0 <= start < end <= len(source)
                or source[:start] != proposal.source[:start]
                or source[end:] != (proposal.source[-(len(source)-end):]
                                    if len(source) > end else b"")):
            raise LocalExecutionError("NATIVE_LOCAL_SOURCE_DRIFT")
        tail = len(source) - end
        patches.append((start, end,
                        proposal.source[start:len(proposal.source)-tail if tail else len(proposal.source)]))
    last = len(source)
    result = source
    for start, end, value in sorted(patches, reverse=True):
        if end > last:
            raise LocalExecutionError("NATIVE_LOCAL_OVERLAPPING_REPLAY")
        result = result[:start] + value + result[end:]
        last = start
    return result


_OBSERVER = '''From Ltac2 Require Import Ltac2 String.
Declare ML Module "declassica_b22.transport".
Ltac2 @ external capture_goal : string -> unit := "declassica_b22.transport" "capture_goal".
Ltac2 @ external inline_goal : string -> constr -> constr := "declassica_b22.transport" "inline_goal".
'''

_REPLACEMENT = (b'ltac2:(capture_goal "local"; let g := Control.goal () in '
                b'let candidate := constr:(ltac:(b75_local_branch_synthesize) : $g) in '
                b'let transported := inline_goal "local" candidate in '
                b'Control.refine (fun () => transported)).\n')
_PROJECT_REPLACEMENT = (b'ltac2:(capture_goal "local"; let g := Control.goal () in '
                        b'let candidate := ProjectLocal.ProjectLocal.synthesize g 18000 in '
                        b'let transported := inline_goal "local" candidate in '
                        b'Control.refine (fun () => transported)).\n')


def ast_suffixes(source: bytes, span: ProofSpan, ast_log: str, *, limit: int) -> tuple[int, ...]:
    if (limit < 1 or digest(source) != span.source_sha256 or
            not 0 <= span.start < span.end <= len(source)):
        raise LocalExecutionError("NATIVE_LOCAL_AST_INPUT")
    starts = []
    for line in ast_log.splitlines():
        parts = line.split()
        if len(parts) != 5 or parts[:3] != ["DECLASSICA_NATIVE_SPAN", "tactic", "-"]:
            continue
        try:
            start, end = map(int, parts[3:])
        except ValueError as error:
            raise LocalExecutionError("NATIVE_LOCAL_AST_RECORD") from error
        if span.start <= start < end <= span.end:
            starts.append(start)
    if len(starts) != len(set(starts)):
        raise LocalExecutionError("NATIVE_LOCAL_AST_DUPLICATE")
    return tuple(sorted(starts, reverse=True)[:limit])


def _nodes(value) -> int:
    return 1 + sum(_nodes(part) for part in value) if type(value) is tuple else 1


def solver_applicable(original: NativeDeclaration) -> bool:
    """Cheap typed signature filter for the existing cardinal relation solver."""
    def count(tree, tag, canonical):
        if type(tree) is not tuple:
            return 0
        own = int(len(tree) > 2 and tree[0] == tag and tree[2] == canonical)
        return own + sum(count(part, tag, canonical) for part in tree)
    typ = original.public_type.tree
    return (count(typ, "ind", "Stdlib.Sets.Finite_sets.cardinal") >= 2
            and count(typ, "ind", "Corelib.Init.Logic.eq") >= 1)


def execute_local(engine, source: bytes, module: str, declaration: str,
                  original: NativeDeclaration, span: ProofSpan, ast_log: str,
                  work: Path, budget, *, candidate_limit: int = 16,
                  project_root: Path | None = None, logical_root: str | None = None,
                  stdlib_root: Path | None = None) -> LocalProposal | None:
    """Generate a typed candidate from the original source, never from a saved proof.

    The caller must still compile the returned final source in its target
    generation and compare the actual opaque body against ``expected``.
    """
    if (work.exists() or declaration != original.canonical or
            declaration.rsplit(".", 1)[0] != module or
            "." not in module or span.section_context_unknown):
        raise LocalExecutionError("NATIVE_LOCAL_INPUT")
    project_mode = project_root is not None
    if (project_mode and (logical_root is None or not project_root.is_dir()
                          or not module.startswith(logical_root + ".")
                          or stdlib_root is None or not stdlib_root.is_dir())):
        raise LocalExecutionError("NATIVE_LOCAL_PROJECT_ORIGIN")
    if not project_mode and not solver_applicable(original):
        return None
    starts = ast_suffixes(source, span, ast_log, limit=candidate_limit)
    if not starts:
        return None
    work.mkdir(parents=True)
    observer = work / "NativeObserver"
    observer.mkdir()
    enable = observer / "Enable.v"
    enable.write_text(_OBSERVER)
    tc = engine.toolchain
    # The generator's fixed source environment includes the B31/B55 search
    # modules.  The final target is compiled separately against the filtered
    # project environment; only its actual dependency graph is admissible.
    stdlib = tc.stdlib
    if not project_mode and module.startswith("Stdlib."):
        stdlib = work / "fixed-stdlib"
        own = Path(*module.split(".")[1:]).with_suffix(".vo")
        for fixed in tc.stdlib.rglob("*.vo"):
            relative = fixed.relative_to(tc.stdlib)
            if relative == own:
                continue
            target = stdlib / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(fixed)
    common = ("-boot", "-Q", str(tc.corelib), "Corelib", "-Q", str(stdlib), "Stdlib",
              *engine.load_paths, "-Q", str(observer), "NativeObserver")
    result = engine.run([tc.bin / "rocq", "c", "-q", *common, enable],
                        budget=budget, work=work, label="enable-local-observer")
    if result.returncode:
        raise LocalExecutionError("NATIVE_LOCAL_OBSERVER")
    namespace, basename = module.rsplit(".", 1)
    if not basename.isidentifier():
        raise LocalExecutionError("NATIVE_LOCAL_MODULE")
    descriptors = (Candidate(f"ast-{start}", digest(source[start:span.end]), 0, 1,
                             span.end - start) for start in starts)
    accepted = {}

    def local_check(item: Candidate) -> LocalResult:
        budget.consume_candidate(f"local:{declaration}:{item.identity}")
        start = int(item.identity.removeprefix("ast-"))
        directory = work / item.identity
        directory.mkdir()
        source_root = directory / "source"
        source_root.mkdir()
        if project_mode:
            relative = Path(*module.removeprefix(logical_root + ".").split("."))
            if not relative.parts or not all(part.isidentifier() for part in relative.parts):
                raise LocalExecutionError("NATIVE_LOCAL_PROJECT_MODULE")
            for fixed in project_root.rglob("*.vo"):
                if fixed.is_symlink():
                    raise LocalExecutionError("NATIVE_LOCAL_PROJECT_ARTIFACT_LINK")
                dependency = fixed.relative_to(project_root)
                if dependency == relative.with_suffix(".vo"):
                    continue
                target = source_root / dependency
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(fixed)
            path = source_root / relative.with_suffix(".v")
            path.parent.mkdir(parents=True, exist_ok=True)
            replacement = _PROJECT_REPLACEMENT
            source_namespace = logical_root
            solver_module = "B81.ProjectLocal"
        else:
            path = source_root / f"{basename}.v"
            replacement = _REPLACEMENT
            source_namespace = namespace
            solver_module = "B75.LocalBranchSynthesis"
        path.write_bytes(source[:start] + replacement + source[span.end:])
        flags = (*common, "-Q", str(source_root), source_namespace,
                 "-require-import", "NativeObserver.Enable",
                 "-require-import", solver_module)
        result = engine.run([tc.bin / "rocq", "c", "-q", *flags, path],
                            budget=budget, work=directory, label="candidate")
        if result.returncode:
            return LocalResult(False, False, False, False, False, None, None,
                               "SOURCE_GOAL_OR_SOLVER_REJECTED", local_typechecks=1)
        log = (directory / "candidate.log").read_text()
        try:
            goal = read_goal(log, "local")
            replacement = read_replacement(log, "local", goal,
                                           allow_constraint_growth=project_mode)
        except MaterializationError:
            return LocalResult(False, False, False, False, False, None, None,
                               "TYPED_CAPTURE_REJECTED", local_typechecks=1)
        audit = directory / "audit"
        audit.mkdir()
        inspection = audit / "Inspection.v"
        module_import = (f'Require {module}.\n' if project_mode
                         else f'From {namespace} Require Import {basename}.\n')
        inspection.write_text(
            'From Ltac2 Require Import Ltac2 String.\n'
            'Declare ML Module "declassica_b22.transport".\n'
            'Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := '
            '"declassica_b22.transport" "emit".\n'
            'Ltac2 @ external dependency_graph : constr -> unit := '
            '"declassica_b22.transport" "dependency_graph".\n'
            + module_import
            + f'Goal True. emit "expected" constr:({declaration}) '
            f'constr:({declaration}) false; dependency_graph constr:({declaration}); '
            'exact I. Qed.\n')
        result = engine.run([tc.bin / "rocq", "c", "-q", *flags,
                             "-Q", str(audit), "NativeLocalAudit", inspection],
                            budget=budget, work=directory, label="expected-readback")
        if result.returncode:
            return LocalResult(False, False, False, False, False, None, None,
                               "EXPECTED_READBACK_REJECTED", local_typechecks=1)
        try:
            expected_log = (directory / "expected-readback.log").read_text()
            expected = read_declaration(expected_log, "expected")
            graph = read_dependency_graph(expected_log)
            clean = (graph["budget_complete"] and graph["root"] == declaration
                     and not graph["classical_paths"] and not graph["other_assumption_paths"]
                     and not any(status in {"assumption", "unavailable", "primitive",
                                            "section_variable"} for status in graph["nodes"].values())
                     and not any(ref.canonical.startswith(("B31.", "B75.", "B81."))
                                 for ref in expected.body.references))
            interface = expected.public_type.tree == original.public_type.tree
            universe = expected.constraints == original.constraints
        except (ValueError, MaterializationError, KeyError):
            return LocalResult(False, False, False, False, False, None, None,
                               "EXPECTED_EVIDENCE_REJECTED", local_typechecks=1)
        if clean and interface and universe:
            added = tuple(sorted({ref.user.rsplit(".", 1)[0]
                                  for ref in replacement.transported.references
                                  if ref.user.startswith("Stdlib.")
                                  and ref.user.rsplit(".", 1)[0] != module}
                                 - {ref.user.rsplit(".", 1)[0]
                                    for ref in original.body.references}))
            accepted[item.identity] = (start, goal, replacement, expected, added)
        return LocalResult(True, interface, universe, clean, True, 1, span.end - start,
                           "TYPED_LOCAL_CANDIDATE" if clean else "DEPENDENCY_REJECTED",
                           local_typechecks=1)

    def details(item: Candidate) -> Details:
        _, _, _, expected, _ = accepted[item.identity]
        old = {ref.canonical for ref in original.body.references}
        new = {ref.canonical for ref in expected.body.references}
        return Details(len(old ^ new), 0, _nodes(expected.body.tree))

    selected = choose(descriptors, local_check, details,
                      limits=Limits(candidate_limit, 1, budget.remaining))
    if selected.candidate is None:
        return None
    start, goal, replacement, expected, added = accepted[selected.candidate]
    final = source[:start] + ("exact (" + replacement.transported.gallina + ").\n").encode() + source[span.end:]
    return LocalProposal(final, expected, start, span.end, selected,
                         goal.goal.sha256, replacement.transported.sha256, added)
