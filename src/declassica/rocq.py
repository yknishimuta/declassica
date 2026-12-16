from __future__ import annotations

import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Mapping

from .budget import RunBudget, run_command
from .graph import DeclarationId
from .isolation import compiler_process, require_active_toolchain, require_compile_source, require_run_destination


@dataclass(frozen=True)
class Toolchain:
    prefix: Path
    expected: Mapping[str, str]
    kernel_flags: tuple[str, ...]
    isolated: bool = False

    @classmethod
    def from_lock(cls, path: Path) -> "Toolchain":
        data = json.loads(path.read_text())
        require_active_toolchain(Path(data["prefix"]))
        return cls(
            prefix=Path(data["prefix"]),
            expected={key: data[key] for key in ("rocq", "ocaml", "dune")},
            kernel_flags=tuple(data["kernel_flags"]),
            isolated=data.get("isolated", False),
        )

    @property
    def bin(self) -> Path:
        return self.prefix / "bin"

    @property
    def corelib(self) -> Path:
        return self.prefix / "lib/coq/theories"

    @property
    def stdlib(self) -> Path:
        return self.prefix / "lib/coq/user-contrib/Stdlib"

    def environment(self) -> dict[str, str]:
        env = dict(os.environ)
        if self.isolated:
            for name in ("COQPATH", "ROCQPATH", "COQLIB", "ROCQ_LIB", "COQCORELIB",
                         "ROCQ_CORELIB", "COQPLUGINPATH", "CAML_LD_LIBRARY_PATH"):
                env.pop(name, None)
        env["PATH"] = os.pathsep.join((str(self.bin), "/usr/bin", "/bin"))
        env["OCAMLPATH"] = str(self.prefix / "lib")
        env["CAML_LD_LIBRARY_PATH"] = os.pathsep.join(
            (
                str(self.prefix / "lib/stublibs"),
                str(self.prefix / "lib/ocaml/stublibs"),
                str(self.prefix / "lib/ocaml"),
            )
        )
        return env


@dataclass(frozen=True)
class FileDependencyResult:
    dependencies: Mapping[Path, tuple[Path, ...]]
    order: tuple[Path, ...]
    origin: str = "rocq dep"
    external_artifacts: tuple[Path, ...] = ()


@dataclass(frozen=True)
class CompiledReference:
    source: DeclarationId | None
    target: DeclarationId
    start: int
    end: int
    origin: str = "compiled .glob"


@dataclass(frozen=True)
class DeclarationInspection:
    qualified_id: str
    about: str
    assumptions: str
    type_evidence: str = "Rocq About; printed representation"
    kernel_convertibility_claimed: bool = False


class RocqCliAdapter:
    """Narrow, auditable Rocq CLI boundary used by the M0 pipeline."""

    def __init__(self, toolchain: Toolchain, budget: RunBudget | None = None, *,
                 working_directory: Path | None = None, recursive_project: bool = False):
        self.toolchain = toolchain
        self.budget = budget
        self.working_directory = working_directory
        self.recursive_project = recursive_project

    def _run(self, args: list[str], *, stdin: str | None = None,
             write_root: Path | None = None) -> subprocess.CompletedProcess[str]:
        env = self.toolchain.environment()
        cwd = self.working_directory
        if write_root is None and cwd is not None and len(args) > 1 and args[1] in {"check", "repl", "dep"}:
            write_root = cwd
        if write_root is not None:
            cwd = require_run_destination(write_root, (self.toolchain.prefix,))
            args, env = compiler_process(args, root=cwd, env=env)
        if self.budget is not None:
            return run_command(
                args,
                budget=self.budget,
                stdin=stdin,
                env=env,
                cwd=cwd,
            )
        return subprocess.run(
            args,
            input=stdin,
            text=True,
            capture_output=True,
            env=env,
            cwd=cwd,
            check=False,
        )

    def _load_path(
        self,
        physical_root: Path,
        logical_root: str,
        extra_load_paths: tuple[tuple[Path, str], ...] = (),
    ) -> list[str]:
        args = [
            *self.toolchain.kernel_flags,
            "-Q",
            str(self.toolchain.corelib),
            "Corelib",
        ]
        if not self.recursive_project:
            args.extend(("-Q", str(physical_root), logical_root))
        for physical, logical in extra_load_paths:
            args.extend(("-Q", str(physical), logical))
        if self.recursive_project:
            args.extend(("-R", str(physical_root), logical_root))
        return args

    def versions(self) -> dict[str, str]:
        rocq = self._run([str(self.toolchain.bin / "rocq"), "--version"])
        ocaml = self._run([str(self.toolchain.bin / "ocamlc"), "-version"])
        dune = self._run([str(self.toolchain.bin / "dune"), "--version"])
        if any(result.returncode for result in (rocq, ocaml, dune)):
            raise RuntimeError("fixed toolchain is not executable")
        match = re.search(r"version ([0-9.]+)", rocq.stdout)
        if not match:
            raise RuntimeError(f"unexpected Rocq version output: {rocq.stdout!r}")
        rocq_version = match.group(1)
        # The 9.2.0 distribution displays 9.2. Its exact opam package and
        # executable are independently bound by the isolated installation lock.
        if self.toolchain.isolated and rocq_version == "9.2":
            rocq_version = "9.2.0"
        observed = {
            "rocq": rocq_version,
            "ocaml": ocaml.stdout.strip(),
            "dune": dune.stdout.strip(),
        }
        mismatches = {
            key: {"expected": self.toolchain.expected[key], "observed": value}
            for key, value in observed.items()
            if self.toolchain.expected[key] != value
        }
        if mismatches:
            raise RuntimeError(f"fixed toolchain version mismatch: {mismatches}")
        return observed

    def compile(
        self,
        source: Path,
        physical_root: Path,
        logical_root: str,
        *,
        extra_load_paths: tuple[tuple[Path, str], ...] = (),
    ) -> subprocess.CompletedProcess[str]:
        return self.compile_in_workspace(source, physical_root,
                                         self._load_path(physical_root, logical_root, extra_load_paths))

    def compile_in_workspace(self, source: Path, root: Path, flags: list[str], *,
                             write_root: Path | None = None) -> subprocess.CompletedProcess[str]:
        require_active_toolchain(self.toolchain.prefix)
        path = require_compile_source(source.absolute(), root, (self.toolchain.prefix,))
        workspace = write_root or root
        if write_root is None and self.working_directory is not None:
            if root.resolve().is_relative_to(self.working_directory.resolve()):
                workspace = self.working_directory
        if not root.resolve().is_relative_to(workspace.resolve()):
            raise ValueError("compiler source root escapes the run workspace")
        return self._run([str(self.toolchain.bin / "rocq"), "c", "-q", *flags, str(path)],
                         write_root=workspace)

    def _workspace(self, root: Path) -> Path:
        if self.working_directory is not None and root.resolve().is_relative_to(self.working_directory.resolve()):
            return self.working_directory
        return root

    def query(
        self,
        physical_root: Path,
        logical_root: str,
        commands: str,
        *,
        extra_load_paths: tuple[tuple[Path, str], ...] = (),
    ) -> subprocess.CompletedProcess[str]:
        result = self._run(
            [
                str(self.toolchain.bin / "rocq"),
                "repl",
                "-q",
                *self._load_path(physical_root, logical_root, extra_load_paths),
            ],
            stdin=commands, write_root=self._workspace(physical_root),
        )
        if "Error:" in result.stdout or "Error:" in result.stderr:
            return subprocess.CompletedProcess(result.args, 1, result.stdout, result.stderr)
        return result

    def compile_with_ambient_stdlib(
        self, source: Path, physical_root: Path, logical_root: str
    ) -> subprocess.CompletedProcess[str]:
        return self.compile_in_workspace(source, physical_root, ["-Q", str(physical_root), logical_root])

    def query_with_ambient_stdlib(
        self, physical_root: Path, logical_root: str, commands: str
    ) -> subprocess.CompletedProcess[str]:
        result = self._run(
            [
                str(self.toolchain.bin / "rocq"),
                "repl",
                "-q",
                "-Q",
                str(physical_root),
                logical_root,
            ],
            stdin=commands, write_root=self._workspace(physical_root),
        )
        if "Error:" in result.stdout or "Error:" in result.stderr:
            return subprocess.CompletedProcess(result.args, 1, result.stdout, result.stderr)
        return result

    def check(
        self,
        physical_root: Path,
        logical_root: str,
        module: str,
        *,
        extra_load_paths: tuple[tuple[Path, str], ...] = (),
    ) -> subprocess.CompletedProcess[str]:
        return self._run(
            [
                str(self.toolchain.bin / "rocq"),
                "check",
                "-silent",
                *self._load_path(physical_root, logical_root, extra_load_paths),
                module,
            ], write_root=self._workspace(physical_root),
        )

    def check_many(
        self,
        physical_root: Path,
        logical_root: str,
        modules: tuple[str, ...],
        *,
        extra_load_paths: tuple[tuple[Path, str], ...] = (),
    ) -> subprocess.CompletedProcess[str]:
        if not modules:
            raise ValueError("kernel checker requires at least one module")
        return self._run(
            [
                str(self.toolchain.bin / "rocq"),
                "check",
                "-silent",
                *self._load_path(physical_root, logical_root, extra_load_paths),
                *modules,
            ], write_root=self._workspace(physical_root),
        )

    def file_dependencies(
        self,
        sources: tuple[Path, ...],
        physical_root: Path,
        logical_root: str,
        *,
        extra_load_paths: tuple[tuple[Path, str], ...] = (),
        ambient_stdlib: bool = False,
    ) -> FileDependencyResult:
        resolved_sources = tuple(source.resolve() for source in sources)
        load_path = (
            ["-Q", str(physical_root), logical_root]
            if ambient_stdlib
            else self._load_path(physical_root, logical_root, extra_load_paths)
        )
        base = [str(self.toolchain.bin / "rocq"), "dep", *load_path]
        workspace = self._workspace(physical_root)
        dependency_run = self._run([*base, *(str(path) for path in resolved_sources)], write_root=workspace)
        if dependency_run.returncode:
            raise RuntimeError(
                f"rocq dep failed:\n{dependency_run.stdout}\n{dependency_run.stderr}"
            )
        sort_run = self._run(
            [*base, "-sort", *(str(path) for path in resolved_sources)], write_root=workspace,
        )
        if sort_run.returncode:
            raise RuntimeError(
                f"rocq dep -sort failed:\n{sort_run.stdout}\n{sort_run.stderr}"
            )

        by_vo = {path.with_suffix(".vo"): path for path in resolved_sources}
        dependencies: dict[Path, tuple[Path, ...]] = {
            path: () for path in resolved_sources
        }
        external_artifacts: set[Path] = set()
        for line in dependency_run.stdout.splitlines():
            if ":" not in line:
                continue
            targets, prerequisites = line.split(":", 1)
            target_vo = next(
                (Path(item).resolve() for item in targets.split() if item.endswith(".vo")),
                None,
            )
            if target_vo not in by_vo:
                continue
            source = by_vo[target_vo]
            local = []
            for item in prerequisites.split():
                if not item.endswith(".vo"):
                    continue
                dependency = by_vo.get(Path(item).resolve())
                if dependency is not None and dependency != source:
                    local.append(dependency)
                elif dependency is None:
                    artifact = Path(item).resolve()
                    if artifact.is_file():
                        external_artifacts.add(artifact)
            dependencies[source] = tuple(dict.fromkeys(local))

        sorted_paths = tuple(
            Path(item).resolve()
            for item in sort_run.stdout.split()
            if item.endswith(".v") and Path(item).resolve() in resolved_sources
        )
        if set(sorted_paths) != set(resolved_sources) or len(sorted_paths) != len(resolved_sources):
            raise RuntimeError("rocq dep -sort did not return every project source")
        return FileDependencyResult(
            dependencies=dependencies,
            order=sorted_paths,
            external_artifacts=tuple(sorted(external_artifacts)),
        )

    def compiled_references(self, glob_path: Path) -> tuple[CompiledReference, ...]:
        if not glob_path.is_file():
            raise FileNotFoundError(glob_path)
        module = ""
        current: DeclarationId | None = None
        references: list[CompiledReference] = []
        declaration_line = re.compile(
            r"^(?:def|prf|ind|constr|class|inst|scheme)\s+\d+:\d+\s+<>\s+(\S+)"
        )
        reference_line = re.compile(
            r"^R(\d+):(\d+)\s+(\S+)\s+<>\s+(\S+)\s+(\S+)"
        )
        for line in glob_path.read_text().splitlines():
            if line.startswith("F"):
                module = line[1:].strip()
                continue
            declaration = declaration_line.match(line)
            if declaration:
                current = DeclarationId(module, declaration.group(1))
                continue
            reference = reference_line.match(line)
            if not reference:
                continue
            start, end, target_module, name, reference_kind = reference.groups()
            if reference_kind == "var" or name.startswith("::"):
                continue
            references.append(
                CompiledReference(
                    source=current,
                    target=DeclarationId(target_module, name),
                    start=int(start),
                    end=int(end),
                )
            )
        return tuple(references)

    def inspect_declaration(
        self,
        physical_root: Path,
        logical_root: str,
        *,
        module: str,
        declaration: str,
        extra_load_paths: tuple[tuple[Path, str], ...] = (),
    ) -> DeclarationInspection:
        about = self.query(
            physical_root,
            logical_root,
            f"Require {module}.\n"
            "Set Printing Universes.\n"
            "Set Printing All.\n"
            f"About {declaration}.\n",
            extra_load_paths=extra_load_paths,
        )
        if about.returncode:
            raise RuntimeError(
                f"Rocq About failed for {declaration}:\n{about.stdout}\n{about.stderr}"
            )
        assumptions = self.query(
            physical_root,
            logical_root,
            f"Require {module}.\nPrint Assumptions {declaration}.\n",
            extra_load_paths=extra_load_paths,
        )
        if assumptions.returncode:
            raise RuntimeError(
                "Rocq Print Assumptions failed for "
                f"{declaration}:\n{assumptions.stdout}\n{assumptions.stderr}"
            )
        return DeclarationInspection(
            qualified_id=declaration,
            about=about.stdout,
            assumptions=assumptions.stdout,
        )

    def print_proof(
        self, physical_root: Path, logical_root: str, *, module: str,
        declaration: str, extra_load_paths: tuple[tuple[Path, str], ...] = (),
    ) -> str:
        """Return Rocq's printed body, including available opaque proof bodies."""
        qualified = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+")
        if not qualified.fullmatch(module) or not qualified.fullmatch(declaration):
            raise ValueError("module and declaration must be qualified Rocq identifiers")
        result = self.query(
            physical_root, logical_root,
            f"Require {module}.\nSet Printing Universes.\nSet Printing All.\nPrint {declaration}.\n",
            extra_load_paths=extra_load_paths,
        )
        if result.returncode or not re.search(r"(?m)^\S+\s*=", result.stdout):
            raise RuntimeError(f"Rocq did not print a body for {declaration}")
        return result.stdout
