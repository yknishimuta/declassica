"""Ownership checks for Rocq compiler inputs and fresh run outputs."""
from __future__ import annotations

import json
import os
import sys
from pathlib import Path


def require_active_toolchain(prefix: Path) -> None:
    if ".rocq92-switch" in prefix.resolve().parts:
        raise ValueError("the incident-affected .rocq92-switch is quarantined; select the recovery lock")


def require_run_destination(output: Path, protected: tuple[Path, ...]) -> Path:
    if output.is_symlink():
        raise ValueError("run output must not be a symlink")
    resolved = output.resolve()
    for parent in (resolved, *resolved.parents):
        if (parent / "receipt.json").is_file() or (parent / "current").is_symlink():
            raise ValueError(f"run output lies in a published generation: {parent}")
    for path in protected:
        barrier = path.resolve()
        if resolved.is_relative_to(barrier) or barrier.is_relative_to(resolved):
            raise ValueError(f"run output overlaps a protected path: {barrier}")
    return resolved


def require_compile_source(source: Path, root: Path, protected: tuple[Path, ...]) -> Path:
    root = root.resolve(strict=True)
    if not source.is_absolute():
        source = root / source
    path = source.resolve(strict=True)
    require_run_destination(root, protected)
    if source.suffix != ".v" or not path.is_file() or not path.is_relative_to(root):
        raise ValueError(f"compiler input is outside its run source root: {source}")
    if source.is_symlink() or path.stat().st_nlink != 1:
        raise ValueError(f"compiler input must be an owned regular file: {source}")
    for output in (*[path.with_suffix(ext) for ext in (".vo", ".vos", ".vok", ".glob", ".vio")],
                   path.with_name(f".{path.stem}.aux")):
        if output.is_symlink() or (output.exists() and (not output.is_file() or output.stat().st_nlink != 1)):
            raise ValueError(f"compiler artifact is not owned by the run: {output}")
    return path


def compiler_process(args: list[str], *, root: Path, env: dict[str, str]) -> tuple[list[str], dict[str, str]]:
    """Set run-local temp paths and optionally enforce writes via macOS sandbox-exec."""
    root = root.resolve(strict=True)
    temp = root / ".rocq-tmp"
    if temp.is_symlink() or temp.resolve().parent != root:
        raise ValueError("temporary directory escapes its run")
    temp.mkdir(exist_ok=True)
    env = {**env, **dict.fromkeys(("TMPDIR", "TMP", "TEMP"), str(temp))}
    policy = os.environ.get(
        "DECLASSICA_WRITE_SANDBOX", os.environ.get("DECLASSICALIZER_WRITE_SANDBOX", "paths")
    )
    if policy == "paths":
        return args, env
    if policy != "darwin" or sys.platform != "darwin":
        raise ValueError("requested write sandbox is unavailable on this host")
    profile = ('(version 1) (allow default) (deny file-write*) '
               f'(allow file-write* (subpath {json.dumps(str(root))}) (literal "/dev/null"))')
    return ["/usr/bin/sandbox-exec", "-p", profile, *args], env
