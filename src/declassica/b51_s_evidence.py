"""Immutable, input-bound local run records for B51-S development trials."""

from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
from uuid import uuid4


def _digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record_run(
    root: Path,
    label: str,
    command: list[str],
    workdir: Path,
    lock: Path,
    inputs: list[Path],
    implementation_commit: str,
    *,
    run_id: str | None = None,
    timeout_seconds: int = 120,
    environment: dict[str, str] | None = None,
) -> Path:
    """Run once and retain its output; an existing run ID is never reused."""
    if not command or not label or not implementation_commit:
        raise ValueError("run command, label and implementation commit are required")
    lock = lock.resolve(strict=True)
    workdir = workdir.resolve(strict=True)
    input_bytes = {str(path.resolve(strict=True)): path.read_bytes() for path in inputs}
    input_digests = {path: hashlib.sha256(data).hexdigest()
                     for path, data in input_bytes.items()}
    if run_id is None:
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        run_id = f"{stamp}-{uuid4().hex[:12]}"
    if not run_id or any(c not in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_" for c in run_id):
        raise ValueError("unsafe run ID")
    root.mkdir(parents=True, exist_ok=True)
    run = root / run_id
    run.mkdir(exist_ok=False)
    snapshots = {}
    (run / "inputs").mkdir()
    for index, (path, data) in enumerate(input_bytes.items()):
        relative = f"inputs/{index:02d}-{Path(path).name}"
        with (run / relative).open("xb") as handle:
            handle.write(data)
        snapshots[path] = relative
    with (run / "toolchain.lock").open("xb") as handle:
        handle.write(lock.read_bytes())
    started = datetime.now(timezone.utc).isoformat()
    try:
        completed = subprocess.run(command, cwd=workdir, capture_output=True,
                                   text=True, timeout=timeout_seconds, check=False,
                                   env=environment)
        code = completed.returncode
        stdout, stderr = completed.stdout, completed.stderr
        result = "PASS" if code == 0 else "FAILED"
    except subprocess.TimeoutExpired as error:
        code = None
        stdout = error.stdout or b""
        stderr = error.stderr or b""
        if isinstance(stdout, bytes):
            stdout = stdout.decode("utf-8", errors="replace")
        if isinstance(stderr, bytes):
            stderr = stderr.decode("utf-8", errors="replace")
        result = "TIMEOUT"
    except OSError as error:
        code = None
        stdout, stderr = "", f"{type(error).__name__}: {error}\n"
        result = "LAUNCH_ERROR"
    with (run / "stdout.log").open("x", encoding="utf-8") as handle:
        handle.write(stdout)
    with (run / "stderr.log").open("x", encoding="utf-8") as handle:
        handle.write(stderr)
    manifest = {
        "schema": "b51-s-run-v1",
        "run_id": run_id,
        "label": label,
        "implementation_commit": implementation_commit,
        "toolchain_lock": {"path": str(lock), "sha256": _digest(lock)},
        "inputs": input_digests,
        "input_snapshots": snapshots,
        "command": command,
        "workdir": str(workdir),
        "environment_sha256": hashlib.sha256(json.dumps(environment or {}, sort_keys=True).encode()).hexdigest(),
        "started_utc": started,
        "ended_utc": datetime.now(timezone.utc).isoformat(),
        "timeout_seconds": timeout_seconds,
        "exit_code": code,
        "result": result,
        "stdout_sha256": _digest(run / "stdout.log"),
        "stderr_sha256": _digest(run / "stderr.log"),
    }
    with (run / "manifest.json").open("x", encoding="utf-8") as handle:
        json.dump(manifest, handle, indent=2, sort_keys=True)
        handle.write("\n")
    return run
