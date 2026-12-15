from __future__ import annotations

import os
import re
import signal
import subprocess
import sys
import time
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Callable, Iterator, Mapping, Sequence


class BudgetFailure(RuntimeError):
    status = "ERROR"


class BudgetExceeded(BudgetFailure):
    status = "RUN_BUDGET_EXHAUSTED"


class CandidateBudgetExceeded(BudgetFailure):
    status = "UNKNOWN"


class CommandTimedOut(BudgetFailure):
    status = "CANDIDATE_TIMEOUT"


class RunCancelled(BudgetFailure):
    status = "CANCELLED"


class MemoryExhausted(BudgetFailure):
    status = "MEMORY_LIMIT_ALLOCATION_FAILURE"


class CancelToken:
    def __init__(self) -> None:
        self._cancelled = False

    def cancel(self) -> None:
        self._cancelled = True

    @property
    def cancelled(self) -> bool:
        return self._cancelled


@dataclass
class RunBudget:
    run_seconds: float
    command_seconds: float
    candidate_attempts: int
    clock: Callable[[], float] = time.monotonic
    cancel_token: CancelToken = field(default_factory=CancelToken)
    measure_memory: bool = False
    memory_bytes: int | None = None
    peak_memory_bytes: int | None = field(default=None, init=False)
    memory_samples: int = field(default=0, init=False)
    stage_seconds: dict[str, float] = field(default_factory=dict, init=False)
    candidate_attempt_count: int = field(default=0, init=False)
    candidate_ids: list[str] = field(default_factory=list, init=False)
    _started: float = field(init=False)

    def __post_init__(self) -> None:
        if self.run_seconds <= 0 or self.command_seconds <= 0:
            raise ValueError("time budgets must be positive")
        if self.candidate_attempts < 0:
            raise ValueError("candidate budget must be non-negative")
        if self.memory_bytes is not None:
            if self.memory_bytes <= 0:
                raise ValueError("memory limit must be positive")
            if not sys.platform.startswith("linux"):
                raise ValueError("address-space limits are supported only on Linux")
        self._started = self.clock()

    @property
    def elapsed(self) -> float:
        return max(0.0, self.clock() - self._started)

    @property
    def remaining(self) -> float:
        return max(0.0, self.run_seconds - self.elapsed)

    def check(self) -> None:
        if self.cancel_token.cancelled:
            raise RunCancelled("run was cancelled")
        if self.remaining <= 0:
            raise BudgetExceeded("run budget exhausted")

    def command_timeout(self) -> float:
        self.check()
        return min(self.command_seconds, self.remaining)

    def consume_candidate(self, candidate_id: str) -> None:
        self.check()
        if self.candidate_attempt_count >= self.candidate_attempts:
            raise CandidateBudgetExceeded(
                "shared candidate budget exhausted before " + candidate_id
            )
        self.candidate_attempt_count += 1
        self.candidate_ids.append(candidate_id)

    @contextmanager
    def stage(self, name: str) -> Iterator[None]:
        self.check()
        started = self.clock()
        try:
            yield
        finally:
            elapsed = max(0.0, self.clock() - started)
            self.stage_seconds[name] = self.stage_seconds.get(name, 0.0) + elapsed

    def record_stage(self, name: str, started: float) -> None:
        elapsed = max(0.0, self.clock() - started)
        self.stage_seconds[name] = self.stage_seconds.get(name, 0.0) + elapsed

    def memory_report(self) -> dict:
        return {
            "peak_memory_bytes": self.peak_memory_bytes,
            "memory_samples": self.memory_samples,
            "memory_measurement": (
                "max per-command RSS; not summed across workers" if self.memory_samples else
                "unavailable" if self.measure_memory else "not_requested"
            ),
            "memory_limit_bytes": self.memory_bytes,
            "memory_limit_kind": "Linux RLIMIT_AS" if self.memory_bytes is not None else None,
        }


def _peak_rss(stderr: str, platform: str) -> int | None:
    if platform != "darwin" and not platform.startswith("linux"):
        return None
    matches = re.findall(r"(?m)^declassicalizer-maxrss-bytes=(\d+)$", stderr)
    return int(matches[-1]) if matches else None


_MEASURE_CHILD = """\
import os, signal, sys
pid = os.posix_spawnp(sys.argv[1], sys.argv[1:], os.environ)
_, status, usage = os.wait4(pid, 0)
factor = 1 if sys.platform == 'darwin' else 1024
print(f'declassicalizer-maxrss-bytes={usage.ru_maxrss * factor}', file=sys.stderr, flush=True)
code = os.waitstatus_to_exitcode(status)
if code < 0:
    if -code not in (signal.SIGKILL, signal.SIGSTOP):
        signal.signal(-code, signal.SIG_DFL)
    os.kill(os.getpid(), -code)
raise SystemExit(code)
"""


def _terminate_process_group(process: subprocess.Popen[str]) -> None:
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=0.5)
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait(timeout=1)


def run_command(
    args: Sequence[str],
    *,
    budget: RunBudget,
    stdin: str | None = None,
    env: Mapping[str, str] | None = None,
    cwd: str | os.PathLike[str] | None = None,
) -> subprocess.CompletedProcess[str]:
    budget.check()
    remaining_before = budget.remaining
    timeout = budget.command_timeout()
    run_limited = remaining_before <= budget.command_seconds
    invocation = list(args)
    if budget.memory_bytes is not None:
        invocation = [sys.executable, "-c",
                      "import os, resource, sys\n"
                      "cap = int(sys.argv[1])\n"
                      "resource.setrlimit(resource.RLIMIT_AS, (cap, cap))\n"
                      "os.execvp(sys.argv[2], sys.argv[2:])",
                      str(budget.memory_bytes), *invocation]
    measured = (budget.measure_memory and hasattr(os, "wait4") and
                (sys.platform == "darwin" or sys.platform.startswith("linux")))
    if measured:
        invocation = [sys.executable, "-c", _MEASURE_CHILD, *invocation]
    process = subprocess.Popen(
        invocation,
        stdin=subprocess.PIPE if stdin is not None else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
        cwd=cwd,
        start_new_session=True,
    )
    deadline = time.monotonic() + timeout
    try:
        pending_input = stdin
        while True:
            budget.check()
            left = deadline - time.monotonic()
            if left <= 0:
                if run_limited:
                    raise BudgetExceeded("run budget exhausted during external command")
                raise CommandTimedOut(
                    f"external command exceeded {timeout:.3f}s per-command budget"
                )
            try:
                stdout, stderr = process.communicate(
                    input=pending_input, timeout=min(left, 0.1)
                )
                break
            except subprocess.TimeoutExpired:
                pending_input = None
    except (BudgetFailure, KeyboardInterrupt):
        _terminate_process_group(process)
        for stream in (process.stdin, process.stdout, process.stderr):
            if stream is not None:
                stream.close()
        raise
    budget.check()
    if measured:
        observed = _peak_rss(stderr, sys.platform)
        if observed is not None:
            budget.memory_samples += 1
            budget.peak_memory_bytes = max(budget.peak_memory_bytes or 0, observed)
    if (budget.memory_bytes is not None and process.returncode
            and re.search(r"Out of memory|Cannot allocate memory|MemoryError", stderr)):
        raise MemoryExhausted("allocation failed with the locked address-space limit active")
    return subprocess.CompletedProcess(
        args=list(args),
        returncode=process.returncode,
        stdout=stdout,
        stderr=stderr,
    )
