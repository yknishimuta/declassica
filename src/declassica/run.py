from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from uuid import uuid4


TERMINAL_STATUSES = {
    "VERIFIED",
    "INFEASIBLE_CERTIFIED",
    "INFEASIBLE_SUPPORTED",
    "UNKNOWN",
    "UNSUPPORTED",
    "CANCELLED",
    "INVALID_INPUT",
    "ERROR",
}


@dataclass(frozen=True)
class RunWorkspace:
    root: Path
    staging: Path
    accepted: Path
    diagnostics: Path
    events: Path

    @classmethod
    def create(cls, root: Path) -> "RunWorkspace":
        staging = root / "staging"
        accepted = root / "accepted"
        diagnostics = root / "diagnostics"
        for path in (staging, diagnostics):
            path.mkdir(parents=True, exist_ok=False)
        return cls(root, staging, accepted, diagnostics, root / "events.jsonl")


class EventJournal:
    """Append-only, single-writer journal with logical sequence numbers."""

    def __init__(self, path: Path):
        self.path = path
        self._next_sequence = 1
        if path.is_file():
            for line in path.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    self._next_sequence = max(
                        self._next_sequence,
                        int(json.loads(line)["sequence"]) + 1,
                    )

    def append(self, kind: str, payload: dict[str, object]) -> dict[str, object]:
        record = {
            "event_id": str(uuid4()),
            "sequence": self._next_sequence,
            "kind": kind,
            "payload": payload,
        }
        with self.path.open("a", encoding="utf-8") as stream:
            stream.write(json.dumps(record, sort_keys=True) + "\n")
        self._next_sequence += 1
        return record
