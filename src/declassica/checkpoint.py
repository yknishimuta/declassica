"""Durable checkpoints for one owned project run and its descendants."""
from __future__ import annotations

import json
import hashlib
import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable
from uuid import uuid4

from .finalizer import _digest, load_verified_receipt


def atomic_json(path: Path, payload: dict) -> None:
    scratch = path.with_name(f".{path.name}-{uuid4().hex}.tmp")
    try:
        with scratch.open("x", encoding="utf-8") as stream:
            json.dump(payload, stream, indent=2, sort_keys=True)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(scratch, path)
        directory = os.open(path.parent, os.O_RDONLY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        scratch.unlink(missing_ok=True)


def read_snapshot(path: Path) -> dict:
    data = json.loads(path.read_text())
    if data.pop("sha256", None) != _digest(data) or data.get("schema") != 1:
        raise ValueError("checkpoint checksum or version differs")
    return data


def verified_parent(path: Path, snapshot: dict):
    """Resolve the canonical publication and match it to the checkpoint locator."""
    verified = snapshot.get("verified_artifact")
    if snapshot.get("state") != "VERIFIED" or verified is None:
        return None
    if verified["receipt"] != "publication/current/receipt.json":
        raise ValueError("invalid verified checkpoint receipt locator")
    receipt = path / verified["receipt"]
    if "receipt_file_sha256" in verified and (
        hashlib.sha256(receipt.read_bytes()).hexdigest() != verified["receipt_file_sha256"]
    ):
        raise ValueError("checkpoint receipt file digest differs")
    manifest = load_verified_receipt(receipt)
    if manifest.generation_id != verified["generation"]:
        raise ValueError("checkpoint and verified generation disagree")
    bound = snapshot["binding"]
    if (manifest.contract_sha256 != bound.get("contract")
            or sorted(manifest.inputs.values()) != sorted(bound.get("source", {}).values())
            or sorted(manifest.clients.values()) != sorted(bound.get("clients", {}).values())):
        raise ValueError("checkpoint scope and published receipt disagree")
    if "module_paths" in bound and {
        name: bound["source"][module] for name, module in bound["module_paths"].items()
    } != manifest.inputs:
        raise ValueError("checkpoint module identities disagree with the receipt")
    if bound.get("profile") and (
        hashlib.sha256(bound["profile"][0].encode()).hexdigest() != manifest.profile_sha256
    ):
        raise ValueError("checkpoint profile differs from the receipt")
    return receipt, manifest


@dataclass
class Checkpoint:
    path: Path
    binding: dict
    obligations: list[str]
    parent: Path | None = None
    measure: Callable[[], dict] | None = field(default=None, repr=False)
    jobs: dict = field(default_factory=dict, init=False)
    reused: set[str] = field(default_factory=set, init=False)
    complete: set[str] = field(default_factory=set, init=False)
    invalidated_by: list[str] = field(default_factory=list, init=False)
    parent_digest: str | None = field(default=None, init=False)
    state: str = field(default="RUNNING", init=False)
    budget: dict = field(default_factory=dict, init=False)
    verified_artifact: dict | None = field(default=None, init=False)
    proposals: dict = field(default_factory=dict, init=False)
    reused_proposals: int = field(default=0, init=False)

    def __post_init__(self):
        if self.parent is not None:
            previous = read_snapshot(self.parent)
            self.parent_digest = _digest(previous)
            old = previous["binding"]
            self.invalidated_by = sorted(
                key for key in set(old) | set(self.binding)
                if key not in old or key not in self.binding
                or _digest(old[key]) != _digest(self.binding[key])
            )
            if not self.invalidated_by:
                self.jobs = previous["jobs"]
            # These are pure source-generation recipes. A source edit can
            # preserve an individual recipe, while proof/job evidence expires.
            if all(key in old and _digest(old[key]) == _digest(self.binding.get(key))
                   for key in ("transformer", "checker", "strategy", "contract")):
                self.proposals = previous.get("proposals", {})
        self.save()

    def save(self) -> None:
        data = {
            "schema": 1, "binding": self.binding, "parent_digest": self.parent_digest,
            "parent_checkpoint": str(self.parent.resolve()) if self.parent else None,
            "jobs": self.jobs, "invalidated_by": self.invalidated_by,
            "reused_jobs": sorted(self.reused), "completed": sorted(self.complete),
            "remaining": sorted(set(self.obligations) - self.complete),
            "untried_jobs": sorted(key for key, job in self.jobs.items()
                                  if job["state"] == "PENDING"),
            "state": self.state, "budget": self.budget or (self.measure() if self.measure else {}),
            "verified_artifact": self.verified_artifact,
            "proposals": self.proposals, "reused_proposals": self.reused_proposals,
        }
        atomic_json(self.path, {**data, "sha256": _digest(data)})

    def plan(self, candidates: dict[str, str]) -> None:
        for key, label in candidates.items():
            self.jobs.setdefault(key, {"label": label, "state": "PENDING"})
        self.save()

    def recall(self, key: str) -> dict | None:
        entry = self.jobs.get(key)
        if entry and entry["state"] in {"REJECTED", "COMPILED"}:
            self.reused.add(key)
            self.save()
            return entry
        return None

    def mark(self, key: str, state: str, reason: str, *, evidence=None) -> None:
        self.jobs[key].update(state=state, reason=reason, evidence=evidence)
        self.save()
