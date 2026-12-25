"""Prepare per-generation checker inputs without approving generator claims."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

from .selective_product_checker import CLIENTS, MODULES, SCHEMA, SELECTED


DATA = Path(__file__).resolve().parent / "data/selective_sets92"
REPO = Path(__file__).resolve().parents[2]
SELECTION = DATA / "selection.json"
PROFILE = DATA / "foundation-profile-r2.json"
ENVIRONMENT = "p06-r2-sets92-foundation-v3"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_new(path: Path, data: dict) -> None:
    with path.open("x") as stream:
        json.dump(data, stream, sort_keys=True, indent=2)
        stream.write("\n")


def freeze(generation: Path) -> dict:
    generation = generation.resolve(strict=True)
    if not generation.is_dir() or generation.is_symlink():
        raise ValueError("GENERATION_MISSING")
    manifest = json.loads((generation / "manifest.json").read_text())
    preflight = json.loads((generation / "preflight.json").read_text())
    selection = json.loads(SELECTION.read_text())
    derived = preflight["input"]
    stripped = json.loads(json.dumps(derived))
    for name in SELECTED:
        target = stripped["targets"][name]
        for field in ("original_audit_log", "original_audit_sha256"):
            target.pop(field, None)
    if (stripped != selection or manifest["selected"] != SELECTED
            or manifest["modules"] != MODULES or manifest["fixed_clients"] != CLIENTS
            or manifest["foundation_certification"] is None):
        raise ValueError("GENERATION_SELECTION_DRIFT")
    spec_path = generation / "verification-selection.json"
    write_new(spec_path, derived)
    sources = ["B65/CombinedClient.v", "B65/SelectedCard.v",
               "B65/SelectedCardClient.v", "B65/SelectedSincl.v",
               "B65/SelectedSinclClient.v",
               "Stdlib/Sets/Ensembles.v", "Stdlib/Sets/Finite_sets.v",
               "Stdlib/Sets/Powerset_facts.v"]
    source_hashes = {relative: sha(generation / relative) for relative in sources}
    stages = {}
    for name in SELECTED:
        record = manifest["candidate_graph_evidence"][name]
        label = record["audit_log"]
        short = name.rsplit(".", 1)[-1]
        if not re.fullmatch(rf"candidate-stage-[1-3]-audit-{re.escape(short)}\.log", label):
            raise ValueError("CANDIDATE_STAGE_PATH")
        path = generation / label
        if sha(path) != record["audit_sha256"]:
            raise ValueError("CANDIDATE_STAGE_HASH")
        stages[name] = {"path": str(path), "sha256": sha(path)}
    frozen = {
        "schema": "declassica.b66-frozen-check.v1",
        "input_spec": str(spec_path), "input_sha256": sha(spec_path),
        "selected": SELECTED, "mapping": manifest["mapping"],
        "modules": MODULES, "clients": CLIENTS,
        "source_hashes": source_hashes,
        "expected_stage_logs": stages,
        "baseline_commit": preflight["base_commit"],
        "generation": str(generation),
    }
    frozen_path = generation / "frozen-check.json"
    write_new(frozen_path, frozen)
    check_input = {
        "schema": SCHEMA,
        "pre_generation": {
            "selection": {"path": str(SELECTION.relative_to(REPO)),
                          "sha256": sha(SELECTION)},
            "environment_id": ENVIRONMENT,
        },
        "post_generation": {
            "frozen": {"path": str(frozen_path), "sha256": sha(frozen_path)},
            "foundation_profile": {"path": str(PROFILE.relative_to(REPO)),
                                   "sha256": sha(PROFILE)},
            "generation": str(generation), "manifest_sha256": sha(generation / "manifest.json"),
        },
    }
    write_new(generation / "p02-input.json", check_input)
    return check_input
