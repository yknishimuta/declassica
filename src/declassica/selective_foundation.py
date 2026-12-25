"""Known Sets foundation checks shared by research and product entry points."""

from __future__ import annotations

import json
from pathlib import Path

from declassica.selective_verification_core import Rejected, checked, digest, REPO


def check_foundation(frozen: dict, generation: Path, profile: dict) -> dict:
    """Bind a selected run to exactly the reviewed source and .vo artifacts."""
    if profile.get("schema") != "declassica.b72-known-foundation.v1":
        raise Rejected("FOUNDATION_PROFILE_SCHEMA")
    spec = json.loads(checked(REPO / frozen["input_spec"], frozen["input_sha256"]).read_text())
    if spec.get("toolchain_lock", {}).get("sha256") != profile.get("toolchain_lock_sha256"):
        raise Rejected("FOUNDATION_TOOLCHAIN_DRIFT")
    modules = profile.get("modules")
    if not isinstance(modules, dict) or set(frozen["modules"]) != set(modules):
        raise Rejected("FOUNDATION_SCOPE_UNRECOGNIZED")
    for logical, pin in modules.items():
        relative = logical.replace(".", "/")
        source = generation / (relative + ".v")
        artifact = generation / (relative + ".vo")
        if (frozen["source_hashes"].get(relative + ".v") != pin["source_sha256"]
                or spec["components"][logical]["sha256"] != pin["source_sha256"]):
            raise Rejected(f"FOUNDATION_SOURCE_ORIGIN:{logical}")
        checked(source, pin["source_sha256"])
        checked(artifact, pin["vo_sha256"])
    correspondence = profile.get("correspondence", {})
    checked(REPO / correspondence["path"], correspondence["sha256"])
    return spec


def check_rr_correspondence(spec: dict, generation: Path, profile: dict,
                            environment_id: str) -> None:
    """Recompute the pinned source producer output for the P01-RR foundation."""
    ref = profile["correspondence"]
    record = json.loads(checked(REPO / ref["path"], ref["sha256"]).read_text())
    modules = profile["modules"]
    if (record.get("schema") != "declassica.p01-rr-foundation-correspondence.v1"
            or record.get("environment_id") != environment_id
            or record.get("input_spec_sha256") != digest(REPO / "reports/p01-rr/selection-a2.json")
            or set(record.get("modules", {})) != set(modules)):
        raise Rejected("FOUNDATION_CORRESPONDENCE_SCOPE")
    for logical, pin in modules.items():
        item = spec["components"][logical]
        producer = item["producer"]
        row = record["modules"][logical]
        if producer["kind"] in ("exact_replace", "exact_prefix"):
            original = checked(Path(producer["original_path"]), producer["original_sha256"])
            expected = original.read_bytes()
            if producer["kind"] == "exact_replace":
                for change in producer["changes"]:
                    before = change["before"].encode()
                    if expected.count(before) != 1:
                        raise Rejected(f"FOUNDATION_PRODUCER_AMBIGUOUS:{logical}")
                    expected = expected.replace(before, change["after"].encode())
            else:
                expected = expected[:producer["prefix_bytes"]]
        elif producer["kind"] == "pinned_provider":
            expected = checked(REPO / item["path"], item["sha256"]).read_bytes()
            original = REPO / item["path"]
        else:
            raise Rejected(f"FOUNDATION_PRODUCER_UNSUPPORTED:{logical}")
        source = generation / (logical.replace(".", "/") + ".v")
        if (source.read_bytes() != expected or digest(source) != pin["source_sha256"]
                or row.get("producer") != producer["kind"]
                or row.get("original_source_sha256") != digest(original)
                or row.get("generated_source_sha256") != pin["source_sha256"]
                or row.get("generated_vo_sha256") != pin["vo_sha256"]
                or row.get("source_equals_declared_producer_output") is not True):
            raise Rejected(f"FOUNDATION_CORRESPONDENCE_DRIFT:{logical}")


def check_r2_correspondence(spec: dict, generation: Path, profile: dict,
                            selection_sha256: str, environment_id: str) -> None:
    """Bind each generation to the same independently certified basis bytes."""
    from .selective_foundation_certify import source_from_producer

    ref = profile["correspondence"]
    record = json.loads(checked(REPO / ref["path"], ref["sha256"]).read_text())
    certified = profile["certified_basis"]
    if (record.get("schema") != "declassica.p06-r2-foundation-correspondence.v1"
            or record.get("environment_id") != environment_id
            or record.get("selection_sha256") != selection_sha256
            or record.get("foundation_anchor_sha256") != certified["anchor_sha256"]
            or set(record.get("modules", {})) != set(profile["modules"])):
        raise Rejected("FOUNDATION_R2_CORRESPONDENCE_SCOPE")
    for logical, pin in profile["modules"].items():
        item = spec["components"][logical]
        row = record["modules"][logical]
        source = generation / (logical.replace(".", "/") + ".v")
        artifact = source.with_suffix(".vo")
        producer = item["producer"]
        if (source.read_bytes() != source_from_producer(item)
                or digest(source) != pin["source_sha256"]
                or digest(artifact) != pin["vo_sha256"]
                or row.get("producer") != producer["kind"]
                or row.get("original_source_sha256") != producer.get(
                    "original_sha256", item["sha256"])
                or row.get("generated_source_sha256") != pin["source_sha256"]
                or row.get("certified_vo_sha256") != pin["vo_sha256"]):
            raise Rejected(f"FOUNDATION_R2_CORRESPONDENCE_DRIFT:{logical}")
