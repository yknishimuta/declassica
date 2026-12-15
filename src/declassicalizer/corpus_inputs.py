"""Verify a fixed input archive and materialize the DecBool control mutation."""
from __future__ import annotations

import hashlib
import json
import tarfile
from pathlib import Path

from .isolation import require_run_destination


def verify_archive(repository: Path, archive: Path, source: str) -> dict:
    rows = json.loads((repository / "docs/baseline/references/sources.lock.json").read_text())["sources"]
    row = next((item for item in rows if item["id"] == source), None)
    if row is None:
        raise ValueError(f"unknown corpus source: {source}")
    with archive.open("rb") as stream:
        observed = hashlib.file_digest(stream, "sha256").hexdigest()
    if observed != row["archive_sha256"]:
        raise ValueError(f"archive SHA-256 differs for {source}")
    return row


def prepare_decbool(repository: Path, archive: Path) -> Path:
    row = verify_archive(repository, archive, "stdlib")
    fixture = repository / "cases/mutations/stdlib-decbool-redundant-em"
    mutation = json.loads((fixture / "mutation.json").read_text())
    with tarfile.open(archive, "r:gz") as tar:
        source = tar.extractfile(f"{row['archive_prefix']}/theories/Bool/DecBool.v").read()
    if hashlib.sha256(source).hexdigest() != mutation["original_file_sha256"]:
        raise ValueError("fixed DecBool source digest differs")
    text = source.decode()
    start = "  intros A B C H **; case H; auto.\n  intro; absurd B; trivial."
    if text.count(start) != 1:
        raise ValueError("fixed DecBool mutation anchor differs")
    text = text.replace("Set Implicit Arguments.", "Require Import Stdlib.Logic.Classical_Prop.\n\nSet Implicit Arguments.", 1)
    text = text.replace(start, "  intros A B C H **.\n"
                        "  destruct (classic (ifdec H x y = x)) as [result | not_result].\n"
                        "  - exact result.\n  - exfalso.\n    apply not_result.\n"
                        "    case H; auto.\n    intro; absurd B; trivial.") + "\n"
    if hashlib.sha256(text.encode()).hexdigest() != mutation["mutated_file_sha256"]:
        raise ValueError("produced DecBool mutation digest differs")
    destination = require_run_destination(fixture / "DecBool.v", (repository / "artifacts", archive))
    if not destination.is_relative_to(repository.resolve()):
        raise ValueError("DecBool fixture resolves outside the reproduction snapshot")
    with destination.open("xb") as stream:
        stream.write(text.encode())
    return destination
