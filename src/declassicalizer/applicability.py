"""Check historical receipt integrity separately from current dependency reuse."""
from __future__ import annotations

from pathlib import Path

from .finalizer import GenerationManifest
from .project import _sha256
from .toolchain_lock import validate_installation


def applicability(manifest: GenerationManifest, lock: dict) -> dict:
    prefix = Path(lock["prefix"]).resolve()
    lib = prefix / "lib/coq"
    roots = {"Corelib": lib / "theories", **{name: lib / "user-contrib" / name
             for name in ("Stdlib", "HB", "elpi", "elpi_elpi", "Ltac2")}}
    changed = []
    checked = 0
    unknown = []
    for key, expected in sorted(manifest.dependencies.items()):
        namespace, _, filename = key.partition("/")
        root = roots.get(namespace)
        if namespace in ("candidate", "generation"):
            continue
        if root is None or not filename:
            unknown.append(key)
            continue
        artifact = (root / filename).resolve()
        if not artifact.is_relative_to(root.resolve()):
            unknown.append(key)
            continue
        checked += 1
        if not artifact.is_file() or _sha256(artifact) != expected:
            changed.append(key)
    matched = manifest.environment.get("installation") == lock.get("installation_sha256")
    try:
        validate_installation(lock)
        attested = True
    except (ValueError, OSError):
        attested = False
    if changed:
        status = "DEPENDENCIES_CHANGED"
    elif checked and not unknown and attested and matched:
        status = "REUSABLE"
    else:
        status = "UNCONFIRMED"
    return {"historical": "VERIFIED", "reuse": status, "changed": changed,
            "checked_external": checked, "unmapped": unknown, "installation_attested": attested}
