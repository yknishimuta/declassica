"""Produce and check a local attestation of an isolated opam installation."""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from .checkpoint import atomic_json
from .finalizer import _digest
from .rocq import RocqCliAdapter, Toolchain
from .isolation import require_active_toolchain


def inventory(prefix: Path) -> dict[str, str]:
    files = {}
    for directory in ("bin", "lib"):
        for path in sorted((prefix / directory).rglob("*")):
            if not path.is_file():
                continue
            if (directory == "lib" and not path.stat().st_mode & 0o111
                    and path.name not in {"META", "dune-package"}
                    and path.suffix not in {".vo", ".cmxs", ".so", ".dylib", ".elpi", ".cma", ".cmxa"}):
                continue
            with path.open("rb") as stream:
                files[str(path.relative_to(prefix))] = hashlib.file_digest(stream, "sha256").hexdigest()
    return files


def validate_installation(lock: dict) -> None:
    require_active_toolchain(Path(lock["prefix"]))
    expected = lock.get("installation_sha256")
    if not expected or not lock.get("isolated") or lock.get("kernel_flags") != ["-boot"]:
        raise ValueError("alternative evaluation requires an attested -boot installation")
    if expected != _digest(inventory(Path(lock["prefix"]))):
        raise ValueError("toolchain installation digest differs")


def attest(recipe: Path, switch: Path, output: Path, *, hb: bool, manifest: Path | None = None) -> dict:
    data = json.loads(recipe.read_text())
    prefix = switch.resolve() / "_opam"
    require_active_toolchain(prefix)
    proc = subprocess.run(
        ["opam", "list", "--switch", str(switch.resolve()), "--installed",
         "--columns=name,version", "--color=never"],
        text=True, capture_output=True, check=True,
    )
    installed = dict(line.split() for line in proc.stdout.splitlines()
                     if line.strip() and not line.lstrip().startswith("#"))
    required = dict(data["packages"])
    if hb:
        required.update(data["hb_extension"])
    if any(installed.get(key) != version for key, version in required.items()):
        raise ValueError(f"opam package versions differ: {required}")
    hashes = inventory(prefix)
    toolchain = Toolchain(prefix, {key: data[key] for key in ("rocq", "ocaml", "dune")},
                          ("-boot",), True)
    adapter = RocqCliAdapter(toolchain)
    versions = adapter.versions()
    if not any(key.startswith("lib/coq/theories/Init/") for key in hashes) or not any(
        key.startswith("lib/coq/user-contrib/Stdlib/") for key in hashes
    ):
        raise ValueError("expected Corelib and Stdlib artifacts are absent")
    lock = {**data, "prefix": str(prefix), "observed_versions": versions,
            "installed_packages": installed, "installation_sha256": _digest(hashes),
            "binaries": {key: val for key, val in hashes.items()
                         if key.startswith("bin/") or Path(key).name.startswith("rocqworker")},
            "plugins": {key: val for key, val in hashes.items() if key.endswith(".cmxs")}}
    if output.exists():
        raise FileExistsError(output)
    if manifest is not None:
        if manifest.exists() or manifest.resolve() == output.resolve():
            raise FileExistsError(manifest)
        atomic_json(manifest, {"schema_version": 1, "installation_sha256": lock["installation_sha256"],
                               "packages": installed, "files": hashes})
    atomic_json(output, lock)
    return lock


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--recipe", type=Path, required=True)
    parser.add_argument("--switch", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--hb", action="store_true")
    parser.add_argument("--manifest", type=Path)
    args = parser.parse_args()
    print(attest(args.recipe, args.switch, args.output, hb=args.hb,
                 manifest=args.manifest)["installation_sha256"])
