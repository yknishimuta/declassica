# SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
# SPDX-License-Identifier: MIT
"""Archive a public Declassica commit and include its snapshot manifest."""

import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tomllib


ROOT_FILES = {"CHANGELOG.md", "CITATION.cff", "CONTRIBUTING.md", "LICENSE",
              "MANIFEST.in", "README.md", "license-ledger.csv", "pyproject.toml"}
RELEASE_DOCS = {"foundations.md", "install.md", "rename.md", "scope.md",
                "third-party.md", "verification.md", "workflow.md"}
RELEASE_SETS92 = {
    "selection-template.json", "toolchain-lock-template.json",
    "foundation-correspondence-template.json", "foundation-profile-template.json",
    "client-bindings-template.json", "checker-source-pins.json",
    "foundation-certificate-template.json",
    "audit/AuditOriginalCard.v", "audit/AuditOriginalSincl.v",
    "b57/Client.v", "b57/activation.json", "b57/contract.json",
    "b57/source/Powerset_Classical_facts.v",
    "clients/CombinedClient.v", "clients/SelectedCardClient.v",
    "clients/SelectedSinclClient.v", "foundation/Powerset_facts.v",
    "licenses/ROCQ-STDLIB-LGPL-2.1.txt", "probe/CardProbeW.v",
    "templates/SelectedCard.template.v", "templates/SelectedSincl.template.v",
}


def public_path(name: str) -> bool:
    """The reviewed source scope, shared by archive creation and inspection."""
    path = Path(name)
    parts = path.parts
    if (not parts or path.is_absolute() or ".." in parts
            or any(part.startswith(".") for part in parts)
            or path.suffix in {".bak", ".log", ".vo", ".vos", ".vok", ".glob"}):
        return False
    if name in ROOT_FILES:
        return True
    if len(parts) < 2:
        return False
    if parts[0] == "src" and len(parts) == 3 and parts[1] == "declassica":
        return path.suffix == ".py" and parts[2] not in {
            "b38_review.py", "b38_shadow.py"}
    if parts[:3] == ("src", "declassica", "data"):
        if parts[3:4] == ("release_sets92",):
            return "/".join(parts[4:]) in RELEASE_SETS92
        if parts[3:4] == ("release_basis93",):
            return parts[4:] in {("CaptureFive.v",), ("fixed-spec.json",)}
        if parts[3:4] == ("pinned_basis93",):
            return parts[4:] in {("AuditThree.v",), ("AuditSources.v",),
                                 ("AuditExpected.v",)}
        return False
    if parts[0] == "scripts" and len(parts) == 2:
        return name in {"scripts/build_local_zipapp.py", "scripts/build_release_source.py"}
    if parts[0] == "toolchains" and len(parts) == 2:
        return name in {"toolchains/rocq92-compat.recipe.json",
                        "toolchains/rocq93-release.recipe.json"}
    if parts[0] == "docs":
        if len(parts) == 3 and parts[1] == "release":
            return parts[2] in RELEASE_DOCS
        return (len(parts) == 4 and parts[1:3] == ("baseline", "references")
                and path.suffix == ".json")
    if parts[0] == "cases":
        return (parts[1] in {"evaluation", "mutations"} or
                parts[1:2] == ("research",) and
                parts[2:3] == ("topology-diagonalization-dev",)) and path.suffix in {".json", ".v"}
    if parts[0] == "examples":
        return path.suffix in {".md", ".py", ".json", ".v"}
    if parts[0] == "native":
        if name == "native/source-provenance.csv":
            return True
        if parts[1] == "b38_basis":
            return name in {"native/b38_basis/basis.ml", "native/b38_basis/dune",
                            "native/b38_basis/dune-project"}
        return (parts[1] in {"bridge", "engine", "probe"}
                and path.suffix in {".ml", ".v", ".txt"} or
                parts[1] in {"bridge", "probe"} and path.name in {"dune", "dune-project"})
    if parts[:2] == ("tests", "native"):
        if len(parts) == 3:
            return (path.suffix == ".py" and not parts[2].startswith("test_b38_")
                    and parts[2] != "test_selective_product_checker.py")
        if len(parts) >= 4 and parts[2] == "fixtures":
            return parts[3] != "b38" and path.suffix in {".v", ".json", ".txt"}
        if len(parts) >= 4 and parts[2] == "routes":
            return parts[3] != "r10-natural" and path.suffix in {".v", ".json"}
        return parts[2] == "transport" and path.suffix in {".v", ".json"}
    return False


def inspect_archive(raw: bytes, prefix: str, *, expected: set[str] | None = None,
                    allow_snapshot: bool = False) -> dict[str, str]:
    """Reject unreviewed, missing, duplicate or unsafe archive members."""
    hashes: dict[str, str] = {}
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        for member in archive:
            if member.isdir():
                continue
            if not member.isfile() or not member.name.startswith(prefix):
                raise ValueError(f"unsafe archive member: {member.name}")
            name = member.name[len(prefix):]
            if name in hashes:
                raise ValueError(f"duplicate archive member: {name}")
            if name == "SNAPSHOT.json" and allow_snapshot:
                continue
            if not public_path(name):
                raise ValueError(f"unexpected archive member: {name}")
            hashes[name] = hashlib.sha256(archive.extractfile(member).read()).hexdigest()
    if expected is not None and hashes.keys() != expected:
        raise ValueError(f"missing or unexpected archive members: {sorted(expected - hashes.keys())}, "
                         f"{sorted(hashes.keys() - expected)}")
    return hashes


def export(repository: Path, revision: str, output: Path) -> None:
    def git(*args: str) -> bytes:
        return subprocess.check_output(["git", *args], cwd=repository)

    commit = git("rev-parse", "--verify", revision + "^{commit}").decode().strip()
    metadata = tomllib.loads(git("show", f"{commit}:pyproject.toml").decode())["project"]
    project = metadata["name"]
    version = metadata["version"]
    if project != "declassica" or "a" not in version:
        raise ValueError("expected a Declassica alpha release")
    release = version.replace("a", "-alpha.", 1)
    prefix = f"{project}-v{release}/"
    members = git("ls-tree", "-r", "--name-only", commit).decode().splitlines()
    selected = {name for name in members if public_path(name)}
    if not ROOT_FILES <= selected:
        raise ValueError("missing required public root files")
    stamp = int(git("show", "-s", "--format=%ct", commit))
    raw = git("archive", "--format=tar", f"--prefix={prefix}", commit,
              *sorted(selected))
    inspected = inspect_archive(raw, prefix, expected=selected)
    with (tarfile.open(fileobj=io.BytesIO(raw)) as source,
          output.open("xb") as destination,
          gzip.GzipFile(filename="", mode="wb", fileobj=destination, mtime=0) as compressed,
          tarfile.open(fileobj=compressed, mode="w|") as archive):
        hashes = {}
        for member in source:
            if member.isdir():
                archive.addfile(member)
                continue
            if not member.isfile() or not member.name.startswith(prefix):
                raise ValueError(f"invalid archive member: {member.name}")
            data = source.extractfile(member).read()
            hashes[member.name.removeprefix(prefix)] = hashlib.sha256(data).hexdigest()
            archive.addfile(member, io.BytesIO(data))
        if hashes != inspected:
            raise ValueError("archive bytes changed during export")
        marker = (json.dumps({"commit": commit, "sha256": hashes}, indent=2, sort_keys=True) + "\n").encode()
        info = tarfile.TarInfo(prefix + "SNAPSHOT.json")
        info.mtime = stamp
        info.size = len(marker)
        archive.addfile(info, io.BytesIO(marker))


def verify_archive(path: Path) -> dict:
    """Check the standalone artifact's scope and recorded file digests."""
    with tarfile.open(path, "r:gz") as archive:
        members = archive.getmembers()
        markers = [m for m in members if m.name.endswith("/SNAPSHOT.json")]
        if len(markers) != 1 or not markers[0].isfile():
            raise ValueError("missing unique SNAPSHOT.json")
        prefix = markers[0].name.removesuffix("SNAPSHOT.json")
        snapshot = json.load(archive.extractfile(markers[0]))
        if not isinstance(snapshot, dict) or not isinstance(snapshot.get("commit"), str):
            raise ValueError("invalid snapshot metadata")
        raw = gzip.decompress(path.read_bytes())
        hashes = inspect_archive(raw, prefix, allow_snapshot=True)
        if hashes != snapshot.get("sha256"):
            raise ValueError("snapshot digest inventory differs")
        return snapshot


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--commit", default="HEAD")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path, help="verify an existing archive")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_archive(args.verify), sort_keys=True))
    elif args.output:
        export(args.repository, args.commit, args.output)
    else:
        parser.error("--output or --verify is required")
