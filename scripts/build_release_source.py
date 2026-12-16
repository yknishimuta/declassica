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
    excluded = {"adapters", "artifacts", "corpus", "runs", "tests"}
    if any(Path(name).parts[0] in excluded or
           Path(name).name in {"typed_eval.py", "typed_terms.py", "yalla.py", "translation.py"}
           for name in members):
        raise ValueError("the commit includes files outside the public source scope")
    stamp = int(git("show", "-s", "--format=%ct", commit))
    raw = git("archive", "--format=tar", f"--prefix={prefix}", commit)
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
        marker = (json.dumps({"commit": commit, "sha256": hashes}, indent=2, sort_keys=True) + "\n").encode()
        info = tarfile.TarInfo(prefix + "SNAPSHOT.json")
        info.mtime = stamp
        info.size = len(marker)
        archive.addfile(info, io.BytesIO(marker))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--commit", default="HEAD")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    export(args.repository, args.commit, args.output)
