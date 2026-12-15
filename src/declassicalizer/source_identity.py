import hashlib
import json
import re
import subprocess
from pathlib import Path


def source_commit(repository: Path) -> str | None:
    marker = repository / "SNAPSHOT.json"
    if marker.is_file():
        record = json.loads(marker.read_text())
        commit = record["commit"]
        expected = record["sha256"]
        valid_commit = re.fullmatch(r"[a-f0-9]{40}", commit)
        if not valid_commit or not expected:
            raise ValueError("invalid release snapshot identity")
        for name, digest in expected.items():
            path = (repository / name).resolve()
            if not path.is_relative_to(repository.resolve()) or not path.is_file():
                raise ValueError(f"release snapshot file missing: {name}")
            if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError(f"release snapshot file differs: {name}")
        modules = {path.relative_to(repository).as_posix() for path in (repository / "src").rglob("*.py")}
        if modules != {name for name in expected if name.startswith("src/") and name.endswith(".py")}:
            raise ValueError("release snapshot module set differs")
        return commit
    try:
        dirty = subprocess.run(["git", "status", "--porcelain", "--", "src"], cwd=repository,
                               capture_output=True, text=True, check=False)
        if dirty.returncode or dirty.stdout.strip():
            return None
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repository, capture_output=True,
                              text=True, check=False)
        return head.stdout.strip() if head.returncode == 0 else None
    except FileNotFoundError:
        return None
