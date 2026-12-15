"""Reuse a checked module only when its full compiler-input cone matches."""
from __future__ import annotations

import re
import shutil
from dataclasses import dataclass
from pathlib import Path

from .finalizer import GenerationManifest


@dataclass
class ModuleReuse:
    accepted: Path
    previous: GenerationManifest
    edges: dict[str, list[str]]

    def eligible(self, relative: str, root: Path, edges: dict[str, list[str]],
                 sha256, memo: dict[str, bool]) -> bool:
        if relative in memo:
            return memo[relative]
        source = root / relative
        old = self.previous.generated
        memo[relative] = False  # unknown edges or cycles conservatively invalidate
        if (relative not in edges or relative not in self.edges
                or set(edges[relative]) != set(self.edges[relative])
                or old.get(f"theories/{relative}") != sha256(source)
                or re.search(r"\b(?:Load|Declare\s+ML\s+Module)\b", source.read_text())):
            return False
        if not all(self.eligible(dep, root, edges, sha256, memo) for dep in edges[relative]):
            return False
        for suffix in (".vo", ".glob"):
            artifact = f"theories/{Path(relative).with_suffix(suffix)}"
            if artifact not in old or sha256(self.accepted / artifact) != old[artifact]:
                return False
        memo[relative] = True
        return True

    def copy(self, source: Path, root: Path) -> None:
        for suffix in (".vo", ".glob"):
            destination = source.with_suffix(suffix)
            shutil.copyfile(self.accepted / "theories" / destination.relative_to(root), destination)
