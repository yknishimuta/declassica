"""Conservative preservation of visible Rocq public universe subgraphs."""
from __future__ import annotations

import re
from typing import Callable


def public_relations(report: str) -> str:
    retained = []
    depth = 0
    for line in report.splitlines():
        if depth:
            depth += line.count("(") - line.count(")")
            continue
        head, marker, reason = line.partition("(because ")
        if marker:
            depth = 1 + reason.count("(") - reason.count(")")
        if head.strip() or not marker:
            retained.append(head.rstrip())
    if depth:
        raise ValueError("truncated universe graph explanation")
    return "\n".join(retained).strip()


_EDGE = re.compile(r"(?m)^([\w.]+ (?:<=|<|=) [\w.]+)$")


def missing_public_edges(original: str, generated: str) -> tuple[str, ...]:
    """Plan only explicit missing edges, with a strict post-compile equality check."""
    before, after = map(public_relations, (original, generated))
    if before == after:
        return ()
    missing = sorted(set(_EDGE.findall(before)) - set(_EDGE.findall(after)))
    if not missing:
        raise ValueError("public universe graph differs in an unsupported form")
    return tuple(missing)


def require_equal_public_universes(
    original: str, generated: str, *,
    original_occurrences: tuple[str, ...] = (),
    generated_occurrences: tuple[str, ...] = (),
) -> None:
    # The current CLI path supports stable names only. Reject a different
    # shared occurrence mapping, even when graph text happens to be identical.
    if original_occurrences != generated_occurrences:
        raise ValueError("public universe occurrence correspondence differs")
    if public_relations(original) != public_relations(generated):
        raise ValueError("constraints on public universe levels differ")


def restore_public_universes(
    original: str, generated: str, recompile: Callable[[str], str],
) -> tuple[tuple[str, ...], str]:
    """Recompile after restoring observed edges and require the exact graph."""
    missing = missing_public_edges(original, generated)
    if missing:
        generated = recompile("".join(f"Constraint {edge}.\n" for edge in missing))
    require_equal_public_universes(original, generated)
    return missing, generated
