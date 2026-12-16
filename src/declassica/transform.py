from __future__ import annotations

import re


class TransformationError(ValueError):
    pass


REDUNDANT_EM = re.compile(
    r"(?m)^(?P<indent>[ \t]*)destruct \(classic .+\) as "
    r"\[(?P<positive>[A-Za-z_][A-Za-z0-9_']*) \| "
    r"(?P<negative>[A-Za-z_][A-Za-z0-9_']*)\]\.\n"
    r"(?P=indent)- exact (?P=positive)\.\n"
    r"(?P=indent)- exfalso\.\n"
    r"[ \t]+apply (?P=negative)\.\n"
)


def eliminate_redundant_em(source: str) -> tuple[str, int]:
    """Remove one syntax-delimited redundant-EM detour.

    The retained negative branch must already contain the constructive proof.
    This rule neither searches for nor reads a reference implementation.
    """

    transformed, count = REDUNDANT_EM.subn("", source)
    if count != 1:
        raise TransformationError(f"expected exactly one redundant-EM detour, found {count}")
    if "classic" in transformed:
        raise TransformationError("classical references remain after the registered rewrite")
    transformed, imports = re.subn(
        r"(?m)^Require Import Stdlib\.Logic\.Classical_Prop\.\n\n?", "", transformed
    )
    if imports != 1:
        raise TransformationError("expected one removable Classical_Prop import")
    return transformed, count


def validate_classical_delta(before: str, after: str) -> list[str]:
    if "classic" not in before:
        raise TransformationError("baseline compiled proof has no classic dependency")
    if "classic" in after:
        raise TransformationError("target compiled proof retains a classic dependency")
    return ["classic"]
