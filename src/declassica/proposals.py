"""Declaration-local recipes for pure candidate generation, never proof reuse."""
from __future__ import annotations

import re

from .finalizer import _digest
from .rules import PROOF_BLOCK, RuleResult, _remove_unused_classical_import


def r5_proposal(source: str, rule_id: str, cache: dict) -> tuple[RuleResult, bool] | None:
    if not rule_id.startswith("R5-reproof-"):
        return None
    tactic = rule_id.removeprefix("R5-reproof-").replace("-", " ")
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_ ]*", tactic):
        return None
    matches = [match for match in PROOF_BLOCK.finditer(source)
               if re.search(r"\b(?:classic|NNPP)\b", match.group("body"))]
    if len(matches) != 1:
        return None
    match = matches[0]
    key = _digest(["R5-proposal-v1", rule_id, match.group()])
    # Cache data is advisory. Replay only the registered tactic via a locally
    # constructed template; never execute command text read from checkpoints.
    recipe = {"rule_id": rule_id, "fragment": _digest(match.group()), "tactic": tactic}
    hit = cache.get(key) == recipe
    cache[key] = recipe
    replacement = f"{match.group('header')}\nProof. {recipe['tactic']}. Qed."
    transformed = source[:match.start()] + replacement + source[match.end():]
    return RuleResult(_remove_unused_classical_import(transformed), 1, rule_id,
                      {"tactic": tactic}), hit
