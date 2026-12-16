from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Callable

from .candidates import CandidateResult, CandidateStatus
from .rules import (
    RuleRejected,
    RuleResult,
    eliminate_decidable_em,
    eliminate_stable_dne,
    reprove_classical_body,
    specialize_internal_em,
)
from .transform import TransformationError, eliminate_redundant_em


@dataclass(frozen=True)
class AutoRule:
    rule_id: str
    detects: Callable[[str], bool]
    apply: Callable[[str], RuleResult]


@dataclass(frozen=True)
class AutoSelection:
    source: str
    selected_rule: str | None
    rewrite_count: int
    attempts: tuple[CandidateResult, ...]


def _redundant_em(source: str) -> RuleResult:
    transformed, count = eliminate_redundant_em(source)
    return RuleResult(transformed, count, "R1-redundant-em")


DEFAULT_RULES = (
    AutoRule(
        "R1-redundant-em",
        lambda source: bool(
            re.search(
                r"destruct\s+\(classic\s+.+\)\s+as\s+\[[^]]+\]", source
            )
            and "- exfalso." in source
        ),
        _redundant_em,
    ),
    AutoRule(
        "R2-decidable-em",
        lambda source: bool(
            re.search(r"classic\s+\([^()]+=[^()]+\)", source)
            and re.search(r"\([^():]+:\s*nat\s*\)", source)
        ),
        eliminate_decidable_em,
    ),
    AutoRule(
        "R3-stable-dne",
        lambda source: bool(re.search(r"NNPP\s+\(~", source)),
        eliminate_stable_dne,
    ),
)


def internal_specialization_rule(
    authorized_internal_names: frozenset[str],
) -> AutoRule:
    return AutoRule(
        "R4-internal-specialization",
        lambda source: any(
            re.search(rf"\b(?:Lemma|Theorem)\s+{re.escape(name)}\b", source)
            for name in authorized_internal_names
        ),
        lambda source: specialize_internal_em(source, authorized_internal_names),
    )


def constructive_reproof_rules(tactics: tuple[str, ...]) -> tuple[AutoRule, ...]:
    def detects(source: str) -> bool:
        return bool(
            re.search(r"(?s)\bProof\..*?\b(?:classic|NNPP)\b.*?Qed\.", source)
        )

    return tuple(
        AutoRule(
            f"R5-reproof-{tactic.replace(' ', '-')}",
            detects,
            lambda source, selected=tactic: reprove_classical_body(source, selected),
        )
        for tactic in tactics
    )


class AutoTransformer:
    """Select source transformations by evidence and validate before acceptance."""

    def __init__(
        self,
        *,
        max_attempts: int,
        rules: tuple[AutoRule, ...] = DEFAULT_RULES,
    ) -> None:
        if max_attempts < 0:
            raise ValueError("max_attempts must be non-negative")
        self.max_attempts = max_attempts
        self.rules = rules

    def discover(self, source: str) -> tuple[AutoRule, ...]:
        return tuple(rule for rule in self.rules if rule.detects(source))

    def transform(
        self,
        source: str,
        validate: Callable[[str], tuple[bool, str]],
    ) -> AutoSelection:
        attempts: list[CandidateResult] = []
        attempted = 0
        for rule in self.discover(source):
            if attempted >= self.max_attempts:
                attempts.append(
                    CandidateResult(
                        rule.rule_id,
                        CandidateStatus.UNKNOWN,
                        reason="candidate budget exhausted",
                    )
                )
                continue
            attempted += 1
            try:
                result = rule.apply(source)
            except (RuleRejected, TransformationError) as error:
                attempts.append(
                    CandidateResult(
                        rule.rule_id, CandidateStatus.REJECTED, reason=str(error)
                    )
                )
                continue
            accepted, reason = validate(result.source)
            if accepted:
                attempts.append(
                    CandidateResult(
                        rule.rule_id,
                        CandidateStatus.ACCEPTED,
                        value={
                            "rewrite_count": result.rewrite_count,
                            "details": dict(result.details),
                        },
                        reason=reason,
                    )
                )
                return AutoSelection(
                    source=result.source,
                    selected_rule=rule.rule_id,
                    rewrite_count=result.rewrite_count,
                    attempts=tuple(attempts),
                )
            attempts.append(
                CandidateResult(
                    rule.rule_id, CandidateStatus.REJECTED, reason=reason
                )
            )
        return AutoSelection(
            source=source,
            selected_rule=None,
            rewrite_count=0,
            attempts=tuple(attempts),
        )
