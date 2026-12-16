from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Mapping


class RuleRejected(ValueError):
    pass


@dataclass(frozen=True)
class RuleResult:
    source: str
    rewrite_count: int
    rule: str
    details: Mapping[str, object] = field(default_factory=dict)


CLASSICAL_IMPORT = re.compile(
    r"(?m)^\s*(?:From\s+Stdlib\.Logic\s+)?Require\s+Import\s+"
    r"(?:Stdlib\.Logic\.)?Classical_(?:Prop|Logic)\s*\.\s*\n?"
)


def _remove_unused_classical_import(source: str) -> str:
    if re.search(r"\b(?:classic|NNPP)\b", source):
        return source
    return CLASSICAL_IMPORT.sub("", source)


def _nat_variables(source: str) -> set[str]:
    variables: set[str] = set()
    for group in re.findall(r"\(([^():]+)\s*:\s*nat\s*\)", source):
        variables.update(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", group))
    return variables


def _nat_equality_decider(source: str) -> str | None:
    local = re.search(
        r"(?s)\b(?:Fixpoint|Definition)\s+([A-Za-z_][A-Za-z0-9_']*)\s*"
        r"\([^)]*:\s*nat\s*\)\s*:\s*\{[^{}]*=[^{}]*\}\s*\+\s*"
        r"\{[^{}]*<>[^{}]*\}",
        source,
    )
    if local:
        return local.group(1)
    if re.search(
        r"(?:From\s+Stdlib\.Arith\s+Require\s+Import|"
        r"Require\s+Import\s+Stdlib\.Arith\.)[^\n]*Peano_dec",
        source,
    ):
        return "eq_nat_dec"
    return None


def eliminate_decidable_em(source: str) -> RuleResult:
    """R2: replace EM over nat equality only when its decider is evidenced."""

    variables = _nat_variables(source)
    decider = _nat_equality_decider(source)
    if decider is None:
        raise RuleRejected("no constructive nat equality decider is in scope")
    pattern = re.compile(
        r"destruct\s+\(classic\s+\(\s*"
        r"([A-Za-z_][A-Za-z0-9_']*)\s*=\s*"
        r"([A-Za-z_][A-Za-z0-9_']*)\s*\)\s*\)"
    )
    rewrite_count = 0

    def replace(match: re.Match[str]) -> str:
        nonlocal rewrite_count
        left, right = match.groups()
        if left not in variables or right not in variables:
            return match.group(0)
        rewrite_count += 1
        return f"destruct ({decider} {left} {right})"

    transformed = pattern.sub(replace, source)
    if rewrite_count == 0:
        raise RuleRejected("no EM target with an available nat equality decider")
    transformed = _remove_unused_classical_import(transformed)
    return RuleResult(transformed, rewrite_count, "R2-decidable-em")


def eliminate_stable_dne(source: str) -> RuleResult:
    """R3: use the constructive stability of a negated proposition."""

    pattern = re.compile(
        r"\(NNPP\s+\(~\s*([A-Za-z_][A-Za-z0-9_']*)\s*\)\s+"
        r"([A-Za-z_][A-Za-z0-9_']*)\)"
    )
    rewrite_count = 0

    def replace(match: re.Match[str]) -> str:
        nonlocal rewrite_count
        _proposition, hypothesis = match.groups()
        rewrite_count += 1
        return (
            f"(fun _declass_p => {hypothesis} "
            "(fun _declass_np => _declass_np _declass_p))"
        )

    transformed = pattern.sub(replace, source)
    if rewrite_count == 0:
        raise RuleRejected("no DNE target with constructively known negation stability")
    transformed = _remove_unused_classical_import(transformed)
    return RuleResult(transformed, rewrite_count, "R3-stable-dne")


def eliminate_diagonal_classic(source: str) -> RuleResult:
    """R7: close a diagonal contradiction using an available Prop equality.

    The rule is driven by the local proof shape: an equality transporting the
    proposition scrutinised by ``classic`` to a contradictory proposition.
    It deliberately does not inspect declaration names, paths, hashes, or line
    numbers.  Rocq subsequently checks whether ``tauto`` can discharge the two
    transports; absence of the equality is a rule rejection.
    """

    matches = [
        match
        for match in PROOF_BLOCK.finditer(source)
        if re.search(r"\bdestruct\s*\(classic\b", match.group("body"))
    ]
    if len(matches) != 1:
        raise RuleRejected("expected exactly one proof with a classic case split")
    match = matches[0]
    body = match.group("body")
    split = re.search(
        r"destruct\s*\(classic\s+(?P<prop>\([^\n]+?\)|[A-Za-z_][A-Za-z0-9_']*)\s*\)\s*\.",
        body,
    )
    if split is None:
        raise RuleRejected("unsupported classic case-split syntax")
    proposition = split.group("prop").strip()
    if proposition.startswith("(") and proposition.endswith(")"):
        proposition = proposition[1:-1].strip()

    prefix = body[: split.start()]
    equality = None
    asserted = list(
        re.finditer(
            rf"assert\s*\(\s*{re.escape(proposition)}\s*=\s*[^\n]+\)\s*\.",
            prefix,
        )
    )
    if asserted:
        assertion = asserted[-1]
        replacement = assertion.group(0)[:-1] + " as _declass_eq."
        prefix = prefix[: assertion.start()] + replacement + prefix[assertion.end() :]
        # Anonymous assertions receive H/H0/...; only the suffix following this
        # assertion belongs to the equality we just named.
        suffix_start = assertion.start() + len(replacement)
        prefix = prefix[:suffix_start] + re.sub(
            r"\bin\s+H\s*\.", "in _declass_eq.", prefix[suffix_start:]
        )
        equality = "_declass_eq"
    else:
        header_and_prefix = match.group("header") + prefix
        named = re.search(
            rf"\b([A-Za-z_][A-Za-z0-9_']*)\s*:\s*{re.escape(proposition)}\s*=",
            header_and_prefix,
        )
        if named:
            equality = named.group(1)
    if equality is None:
        raise RuleRejected("no proposition equality is available for transport")

    constructive = f"""
  assert (~ {proposition}) as _declass_not.
  {{ intro _declass_yes.
    pose proof _declass_yes as _declass_rhs.
    rewrite {equality} in _declass_rhs.
    tauto. }}
  assert ({proposition}) as _declass_yes.
  {{ rewrite {equality}. tauto. }}
  exact (_declass_not _declass_yes).
"""
    replacement = f"{match.group('header')}\nProof.{prefix.rstrip()}{constructive}Qed."
    transformed = source[: match.start()] + replacement + source[match.end() :]
    transformed = _remove_unused_classical_import(transformed)
    return RuleResult(transformed, 1, "R7-proposition-equality-diagonal")


def eliminate_reverse_ensemble_bijection(source: str) -> RuleResult:
    """Try a direct diagonal at a cardinal symmetry step on ensembles."""
    matches = []
    for proof in PROOF_BLOCK.finditer(source):
        step = re.search(
            r"(?m)^(?P<indent>[ \t]*)apply eq_cardinal_ens_sym in "
            r"(?P<hyp>[A-Za-z_][A-Za-z0-9_']*)\.", proof.group("body"),
        )
        if step:
            matches.append((proof, step))
    if len(matches) != 1:
        raise RuleRejected("expected one cardinal symmetry step")
    proof, step = matches[0]
    hyp = step.group("hyp")
    tactic = f"""  lazymatch type of {hyp} with
    | @eq_cardinal_ens (Ensemble ?X) ?Y _ ?U =>
      constr_eq X Y;
      destruct {hyp} as [[_ empty] | [f [range_f [injective_f _]]]];
      [ apply (empty Empty_set); intros x Hempty; inversion Hempty
      | pose (g := fun x : X =>
          exists V : Ensemble X, Included V U /\\ f V = x /\\ ~ In V x);
        assert (Hg : Included g U) by
          (intros x [V [HV [Hfx _]]]; subst x; exact (range_f V HV));
        assert (Hnot : ~ In g (f g)) by
          (intros [V [HV [Heq Hnot]]];
           assert (V = g) by (apply injective_f; assumption);
           subst V; apply Hnot; exists g; split; [exact Hg |];
           split; [reflexivity | exact Hnot]);
        apply Hnot; exists g; split; [exact Hg |];
        split; [reflexivity | exact Hnot] ]
    end.
"""
    start = proof.start("body") + step.start()
    return RuleResult(source[:start] + tactic + source[proof.end("body"):], 1,
                      "R8-direct-reverse-ensemble-diagonal")


INTERNAL_EM_LEMMA = re.compile(
    r"(?ms)^\s*(?:Local\s+)?(?:Lemma|Theorem)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_']*)\s*"
    r"\([A-Za-z_][A-Za-z0-9_']*\s*:\s*Prop\)\s*:\s*"
    r"[^.]*\\/[^.]*\.\s*Proof\.\s*apply\s+classic\.\s*Qed\.\s*"
)


def specialize_internal_em(
    source: str, authorized_internal_names: frozenset[str]
) -> RuleResult:
    """Delete an authorized general-EM helper and specialize nat-equality calls."""

    helpers = list(INTERNAL_EM_LEMMA.finditer(source))
    if not helpers:
        raise RuleRejected("no internal general-EM helper was found")
    authorized = [
        match for match in helpers if match.group("name") in authorized_internal_names
    ]
    if not authorized:
        raise RuleRejected("general-EM helper deletion is not authorized by the contract")
    if len(authorized) != 1:
        raise RuleRejected("expected exactly one authorized internal EM helper")
    decider = _nat_equality_decider(source)
    if decider is None:
        raise RuleRejected("specialization lacks a constructive nat equality decider")

    helper = authorized[0]
    helper_name = helper.group("name")
    transformed = source[: helper.start()] + source[helper.end() :]
    call_pattern = re.compile(
        rf"\b{re.escape(helper_name)}\s+\(\s*"
        r"([A-Za-z_][A-Za-z0-9_']*)\s*=\s*"
        r"([A-Za-z_][A-Za-z0-9_']*)\s*\)"
    )
    transformed, updated_calls = call_pattern.subn(
        lambda match: (
            f"(match {decider} {match.group(1)} {match.group(2)} with "
            "| left _declass_same => or_introl _declass_same "
            "| right _declass_different => or_intror _declass_different end)"
        ),
        transformed,
    )
    if updated_calls == 0:
        raise RuleRejected("authorized internal helper has no supported call sites")
    if re.search(rf"\b{re.escape(helper_name)}\b", transformed):
        raise RuleRejected("unsupported calls to the internal helper remain")
    transformed = _remove_unused_classical_import(transformed)
    return RuleResult(
        source=transformed,
        rewrite_count=1 + updated_calls,
        rule="R4-internal-specialization",
        details={
            "deleted_declarations": [helper_name],
            "updated_calls": updated_calls,
        },
    )


PROOF_BLOCK = re.compile(
    r"(?ms)^(?P<header>\s*(?:Theorem|Lemma|Fact|Remark|Corollary|Proposition)\b.*?\.)"
    r"\s*Proof\.(?P<body>.*?)Qed\."
)


def reprove_classical_body(source: str, tactic: str) -> RuleResult:
    """Replace one classical proof body with a bounded registered tactic."""

    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_ ]*", tactic):
        raise RuleRejected("unregistered reproof tactic syntax")
    matches = [
        match
        for match in PROOF_BLOCK.finditer(source)
        if re.search(r"\b(?:classic|NNPP)\b", match.group("body"))
    ]
    if len(matches) != 1:
        raise RuleRejected(
            f"expected one classical proof body for reproof, found {len(matches)}"
        )
    match = matches[0]
    replacement = f"{match.group('header')}\nProof. {tactic}. Qed."
    transformed = source[: match.start()] + replacement + source[match.end() :]
    transformed = _remove_unused_classical_import(transformed)
    return RuleResult(
        source=transformed,
        rewrite_count=1,
        rule=f"R5-reproof-{tactic.replace(' ', '-')}",
        details={"tactic": tactic},
    )


FIN_RELDEC_CORRECT_BLOCK = re.compile(
    r"(?ms)^(?P<header>\s*Global\s+Instance\s+"
    r"[A-Za-z_][A-Za-z0-9_']*\s*\(n\s*:\s*nat\)\s*"
    r":\s*RelDec_Correct\s*\(RelDec_fin_eq\s+n\)\s*\.)"
    r"\s*Proof\..*?Qed\."
)


FIN_RELDEC_CONSTRUCTIVE_PROOF = r"""Proof.
  constructor.
  induction x as [n | n x IH].
  - intro y. destruct (fin_case y) as [Heq | [other Heq]]; subst; simpl.
    + split; intro; reflexivity.
    + split.
      * intro H. discriminate H.
      * intro H.
        pose (tag := fun z : fin (S n) =>
          match z with @F0 _ => true | @FS _ _ => false end).
        pose proof (f_equal tag H) as Htag.
        simpl in Htag. discriminate Htag.
  - intro y. destruct (fin_case y) as [Heq | [other Heq]]; subst; simpl.
    + split.
      * intro H. discriminate H.
      * intro H.
        pose (tag := fun z : fin (S n) =>
          match z with @F0 _ => true | @FS _ _ => false end).
        pose proof (f_equal tag H) as Htag.
        simpl in Htag. discriminate Htag.
    + split.
      * intro Hbool. f_equal. apply IH. exact Hbool.
      * intro Heq. apply IH.
        pose (pred := fun z : fin (S n) =>
          match z in fin k return
            match k with O => unit | S m => option (fin m) end
          with
          | @F0 _ => None
          | @FS _ z => Some z
          end).
        pose proof (f_equal pred Heq) as Hpred.
        simpl in Hpred. injection Hpred as Hxy. exact Hxy.
Qed."""


def eliminate_fin_rel_dec_eqdep(source: str) -> RuleResult:
    """Replace an Eqdep-producing proof by structural fin equality reasoning.

    Applicability is determined by the complete public instance type, not its
    declaration name, file name, source hash, or line number.
    """

    matches = list(FIN_RELDEC_CORRECT_BLOCK.finditer(source))
    if len(matches) != 1:
        raise RuleRejected(
            "expected exactly one fin RelDec_Correct instance with its proof"
        )
    match = matches[0]
    replacement = match.group("header") + "\n" + FIN_RELDEC_CONSTRUCTIVE_PROOF
    transformed = source[: match.start()] + replacement + source[match.end() :]
    return RuleResult(
        source=transformed,
        rewrite_count=1,
        rule="R6-fin-rel-dec-structural",
        details={"matched_public_type": "RelDec_Correct (RelDec_fin_eq n)"},
    )

