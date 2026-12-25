(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From Stdlib Require Import Logic.Classical_Prop.
From B53 Require Import ProofSynthesis.
From B23 Require Import NativeExact.
From B24 Require Import RegionAudit.

Lemma b53_two_obligations : forall P Q : Prop, P -> Q -> P /\ Q.
Proof.
  let proof := ProofSynthesis.ProofSynthesis.synthesize
    constr:(forall P Q : Prop, P -> Q -> P /\ Q) 18000 in
  exact $proof.
Qed.

Lemma b53_deferred_witness : forall n : nat, exists x : nat, x = n.
Proof.
  let proof := ProofSynthesis.ProofSynthesis.synthesize
    constr:(forall n : nat, exists x : nat, x = n) 18000 in
  exact $proof.
Qed.

Lemma b53_shared_evidence : forall P : Prop, P -> P /\ P.
Proof.
  let proof := ProofSynthesis.ProofSynthesis.synthesize
    constr:(forall P : Prop, P -> P /\ P) 18000 in
  exact $proof.
Qed.

Lemma b53_constructive_helper : forall P : Prop, P -> P.
Proof. intros P p. exact p. Qed.
Lemma b53_classical_source : forall P : Prop, P -> P.
Proof.
  intros P p. destruct (classic P) as [yes|no].
  - exact (b53_constructive_helper P yes).
  - exact p.
Qed.
Lemma b53_source_guided : forall P : Prop, P -> P.
Proof.
  let proof := ProofSynthesis.ProofSynthesis.synthesize_from_source
    constr:(b53_classical_source) constr:(forall P : Prop, P -> P) 18000 in
  exact $proof.
Qed.

Print Assumptions b53_two_obligations.
Print Assumptions b53_deferred_witness.
Print Assumptions b53_shared_evidence.
Print Assumptions b53_source_guided.

Goal True.
  RegionAudit.RegionAudit.require_closed constr:(b53_two_obligations);
  RegionAudit.RegionAudit.require_closed constr:(b53_deferred_witness);
  RegionAudit.RegionAudit.require_closed constr:(b53_shared_evidence);
  RegionAudit.RegionAudit.require_closed constr:(b53_source_guided);
  let expected := ProofSynthesis.ProofSynthesis.synthesize
    constr:(forall P Q : Prop, P -> Q -> P /\ Q) 18000 in
  NativeExact.NativeExact.same expected
    (NativeExact.NativeExact.checked_body constr:(b53_two_obligations) 18000)
    "B53_BODY_DRIFT";
  let guided := ProofSynthesis.ProofSynthesis.synthesize_from_source
    constr:(b53_classical_source) constr:(forall P : Prop, P -> P) 18000 in
  NativeExact.NativeExact.same guided
    (NativeExact.NativeExact.checked_body constr:(b53_source_guided) 18000)
    "B53_GUIDED_BODY_DRIFT";
  exact I.
Qed.
