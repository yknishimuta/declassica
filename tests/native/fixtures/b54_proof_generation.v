(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B54 Require Import ProofGeneration.
From B23 Require Import NativeExact.
From B24 Require Import RegionAudit.
Require Stdlib.Sets.Ensembles.

Lemma b54_local_intermediate : forall P Q : Prop, P /\ Q -> P.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall P Q : Prop, P /\ Q -> P) 18000 in exact $p.
Qed.

Lemma b54_defined_intermediate : forall (U:Type) (A B:Ensembles.Ensemble U),
  Ensembles.Strict_Included U A B -> Ensembles.Included U A B.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (U:Type) (A B:Ensembles.Ensemble U),
      Ensembles.Strict_Included U A B -> Ensembles.Included U A B) 18000 in
  exact $p.
Qed.

Lemma b54_defined_concrete : forall (A B:Ensembles.Ensemble nat),
  Ensembles.Strict_Included nat A B -> Ensembles.Included nat A B.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (A B:Ensembles.Ensemble nat),
      Ensembles.Strict_Included nat A B -> Ensembles.Included nat A B) 18000 in
  exact $p.
Qed.

Lemma b54_local_witness : forall (n:nat) (P:nat->Prop), P n -> exists x:nat, P x.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (n:nat) (P:nat->Prop), P n -> exists x:nat, P x) 18000 in
  exact $p.
Qed.

Lemma b54_induction : forall n:nat, n = n.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall n:nat, n = n) 18000 in exact $p.
Qed.

Lemma b54_generalized_induction : forall n:nat, forall m:nat, n = m -> n = m.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall n:nat, forall m:nat, n = m -> n = m) 18000 in exact $p.
Qed.

Lemma b54_induction_hypothesis : forall (P:nat->Prop), P O ->
  (forall m, P m -> P (S m)) -> forall n:nat, P n.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall (P:nat->Prop), P O ->
      (forall m, P m -> P (S m)) -> forall n:nat, P n) 18000 in exact $p.
Qed.

Lemma b54_local_definition : forall n:nat, let k := S n in k = k.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall n:nat, let k := S n in k = k) 18000 in exact $p.
Qed.

Goal True.
  RegionAudit.RegionAudit.require_closed constr:(b54_local_intermediate);
  RegionAudit.RegionAudit.require_closed constr:(b54_defined_intermediate);
  RegionAudit.RegionAudit.require_closed constr:(b54_defined_concrete);
  RegionAudit.RegionAudit.require_closed constr:(b54_local_witness);
  RegionAudit.RegionAudit.require_closed constr:(b54_induction);
  RegionAudit.RegionAudit.require_closed constr:(b54_generalized_induction);
  RegionAudit.RegionAudit.require_closed constr:(b54_induction_hypothesis);
  RegionAudit.RegionAudit.require_closed constr:(b54_local_definition);
  let expected := ProofGeneration.ProofGeneration.synthesize
    constr:(forall P Q : Prop, P /\ Q -> P) 18000 in
  NativeExact.NativeExact.same expected
    (NativeExact.NativeExact.checked_body constr:(b54_local_intermediate) 18000)
    "B54_BODY_DRIFT";
  let defined := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (A B:Ensembles.Ensemble nat),
      Ensembles.Strict_Included nat A B -> Ensembles.Included nat A B) 18000 in
  NativeExact.NativeExact.same defined
    (NativeExact.NativeExact.checked_body constr:(b54_defined_concrete) 18000)
    "B54_DEFINED_BODY_DRIFT";
  let witness := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (n:nat) (P:nat->Prop), P n -> exists x:nat, P x) 18000 in
  NativeExact.NativeExact.same witness
    (NativeExact.NativeExact.checked_body constr:(b54_local_witness) 18000)
    "B54_WITNESS_BODY_DRIFT";
  let induction := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall n:nat, n = n) 18000 in
  NativeExact.NativeExact.same induction
    (NativeExact.NativeExact.checked_body constr:(b54_induction) 18000)
    "B54_INDUCTION_BODY_DRIFT";
  let generalized := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall n:nat, forall m:nat, n = m -> n = m) 18000 in
  NativeExact.NativeExact.same generalized
    (NativeExact.NativeExact.checked_body constr:(b54_generalized_induction) 18000)
    "B54_GENERALIZED_BODY_DRIFT";
  let ih := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall (P:nat->Prop), P O ->
      (forall m, P m -> P (S m)) -> forall n:nat, P n) 18000 in
  NativeExact.NativeExact.same ih
    (NativeExact.NativeExact.checked_body constr:(b54_induction_hypothesis) 18000)
    "B54_IH_BODY_DRIFT";
  let local_def := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall n:nat, let k := S n in k = k) 18000 in
  NativeExact.NativeExact.same local_def
    (NativeExact.NativeExact.checked_body constr:(b54_local_definition) 18000)
    "B54_LOCAL_DEF_BODY_DRIFT";
  exact I.
Qed.
