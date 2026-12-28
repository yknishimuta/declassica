(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B54 Require Import ProofGeneration.
From B23 Require Import NativeExact.
From B24 Require Import RegionAudit.

Lemma forward : forall (P:nat->Prop) (x y:nat), P x -> x = y -> P y.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (P:nat->Prop) (x y:nat), P x -> x = y -> P y) 18000 in
  exact $p.
Qed.

Lemma reverse : forall (P:nat->Prop) (x y:nat), P x -> y = x -> P y.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (P:nat->Prop) (x y:nat), P x -> y = x -> P y) 18000 in
  exact $p.
Qed.

Goal True.
  RegionAudit.RegionAudit.require_closed constr:(forward);
  RegionAudit.RegionAudit.require_closed constr:(reverse);
  let expected := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (P:nat->Prop) (x y:nat), P x -> x = y -> P y) 18000 in
  NativeExact.NativeExact.same expected
    (NativeExact.NativeExact.checked_body constr:(forward) 18000)
    "B74_FORWARD_BODY_DRIFT";
  exact I.
Qed.
