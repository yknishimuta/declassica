(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From B54 Require Import ProofGeneration.
From B23 Require Import NativeExact.
Require Stdlib.Sets.Ensembles.

Lemma candidate : forall (U:Type) (A B:Ensembles.Ensemble U),
  Ensembles.Strict_Included U A B -> Ensembles.Included U A B.
Proof.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (U:Type) (A B:Ensembles.Ensemble U),
      Ensembles.Strict_Included U A B -> Ensembles.Included U A B) 18000 in
  exact $p.
Qed.

Goal True.
  let expected := ProofGeneration.ProofGeneration.synthesize
    (Constr.type constr:(candidate)) 18000 in
  NativeExact.NativeExact.same expected
    (NativeExact.NativeExact.checked_body constr:(candidate) 18000)
    "B54_POLYMORPHIC_BODY_DRIFT";
  exact I.
Qed.
