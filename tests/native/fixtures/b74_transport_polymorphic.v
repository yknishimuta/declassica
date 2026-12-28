(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B54 Require Import ProofGeneration.
Goal forall (A:Type) (P:A->Prop) (x y:A), P x -> x = y -> P y.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall (A:Type) (P:A->Prop) (x y:A), P x -> x = y -> P y) 18000 in
  exact $p.
Qed.
