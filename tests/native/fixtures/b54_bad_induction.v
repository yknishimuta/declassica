(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B54 Require Import ProofGeneration.
Goal forall P:Prop, P -> P.
  let p := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall P:Prop, P -> P) 18000 in exact $p.
Qed.
