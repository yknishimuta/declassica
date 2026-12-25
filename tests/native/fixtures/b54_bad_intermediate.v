(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B54 Require Import ProofGeneration.
Goal forall P Q:Prop, P /\ Q -> False.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall P Q:Prop, P /\ Q -> False) 18000 in exact $p.
Qed.
