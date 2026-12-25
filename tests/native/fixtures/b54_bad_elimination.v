(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B54 Require Import ProofGeneration.
Goal forall n:nat, nat.
  let p := ProofGeneration.ProofGeneration.synthesize_nat_induction
    constr:(forall n:nat, nat) 18000 in exact $p.
Qed.
