(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B54 Require Import ProofGeneration.
Goal forall A:Type, exists x:A, True.
  let p := ProofGeneration.ProofGeneration.synthesize
    constr:(forall A:Type, exists x:A, True) 18000 in exact $p.
Qed.
