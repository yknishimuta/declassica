(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B53 Require Import ProofSynthesis.

Lemma unavailable_witness : exists x : nat, forall y : nat, x = y.
Proof.
  let proof := ProofSynthesis.ProofSynthesis.synthesize
    constr:(exists x : nat, forall y : nat, x = y) 18000 in
  exact $proof.
Qed.
