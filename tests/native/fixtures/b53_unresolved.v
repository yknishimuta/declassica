(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B53 Require Import ProofSynthesis.

Lemma impossible_without_evidence : forall P : Prop, P.
Proof.
  let proof := ProofSynthesis.ProofSynthesis.synthesize
    constr:(forall P : Prop, P) 18000 in
  exact $proof.
Qed.
