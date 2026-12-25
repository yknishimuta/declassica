(* SPDX-License-Identifier: MIT *)
From B57Case Require Import Producer.
From Stdlib Require Import Ensembles.

Lemma relay : forall (U : Type) (A B : Ensemble U) (x : U),
  ~ In U A x -> Strict_Included U (Add U A x) (Add U B x) ->
  Strict_Included U A B.
Proof. intros U A B x h hst. exact (subject U A B x h hst). Qed.
