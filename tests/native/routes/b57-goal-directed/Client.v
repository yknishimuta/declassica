(* SPDX-License-Identifier: MIT *)
From B57Case Require Import Consumers.
From Stdlib Require Import Ensembles.

Lemma use_relay : forall (U : Type) (A B : Ensemble U) (x : U),
  ~ In U A x -> Strict_Included U (Add U A x) (Add U B x) ->
  Strict_Included U A B.
Proof. intros U A B x h hst. exact (relay U A B x h hst). Qed.

Print Assumptions use_relay.
