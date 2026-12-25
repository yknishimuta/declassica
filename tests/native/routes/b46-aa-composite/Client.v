(* SPDX-License-Identifier: MIT *)
From B46AACase Require Import Consumers.
From Stdlib Require Import Finite_sets Ensembles.

Lemma use_relay : forall (U : Type) (A : Ensembles.Ensemble U) (x : U)
  (n m : nat), Finite_sets.cardinal U A n ->
  Finite_sets.cardinal U (Ensembles.Add U A x) m ->
  ~~ (m <= S n) -> m <= S n.
Proof. intros U A x n m hA hAdd nn. exact (relay U A x n m hA hAdd nn). Qed.

Print Assumptions use_relay.
