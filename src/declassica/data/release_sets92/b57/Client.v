(* SPDX-License-Identifier: MIT *)
From Stdlib.Sets Require Import Powerset_Classical_facts.
From Stdlib.Sets Require Import Ensembles.

Lemma use_sincl_add_x : forall (U : Type) (A B : Ensemble U) (x : U),
  ~ In U A x ->
  Strict_Included U (Add U A x) (Add U B x) ->
  Strict_Included U A B.
Proof.
  intros U A B x not_in strict.
  exact (Powerset_Classical_facts.sincl_add_x U A B x not_in strict).
Qed.
