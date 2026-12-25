(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Ensembles Powerset_facts.

Section GoalDirected.
  Variable U : Type.

  Lemma subject : forall (A B : Ensemble U) (x : U),
    ~ In U A x ->
    Strict_Included U (Add U A x) (Add U B x) ->
    Strict_Included U A B.
  Proof.
    intros A B x H H0; red.
    lapply (Classical_sets.Strict_Included_inv U (Add U A x) (Add U B x)); auto with sets.
    clear H0; intro H0; split.
    - apply incl_add_x with (x := x); tauto.
    - elim H0; intros H1 H2; elim H2; clear H0 H2.
      intros x0 H0. red; intro H2. elim H0; clear H0.
      rewrite <- H2; auto with sets.
  Qed.
End GoalDirected.
