(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B55 Require Import GoalDirected.
Require Stdlib.Sets.Powerset_Classical_facts.

Lemma candidate : forall (U:Type) (A B:Ensembles.Ensemble U) (x:U),
  ~ Ensembles.In U A x ->
  Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
  Ensembles.Strict_Included U A B.
Proof.
  let p := GoalDirected.GoalDirected.synthesize_goal
    constr:(forall (U:Type) (A B:Ensembles.Ensemble U) (x:U),
      ~ Ensembles.In U A x ->
      Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
      Ensembles.Strict_Included U A B) 18000 in exact $p.
Qed.
