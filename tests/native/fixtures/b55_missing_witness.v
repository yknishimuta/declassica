(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B55 Require Import GoalDirected.
Require Stdlib.Sets.Powerset_Classical_facts.

Lemma impossible_for_current_search :
  forall (U:Type) (A B:Ensembles.Ensemble U) (x:U),
    ~ Ensembles.In U A x ->
    Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
    Ensembles.Inhabited U (Ensembles.Setminus U
      (Ensembles.Add U B x) (Ensembles.Add U A x)).
Proof.
  let p := GoalDirected.GoalDirected.synthesize_goal
    constr:(forall (U:Type) (A B:Ensembles.Ensemble U) (x:U),
      ~ Ensembles.In U A x ->
      Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
      Ensembles.Inhabited U (Ensembles.Setminus U
        (Ensembles.Add U B x) (Ensembles.Add U A x))) 18000 in exact $p.
Qed.
