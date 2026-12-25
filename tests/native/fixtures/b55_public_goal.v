(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From B55 Require Import GoalDirected.
From B24 Require Import RegionAudit.
From B23 Require Import NativeExact.
Require Stdlib.Sets.Powerset_Classical_facts.

Lemma goal_only :
  forall (U:Type) (A B:Ensembles.Ensemble U) (x:U),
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

Lemma source_guided :
  forall (U:Type) (A B:Ensembles.Ensemble U) (x:U),
    ~ Ensembles.In U A x ->
    Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
    Ensembles.Strict_Included U A B.
Proof.
  let p := GoalDirected.GoalDirected.synthesize_from_source
    constr:(Powerset_Classical_facts.sincl_add_x) 18000 in exact $p.
Qed.

Goal True.
  RegionAudit.RegionAudit.require_closed constr:(goal_only);
  RegionAudit.RegionAudit.require_closed constr:(source_guided);
  exact I.
Qed.

Print Assumptions goal_only.
Print Assumptions source_guided.
