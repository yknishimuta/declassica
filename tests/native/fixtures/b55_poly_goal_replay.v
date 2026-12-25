(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr Control.
From B55 Require Import GoalDirected.
From B23 Require Import NativeExact.
From B24 Require Import RegionAudit.
Require Stdlib.Sets.Powerset_Classical_facts.
Set Printing Universes.

Lemma candidate :
  forall (U:Type) (A B:Ensembles.Ensemble U) (x:U),
    ~ Ensembles.In U A x ->
    Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
    Ensembles.Strict_Included U A B.
Proof.
  let p := GoalDirected.GoalDirected.synthesize_from_source_at_goal
    constr:(Powerset_Classical_facts.sincl_add_x) (Control.goal ()) 18000 in
  exact $p.
Qed.

Goal True.
  let source := constr:(candidate) in
  let expected := GoalDirected.GoalDirected.synthesize_from_source_at_goal
    constr:(Powerset_Classical_facts.sincl_add_x) (Constr.type source) 18000 in
  let actual := NativeExact.NativeExact.checked_body source 18000 in
  NativeExact.NativeExact.same expected actual "B55_GOAL_REPLAY_BODY_DRIFT";
  RegionAudit.RegionAudit.require_closed source;
  exact I.
Qed.
Print Assumptions candidate.
