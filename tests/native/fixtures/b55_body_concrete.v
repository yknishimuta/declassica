(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From B55 Require Import GoalDirected.
From B23 Require Import NativeExact.
Require Stdlib.Sets.Powerset_Classical_facts.

Lemma candidate :
  forall (A B:Ensembles.Ensemble nat) (x:nat),
    ~ Ensembles.In nat A x ->
    Ensembles.Strict_Included nat (Ensembles.Add nat A x) (Ensembles.Add nat B x) ->
    Ensembles.Strict_Included nat A B.
Proof.
  let p := GoalDirected.GoalDirected.synthesize_goal
    constr:(forall (A B:Ensembles.Ensemble nat) (x:nat),
      ~ Ensembles.In nat A x ->
      Ensembles.Strict_Included nat (Ensembles.Add nat A x) (Ensembles.Add nat B x) ->
      Ensembles.Strict_Included nat A B) 18000 in exact $p.
Qed.

Goal True.
  let expected := GoalDirected.GoalDirected.synthesize_goal
    (Constr.type constr:(candidate)) 18000 in
  NativeExact.NativeExact.same expected
    (NativeExact.NativeExact.checked_body constr:(candidate) 18000)
    "B55_CONCRETE_BODY_DRIFT";
  exact I.
Qed.
