(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr Message.
From B55 Require Import GoalDirected.
From B23 Require Import NativeExact.
Require Stdlib.Sets.Powerset_Classical_facts.
Set Printing Universes.
Set Printing All.

Lemma candidate :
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
Print candidate.
Print Universes.

Goal True.
  let source := constr:(candidate) in
  let expected := GoalDirected.GoalDirected.synthesize_goal (Constr.type source) 18000 in
  let actual := NativeExact.NativeExact.checked_body source 18000 in
  Message.print (Message.concat (Message.of_string "B55_EXPECTED ") (Message.of_constr expected));
  Message.print (Message.concat (Message.of_string "B55_ACTUAL ") (Message.of_constr actual));
  NativeExact.NativeExact.same expected actual "B55_POLYMORPHIC_BODY_DRIFT";
  exact I.
Qed.
