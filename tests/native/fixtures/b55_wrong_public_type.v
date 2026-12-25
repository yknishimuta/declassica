(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr Control.
From B55 Require Import GoalDirected.
Require Stdlib.Sets.Powerset_Classical_facts.

Goal True.
  let p := GoalDirected.GoalDirected.synthesize_from_source_at_goal
    constr:(Powerset_Classical_facts.sincl_add_x) (Control.goal ()) 18000 in
  exact $p.
Qed.
