(* SPDX-License-Identifier: MIT *)
(* Project-driver dispatch.  A missing literal source site is a structural
   inapplicability condition, not a failed acceptance check. *)
From Ltac2 Require Import Ltac2 Constr List Control.
From B23 Require Import NativeExact.
From B24 Require Import RegionAudit.
From B25 Require Import LiteralRegions Receipt.
From B31 Require Import UnifiedReceipt.
From B55 Require Import GoalDirected.
Import NativeExact.NativeExact.

Module DriverSynthesis.
Ltac2 use_goal_source src _references limit :=
  let raw := checked_body src limit in
  match UnifiedReceipt.UnifiedReceipt.project_route src limit with
  | UnifiedReceipt.UnifiedReceipt.LiteralRoute =>
    List.is_empty (LiteralRegions.LiteralRegions.site_paths raw false limit)
  | _ => false
  end.

Ltac2 first src references limit :=
  if use_goal_source src references limit then
    GoalDirected.GoalDirected.synthesize_from_source_at_goal src (Control.goal ()) limit
  else UnifiedReceipt.UnifiedReceipt.project_r_first src references limit.

Ltac2 final src first references limit :=
  if use_goal_source src references limit then checked_body first limit
  else UnifiedReceipt.UnifiedReceipt.project_r_final src first references limit.

Ltac2 audit src first dst references limit :=
  if use_goal_source src references limit then (
    let expected := GoalDirected.GoalDirected.synthesize_from_source_at_goal
      src (Constr.type first) limit in
    let first_body := checked_body first limit in
    let actual := checked_body dst limit in
    same expected first_body "B57_FIRST_STAGE_BODY_DRIFT";
    same first_body actual "B57_FINAL_STAGE_BODY_DRIFT";
    Receipt.Receipt.same_type src first limit;
    Receipt.Receipt.same_type src dst limit;
    RegionAudit.RegionAudit.require_closed dst;
    log "DECLASSICA_NATIVE_ROUTE GoalDirectedSource"
  ) else UnifiedReceipt.UnifiedReceipt.project_r_audit
    src first dst references limit.
End DriverSynthesis.
