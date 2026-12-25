(* Native source-directed replacement of an actual Forall2_ind root after
   independently checked literal elimination. Specialized to homogeneous eq.
   No arbitrary indexed inductive, dependent proof equality, or synthesis. *)
From Coq Require Import Lists.List.
From Ltac2 Require Import Ltac2 Constr Array List Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt.
From B27 Require Import GeneralReceipt RelationMotive.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeExact.NativeExact
  ContextIndex.ContextIndex NativeRegions.NativeRegions.
Module MotiveTransform.
Ltac2 root_view raw limit :=
 let (bs,body) := outer (Ref.ref limit) raw in
 let a := args body constr:(@Forall2_ind) 9 "MOTIVE_FORALL2_ROOT_REQUIRED" in
 same (get a 0) (get a 1) "MOTIVE_HOMOGENEOUS_REQUIRED";
 same (get a 2) (app constr:(@eq) [|get a 0|]) "MOTIVE_EQ_RELATION_REQUIRED";
 (bs,a).
Ltac2 candidate mid limit :=
 let raw := checked_body mid limit in
 let (bs,a) := root_view raw limit in
 let t := app constr:(@generalized_recursor) [|get a 0;get a 3;get a 4;get a 5;get a 6;get a 7;get a 8|] in
 let out := rebuild_checked (decode (Ref.ref limit) (rewrap bs t)) limit in
 need (NativeBridge.NativeBridge.context_conv [] (Constr.type mid) (Constr.type out) limit) "MOTIVE_PUBLIC_TYPE_DRIFT";
 log "MOTIVE_GENERALIZED_CANDIDATE";
 out.
Ltac2 audit src mid dst limit :=
 GeneralReceipt.GeneralReceipt.literal src mid limit;
 let raw := checked_body mid limit in let actual := checked_body dst limit in
 let (bs,a) := root_view raw limit in
 let (ts,tail) := outer (Ref.ref limit) actual in
 need (Int.equal (List.length bs) (List.length ts)) "MOTIVE_TELESCOPE_COUNT";
 let b := args tail constr:(@generalized_recursor) 7 "MOTIVE_TARGET_HEAD" in
 List.iter (fun (i,j)=>same (get a i) (get b j) "MOTIVE_BRANCH_OR_ARGUMENT_DRIFT")
   [(0,0);(3,1);(4,2);(5,3);(6,4);(7,5);(8,6)];
 same actual (candidate mid limit) "MOTIVE_ACTUAL_BODY_DRIFT";
 Receipt.Receipt.same_type src dst limit;
 RegionAudit.RegionAudit.require_closed dst;
 log "MOTIVE_ACTUAL_BASE_STEP_PRESERVED";
 log "MOTIVE_ACTUAL_RECEIPT_PASS".
End MotiveTransform.
