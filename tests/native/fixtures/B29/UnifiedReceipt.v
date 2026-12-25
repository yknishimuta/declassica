(* Driver-facing native route selection and certificate replay. No legacy
   expected bodies, theorem-name dispatch, fallback, or trusted status. *)
From Coq Require Import Sets.Image Lists.List.
From Ltac2 Require Import Ltac2 Constr List Ref Int.
From B21 Require Import NativeIR ScopedSites.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt TypedContracts LiteralRegions.
From B26 Require Import Compose DependencyGraph.
From B27 Require Import GeneralReceipt MotiveTransform.
From B28 Require Import BridgeAudit.
From B29 Require Import SharedImage TypedPredicateAudit.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeExact.NativeExact
  NativeRegions.NativeRegions RegionAudit.RegionAudit TypedContracts.TypedContracts.
Module UnifiedReceipt.
Ltac2 Type strategy := [ Auto | Bridge ].
Ltac2 Type route := [ ImageRoute | LiteralRoute | MotiveRoute | BridgeRoute | DependentRoute ].
Ltac2 classify raw limit :=
 let (_,body) := outer (Ref.ref limit) raw in
 let (h,_) := head body in
 if head_is (key constr:(@Forall2_ind)) h then
   (let _ := MotiveTransform.MotiveTransform.root_view raw limit in MotiveRoute)
 else match select_root raw limit with Cardinal=>ImageRoute | Literal=>LiteralRoute end.
Ltac2 select s src limit :=
 match s with
 | Auto=>classify (checked_body src limit) limit
 | Bridge=>let raw := checked_body src limit in
   (* Native non-literal predicate shape only, not theorem names; acceptance
      still requires the complete typed and explicit-bridge contracts. *)
   if List.exist (fun row=>let (p,_,_,_) := row in
     let (_,t) := app_at raw p limit in
     let a := args t constr:(@ex_ind) 5 "UNIFIED_BRIDGE_EX" in
     match Constr.Unsafe.kind (get a 1) with
     | Constr.Unsafe.Lambda _ _=>false | _=>true end) (sites raw limit)
   then DependentRoute else BridgeRoute
 end.
Ltac2 generate s src limit :=
 match select s src limit with
 | LiteralRoute=>let (t,_) := LiteralRegions.LiteralRegions.transform src limit in t
 | ImageRoute=>let (t,_,_,_) := SharedImage.SharedImage.transform SharedImage.SharedImage.RefuseChanged src limit in t
 | DependentRoute=>let (t,_,_,_) := SharedImage.SharedImage.transform SharedImage.SharedImage.ExplicitBridge src limit in t
 | BridgeRoute=>let (t,_,_,_) := SharedImage.SharedImage.transform SharedImage.SharedImage.ExplicitBridge src limit in t
 | MotiveRoute=>reject "UNIFIED_MOTIVE_REQUIRES_MID"
 end.
Ltac2 mid src limit :=
 need (match select Auto src limit with MotiveRoute=>true | _=>false end) "UNIFIED_MOTIVE_ROOT_REQUIRED";
 let (t,_) := LiteralRegions.LiteralRegions.transform src limit in t.
Ltac2 finalize mid limit := MotiveTransform.MotiveTransform.candidate mid limit.
Ltac2 image src dst limit :=
 let raw := checked_body src limit in let actual := checked_body dst limit in
 let (candidate,traces,leaves,normalized) := SharedImage.SharedImage.transform SharedImage.SharedImage.RefuseChanged src limit in
 same candidate actual "UNIFIED_IMAGE_BODY_DRIFT";
 Receipt.Receipt.same_type src dst limit;
 let roots := sites raw limit in
 need (Int.equal (List.length roots) (List.length traces)) "UNIFIED_SOURCE_COUNT";
 let (bs,_) := outer (Ref.ref limit) raw in let n := List.length bs in
 let pairs := List.append (base_pairs n) (List.flat_map route_pairs traces) in
 validate_target_sites actual traces limit;
 List.iter (fun t=>audit_site raw normalized actual n pairs t limit) traces;
 List.iter (fun t=>audit_leaf normalized actual n traces t limit) leaves;
 check_source src true;require_closed dst;
 log "UNIFIED_IMAGE_RECEIPT_PASS".
Ltac2 audit s src dst limit :=
 match select s src limit with
 | LiteralRoute=>GeneralReceipt.GeneralReceipt.literal src dst limit
 | ImageRoute=>image src dst limit
 | DependentRoute=>TypedPredicateAudit.TypedPredicateAudit.audit "unified_dependent_bridge" src dst limit
 | BridgeRoute=>BridgeAudit.BridgeAudit.audit "unified_explicit_bridge" src dst limit
 | MotiveRoute=>reject "UNIFIED_MOTIVE_REQUIRES_MID"
 end.
Ltac2 Type rec certificate := [
 | Root (Compose.Compose.snapshot,Compose.Compose.snapshot,strategy)
 | Motive (Compose.Compose.snapshot,Compose.Compose.snapshot,Compose.Compose.snapshot)
 | Link (Compose.Compose.snapshot,Compose.Compose.snapshot,certificate list)
].
Ltac2 pair_of c := match c with
 | Root a b _=> (Compose.Compose.snap_ref a,Compose.Compose.snap_ref b)
 | Motive a _ b=> (Compose.Compose.snap_ref a,Compose.Compose.snap_ref b)
 | Link a b _=> (Compose.Compose.snap_ref a,Compose.Compose.snap_ref b)
 end.
Ltac2 root s a b limit := Root (Compose.Compose.capture a limit) (Compose.Compose.capture b limit) s.
Ltac2 motive a m b limit := Motive (Compose.Compose.capture a limit) (Compose.Compose.capture m limit) (Compose.Compose.capture b limit).
Ltac2 link a b ps limit := Link (Compose.Compose.capture a limit) (Compose.Compose.capture b limit) ps.
Ltac2 rec verify fuel c limit :=
 tick fuel;
 match c with
 | Root a b s=>Compose.Compose.validate_snapshot a limit;Compose.Compose.validate_snapshot b limit;
   audit s (Compose.Compose.snap_ref a) (Compose.Compose.snap_ref b) limit
 | Motive a m b=>Compose.Compose.validate_snapshot a limit;Compose.Compose.validate_snapshot m limit;Compose.Compose.validate_snapshot b limit;
   need (match select Auto (Compose.Compose.snap_ref a) limit with MotiveRoute=>true | _=>false end) "UNIFIED_MOTIVE_ROOT_REQUIRED";
   MotiveTransform.MotiveTransform.audit (Compose.Compose.snap_ref a) (Compose.Compose.snap_ref m) (Compose.Compose.snap_ref b) limit;
   log "UNIFIED_MOTIVE_RECEIPT_PASS"
 | Link a b ps=>Compose.Compose.validate_snapshot a limit;Compose.Compose.validate_snapshot b limit;
   List.iter (fun c=>verify fuel c limit) ps;
   Compose.Compose.actual_chain a b (List.map pair_of ps) limit
 end.
Ltac2 accept c limit := verify (Ref.ref 64) c limit.
Ltac2 compose src ps limit :=
 let gas := Ref.ref 64 in List.iter (fun c=>verify gas c limit) ps;
 let (t,_) := Compose.Compose.candidate src (List.map pair_of ps) limit in t.
End UnifiedReceipt.
