(* Same-statement actual receipt; no expected site counts supplied by the caller.
   Literal/Image paths are based on source-ledger checks in B25 transforms.
   The explicit bridge route is still restricted by B26's two-site grammar. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr List Ref Int.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeAssumptions.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt TypedContracts LiteralRegions ImageRegions Dispatch.
From B26 Require Import Compose CopyTransport CopyReceipt DependencyGraph.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeExact.NativeExact
  NativeRegions.NativeRegions RegionAudit.RegionAudit TypedContracts.TypedContracts
  LiteralRegions.LiteralRegions DependencyGraph.DependencyGraph.
Module GeneralReceipt.
Ltac2 Type strategy := [ Auto | Bridge ].
Ltac2 generate s src limit :=
  match s with
  | Auto=>Dispatch.Dispatch.dispatch src limit
  | Bridge=>let (t,_,_,_,_) := CopyTransport.CopyTransport.transform src limit in t
  end.
Ltac2 literal src dst limit :=
  let raw := checked_body src limit in let actual := checked_body dst limit in
  let (candidate,trs) := LiteralRegions.LiteralRegions.transform src limit in
  same candidate actual "GENERAL_CANDIDATE_BODY_DRIFT";
  Receipt.Receipt.same_type src dst limit;
  let source_sites := LiteralRegions.LiteralRegions.site_paths raw false limit in
  let actual_sites := LiteralRegions.LiteralRegions.site_paths actual true limit in
  need (Int.equal (List.length source_sites) (List.length trs)) "GENERAL_SOURCE_COUNT";
  need (Int.equal (List.length actual_sites) (List.length trs)) "GENERAL_TARGET_COUNT";
  List.iter (fun tr=>Receipt.Receipt.audit_literal_site raw actual trs tr limit) trs;
  Receipt.Receipt.source_classic_only src; require_closed dst;
  log_num "GENERAL_SOURCE_SITES " (List.length source_sites);
  log "GENERAL_LITERAL_RECEIPT_PASS".
Ltac2 image src dst limit :=
  let raw := checked_body src limit in let actual := checked_body dst limit in
  let (candidate,traces,leaves,normalized) := ImageRegions.ImageRegions.transform src limit in
  same candidate actual "GENERAL_CANDIDATE_BODY_DRIFT";
  Receipt.Receipt.same_type src dst limit;
  let roots := sites raw limit in
  need (Int.equal (List.length roots) (List.length traces)) "GENERAL_SOURCE_COUNT";
  let (bs,_) := outer (Ref.ref limit) raw in let n := List.length bs in
  let pairs := List.append (base_pairs n) (List.flat_map route_pairs traces) in
  validate_target_sites actual traces limit;
  List.iter (fun t=>audit_site raw normalized actual n pairs t limit) traces;
  List.iter (fun t=>audit_leaf normalized actual n traces t limit) leaves;
  check_source src true;require_closed dst;
  log_num "GENERAL_SOURCE_SITES " (List.length roots);
  log_num "GENERAL_SOURCE_LEAVES " (List.length leaves);
  log "GENERAL_IMAGE_RECEIPT_PASS".
Ltac2 audit s src dst limit :=
  match s with
  | Auto=>match select_root (checked_body src limit) limit with
     | Cardinal=>image src dst limit | Literal=>literal src dst limit end
  | Bridge=>CopyReceipt.CopyReceipt.audit "general_explicit_bridge" src dst limit
  end.
Ltac2 Type rec certificate := [
 | Root (Compose.Compose.snapshot,Compose.Compose.snapshot,strategy)
 | Link (Compose.Compose.snapshot,Compose.Compose.snapshot,certificate list)
].
Ltac2 pair_of cert := match cert with
 | Root s t _=> (Compose.Compose.snap_ref s,Compose.Compose.snap_ref t)
 | Link s t _=> (Compose.Compose.snap_ref s,Compose.Compose.snap_ref t)
 end.
Ltac2 root strategy src dst limit :=
 Root (Compose.Compose.capture src limit) (Compose.Compose.capture dst limit) strategy.
Ltac2 link src dst parents limit :=
 Link (Compose.Compose.capture src limit) (Compose.Compose.capture dst limit) parents.
Ltac2 rec verify fuel cert limit :=
 tick fuel;
 match cert with
 | Root s t rt=>
   Compose.Compose.validate_snapshot s limit; Compose.Compose.validate_snapshot t limit;
   audit rt (Compose.Compose.snap_ref s) (Compose.Compose.snap_ref t) limit
 | Link s t parents=>
   Compose.Compose.validate_snapshot s limit; Compose.Compose.validate_snapshot t limit;
   List.iter (fun c=>verify fuel c limit) parents;
   Compose.Compose.actual_chain s t (List.map pair_of parents) limit
 end.
Ltac2 accept cert limit := verify (Ref.ref 64) cert limit.
Ltac2 compose src parents limit :=
 let fuel := Ref.ref 64 in
 List.iter (fun c=>verify fuel c limit) parents;
 let (t,_) := Compose.Compose.candidate src (List.map pair_of parents) limit in t.
End GeneralReceipt.
