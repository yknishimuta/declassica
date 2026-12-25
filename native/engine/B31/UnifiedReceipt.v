(* Driver-facing native route selection and certificate replay. No legacy
   expected bodies, theorem-name dispatch, fallback, or trusted status. *)
From Coq Require Import Sets.Image Lists.List Logic.Classical_Prop.
From Ltac2 Require Import Ltac2 Constr List Ref Int.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt TypedContracts LiteralRegions.
From B26 Require Import Compose DependencyGraph.
From B27 Require Import GeneralReceipt MotiveTransform.
From B28 Require Import BridgeAudit BridgePolicy.
From B29 Require Import SharedImage TypedPredicateAudit.
From B30 Require Import EqualityTransport.
From B31 Require Import MixedRegions Discovery.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeExact.NativeExact
  NativeRegions.NativeRegions RegionAudit.RegionAudit TypedContracts.TypedContracts.
Module UnifiedReceipt.
Ltac2 Type strategy := [ Auto | Bridge ].
Ltac2 Type route := [ ImageRoute | LiteralRoute | MotiveRoute | BridgeRoute | DependentRoute | EqualityRoute | MixedRoute | StableCaseRoute | SourceGuidedRoute ].
Ltac2 mixed_shape raw limit :=
 let ir := MixedRegions.MixedRegions.nt raw in
 let has := fun c=>NativeRewrite.NativeRewrite.contains_constant (MixedRegions.MixedRegions.key c) ir limit in
 if Bool.and (has constr:(@NNPP)) (has constr:(Extensionality_Ensembles)) then
  let rows := MixedRegions.MixedRegions.source_sites raw limit in
  Bool.and
    (List.exist (fun (_,k)=>MixedRegions.MixedRegions.eq_kind k MixedRegions.MixedRegions.NegSite) rows)
    (List.exist (fun (_,k)=>MixedRegions.MixedRegions.eq_kind k MixedRegions.MixedRegions.EqSite) rows)
 else false.
Ltac2 classify raw limit :=
 let (_,body) := outer (Ref.ref limit) raw in
 let (h,_) := head body in
 if mixed_shape raw limit then MixedRoute
 else if head_is (key constr:(@Forall2_ind)) h then
   (let _ := MotiveTransform.MotiveTransform.root_view raw limit in MotiveRoute)
 else if EqualityTransport.EqualityTransport.is_elim (NativeRewrite.NativeRewrite.native h) then EqualityRoute
 else match select_root raw limit with
 | Cardinal=>ImageRoute
 | Literal=>
   if NativeRewrite.NativeRewrite.contains_constant (Discovery.Discovery.key constr:(classic))
        (NativeRewrite.NativeRewrite.native raw) limit then
     (if List.is_empty (Discovery.Discovery.split_sites raw limit) then LiteralRoute else StableCaseRoute)
   else LiteralRoute
 end.
Ltac2 bridge_route raw limit :=
   if List.exist (fun row=>let (p,_,_,_) := row in
     let (_,t) := app_at raw p limit in
     let a := args t constr:(@ex_ind) 5 "UNIFIED_BRIDGE_EX" in
     match Constr.Unsafe.kind (get a 1) with
     | Constr.Unsafe.Lambda _ _=>false | _=>true end) (sites raw limit)
   then DependentRoute else BridgeRoute.
Ltac2 select s src limit :=
 let raw := checked_body src limit in
 match s with
 | Auto=>classify raw limit
 | Bridge=>bridge_route raw limit
 end.
Ltac2 project_route src limit :=
 let raw := checked_body src limit in
 match classify raw limit with
 | ImageRoute=>
   let (bs,body) := outer (Ref.ref limit) raw in
   let a := args body constr:(cardinal_ind) 7 "RECURSOR_UNSUPPORTED" in
   let u := get a 0 in
   let (v,f) := image_motive u (get a 1) in
   (match BridgePolicy.BridgePolicy.candidates (root_context bs) u v f limit with
   | []=>ImageRoute
   | [_]=>bridge_route raw limit
   | _=>reject "COPY_TRANSPORT_CONTRACT_AMBIGUOUS"
   end)
 | r=>r end.
Ltac2 generate_route r src limit :=
 match r with
 | MixedRoute=>let (t,_) := MixedRegions.MixedRegions.candidate src limit in t
 | StableCaseRoute=>Discovery.Discovery.candidate src limit
 | SourceGuidedRoute=>reject "UNIFIED_GUIDED_REFERENCES_REQUIRED"
 | EqualityRoute=>let (t,_) := EqualityTransport.EqualityTransport.transform src limit in t
 | LiteralRoute=>let (t,_) := LiteralRegions.LiteralRegions.transform src limit in t
 | ImageRoute=>let (t,_,_,_) := SharedImage.SharedImage.transform SharedImage.SharedImage.RefuseChanged src limit in t
 | DependentRoute=>let (t,_,_,_) := SharedImage.SharedImage.transform SharedImage.SharedImage.ExplicitBridge src limit in t
 | BridgeRoute=>let (t,_,_,_) := SharedImage.SharedImage.transform SharedImage.SharedImage.ExplicitBridge src limit in t
 | MotiveRoute=>reject "UNIFIED_MOTIVE_REQUIRES_MID"
 end.
Ltac2 generate s src limit := generate_route (select s src limit) src limit.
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
Ltac2 audit_route r src dst limit :=
 match r with
 | MixedRoute=>MixedRegions.MixedRegions.audit src dst limit
 | StableCaseRoute=>Discovery.Discovery.audit src dst limit
 | SourceGuidedRoute=>reject "UNIFIED_GUIDED_REFERENCES_REQUIRED"
 | EqualityRoute=>EqualityTransport.EqualityTransport.audit src dst limit
 | LiteralRoute=>GeneralReceipt.GeneralReceipt.literal src dst limit
 | ImageRoute=>image src dst limit
 | DependentRoute=>TypedPredicateAudit.TypedPredicateAudit.audit "unified_dependent_bridge" src dst limit
 | BridgeRoute=>BridgeAudit.BridgeAudit.audit "unified_explicit_bridge" src dst limit
 | MotiveRoute=>reject "UNIFIED_MOTIVE_REQUIRES_MID"
 end.
Ltac2 audit s src dst limit := audit_route (select s src limit) src dst limit.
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
Ltac2 project_first src limit :=
 match project_route src limit with
 | MotiveRoute=>mid src limit
 | r=>generate_route r src limit
 end.
(* Preserve every existing route when its typed structural contract applies.
   Only the two previously terminal source shapes enter bounded region search. *)
Ltac2 project_r_route src references limit :=
 if List.is_empty references then project_route src limit else
 let raw := checked_body src limit in
 match classify raw limit with
 | ImageRoute=>
   let (_,body) := outer (Ref.ref limit) raw in
   let a := args body constr:(cardinal_ind) 7 "RECURSOR_UNSUPPORTED" in
   (match NativeRewrite.NativeRewrite.native (get a 1) with
    | IRLam _ _ _ (IRLam _ _ _ (IRProd _ _ domain _)) =>
      if Constr.equal (encode (Ref.ref limit) domain) constr:(nat)
      then project_route src limit else
        (log "UNIFIED_IMAGE_BINDER_TYPE_MISMATCH"; SourceGuidedRoute)
    | _ => log "UNIFIED_IMAGE_BINDER_STRUCTURE_MISMATCH"; SourceGuidedRoute end)
 | LiteralRoute=>
   if List.is_empty (LiteralRegions.LiteralRegions.site_paths raw false limit)
   then SourceGuidedRoute else project_route src limit
 | _=>project_route src limit
 end.
Ltac2 project_r_first src references limit :=
 match project_r_route src references limit with
 | SourceGuidedRoute=>let (proof,_) := Discovery.Discovery.guided_candidate src references limit in proof
 | _=>project_first src limit end.
Ltac2 project_final src first limit :=
 match project_route src limit with
 | MotiveRoute=>finalize first limit
 | _=>checked_body first limit
 end.
Ltac2 project_audit src first dst limit :=
 let r := project_route src limit in
 (match r with
 | MotiveRoute=>accept (motive src first dst limit) limit
 | _=>audit_route r src dst limit
 end);
 log (String.concat " " ["DECLASSICA_NATIVE_ROUTE"; match r with
 | ImageRoute=>"Image" | LiteralRoute=>"Literal" | MotiveRoute=>"Motive"
 | BridgeRoute=>"Bridge" | DependentRoute=>"Dependent"
 | EqualityRoute=>"Equality" | MixedRoute=>"Mixed" | StableCaseRoute=>"StableCase"
 | SourceGuidedRoute=>"SourceGuided"
 end]).
Ltac2 project_r_final src first references limit :=
 match project_r_route src references limit with
 | SourceGuidedRoute=>checked_body first limit
 | _=>project_final src first limit end.
Ltac2 project_r_audit src first dst references limit :=
 match project_r_route src references limit with
 | SourceGuidedRoute=>
   Receipt.Receipt.same_type src first limit;
   Discovery.Discovery.guided_audit src dst references limit;
   same (checked_body first limit) (checked_body dst limit)
     "UNIFIED_GUIDED_STAGE_DRIFT";
   log "DECLASSICA_NATIVE_ROUTE SourceGuided"
 | _=>project_audit src first dst limit end.
Ltac2 compose src ps limit :=
 let gas := Ref.ref 64 in List.iter (fun c=>verify gas c limit) ps;
 let (t,_) := Compose.Compose.candidate src (List.map pair_of ps) limit in t.
End UnifiedReceipt.
