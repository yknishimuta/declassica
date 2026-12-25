(* Independent actual-origin audit for the B26 bounded two-site experiment.
   The outer bridge argument is identified by its native root position/type,
   not an invented axiom or the spelling of a binder. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr List Array Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt.
From B28 Require Import BridgePolicy SharedImage.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions RegionAudit.RegionAudit.
Module BridgeAudit.
Ltac2 audit_inner raw normalized actual n pairs policy outer_tr inner_tr limit :=
  match (outer_tr,inner_tr) with
  | (SiteTrace op oq Copy,SiteTrace ip iq rt)=>
    need (ancestor (down 2 (4::op)) ip) "BRIDGE_NOT_ANCESTOR";
    let (_,rawsite) := app_at raw ip limit in
    let (sc,s) := app_at normalized ip limit in
    let (tc,t) := app_at actual iq limit in
    let sa := args s constr:(@ex_ind) 5 "BRIDGE_SOURCE_SITE" in
    let ra := args rawsite constr:(@ex_ind) 5 "BRIDGE_RAW_SITE" in
    same (expose (Ref.ref limit) (get ra 4)) (get sa 4) "BRIDGE_EXPOSURE_DRIFT";
    let ta := args t (route_head rt) (match rt with Direct=>5 | Negative=>6 | _=>reject "BRIDGE_INNER_ROUTE" end) "BRIDGE_TARGET_SITE" in
    let sp := match rt with
      | Direct=>get sa 4
      | Negative=>get (args (get sa 4) constr:(@NNPP) 2 "BRIDGE_SOURCE_NNPP") 1
      | _=>reject "BRIDGE_INNER_ROUTE" end in
    let tp := get ta 4 in
    let (sh,pa) := split_app sp "BRIDGE_SOURCE_PRODUCER" in
    let (th,qa) := split_app tp "BRIDGE_TARGET_PRODUCER" in
    need (Bool.and (Int.equal (Array.length pa) 5) (Int.equal (Array.length qa) 5)) "BRIDGE_PRODUCER_ARITY";
    same (remap_by_origins sc tc pairs sh limit) th "BRIDGE_PRODUCER_HEAD_DRIFT";
    List.iter (fun i=>same (remap_by_origins sc tc pairs (get pa i) limit) (get qa i) "BRIDGE_PRODUCER_ARGUMENT_DRIFT") [0;1;2;3];
    origin_is sc (get pa 3) (4::op) "BRIDGE_SOURCE_INDEX_ORIGIN";
    origin_is sc (get pa 4) (down 1 (4::op)) "BRIDGE_SOURCE_EVIDENCE_ORIGIN";
    let e := args (get qa 4) constr:(@eq_ind) 6 "BRIDGE_ACTUAL_EQ_TRANSPORT" in
    origin_is tc (get e 1) (6::oq) "BRIDGE_TARGET_CARRIER_ORIGIN";
    origin_is tc (get qa 3) (down 1 (6::oq)) "BRIDGE_TARGET_INDEX_ORIGIN";
    origin_is tc (get e 3) (down 2 (6::oq)) "BRIDGE_TARGET_CARDINAL_ORIGIN";
    let (nt,predbody) := as_lam (get ta 1) "BRIDGE_TARGET_PREDICATE" in
    same nt (ntype ()) "BRIDGE_TARGET_DOMAIN";
    let cardargs := args predbody constr:(cardinal) 3 "BRIDGE_TARGET_CARDINAL" in
    same (get cardargs 2) (rel 1) "BRIDGE_PREDICATE_INDEX";
    let v := lower 1 (get cardargs 0) in
    let y := lower 1 (get cardargs 1) in
    same (get e 0) (ens v) "BRIDGE_TRANSPORT_DOMAIN";
    same (get e 2) (lam (ens v) (card (lift 1 v) (rel 1) (lift 1 (get qa 3)))) "BRIDGE_TRANSPORT_MOTIVE";
    same (get e 4) y "BRIDGE_TRANSPORT_ENDPOINT";
    let (bridge,dir) := match policy with BridgePolicy.BridgePolicy.Bridge b d=>(b,d) end in
    let equality := match dir with
    | BridgePolicy.BridgePolicy.ToLiteral=>get e 5
    | BridgePolicy.BridgePolicy.FromLiteral=>
      let a := args (get e 5) constr:(@eq_sym) 4 "BRIDGE_REVERSE_SYMMETRY" in
      same (get a 0) (ens v) "BRIDGE_SYMMETRY_TYPE";
      same (get a 1) y "BRIDGE_SYMMETRY_LEFT";
      same (get a 2) (get e 1) "BRIDGE_SYMMETRY_RIGHT";
      let ty := checked_type tc (NativeRewrite.NativeRewrite.native (get a 3)) limit in
      same ty (app constr:(@eq) [|ens v;y;get e 1|]) "BRIDGE_REVERSE_EQUALITY_TYPE";
      log "ACTUAL_BRIDGE_REVERSE_SYMMETRY";
      get a 3
    end in
    let (bh,ba) := split_app equality "BRIDGE_EQUALITY_PROOF" in
    need (Int.equal (Array.length ba) 3) "BRIDGE_EQUALITY_ARITY";
    let i := match Constr.Unsafe.kind bridge with Constr.Unsafe.Rel i=>i | _=>reject "BRIDGE_EXPECTED_ROOT_REL" end in
    let bp := down (Int.sub n i) [] in
    origin_is tc bh bp "BRIDGE_EQUALITY_BINDER_ORIGIN";
    origin_is tc (get ba 0) (step_path (Int.add n 2)) "BRIDGE_SET_ORIGIN";
    same (get ba 1) (get e 1) "BRIDGE_EQUALITY_COPY_CARRIER";
    origin_is tc (get ba 2) (down 3 (6::oq)) "BRIDGE_SAME_SET_ORIGIN";
    let eqty := checked_type tc (NativeRewrite.NativeRewrite.native (get e 5)) limit in
    same eqty (app constr:(@eq) [|ens v;get e 1;y|]) "BRIDGE_EQUALITY_TYPE";
    let ty := checked_type tc (NativeRewrite.NativeRewrite.native (get qa 4)) limit in
    need (NativeBridge.NativeBridge.context_conv (kernel_context tc limit) ty (card v y (get qa 3)) limit) "BRIDGE_RESTORED_EVIDENCE_TYPE";
    let oldty := checked_type sc (NativeRewrite.NativeRewrite.native sp) limit in
    let newty := checked_type tc (NativeRewrite.NativeRewrite.native tp) limit in
    need (NativeBridge.NativeBridge.context_conv (kernel_context tc limit) (remap_by_origins sc tc pairs oldty limit) newty limit) "BRIDGE_PRODUCER_TYPE_DRIFT";
    log_path "ACTUAL_BRIDGE_ROOT_ORIGIN " bp;
    pairpath "ACTUAL_BRIDGE_WITNESS_SITE " op oq;
    pairpath "ACTUAL_BRIDGE_DEPENDENT_SITE " ip iq;
    log "ACTUAL_BRIDGE_EQ_TYPED";
    log "ACTUAL_BRIDGE_RESTORED_CARDINAL_TYPED"
  | _=>reject "BRIDGE_EXPECTED_COPY_PARENT"
  end.
Ltac2 audit label src dst limit :=
  let raw := checked_body src limit in let actual := checked_body dst limit in
  let (candidate,traces,leaves,normalized) := SharedImage.SharedImage.transform SharedImage.SharedImage.ExplicitBridge src limit in
  let (rbs,rbody) := outer (Ref.ref limit) normalized in
  let r := args rbody constr:(cardinal_ind) 7 "BRIDGE_ROOT_RECURSOR" in
  let u := get r 0 in let (v,f) := image_motive u (get r 1) in
  let policy := BridgePolicy.BridgePolicy.lookup (root_context rbs) u v f limit in
  same candidate actual "BRIDGE_CANDIDATE_BODY_DRIFT";
  Receipt.Receipt.same_type src dst limit;
  let (bs,_) := outer (Ref.ref limit) raw in let n := List.length bs in
  let pairs := List.append (base_pairs n) (List.flat_map route_pairs traces) in
  validate_target_sites actual traces limit;
  (match traces with
  | [a;b]=>audit_site raw normalized actual n pairs a limit;
    audit_inner raw normalized actual n pairs policy a b limit
  | _=>reject "BRIDGE_EXPECTED_TWO_SITES" end);
  need (Int.equal (List.length leaves) 1) "BRIDGE_EXPECTED_ONE_LEAF";
  List.iter (fun t=>audit_leaf normalized actual n traces t limit) leaves;
  check_source src true;require_closed dst;
  Message.print (Message.concat (Message.of_string "ACTUAL_BRIDGE_RECEIPT_PASS ") (Message.of_string label)).
End BridgeAudit.
