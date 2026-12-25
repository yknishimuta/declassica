(* Independent actual-origin audit for the B26 bounded two-site experiment.
   The outer bridge argument is identified by its native root position/type,
   not an invented axiom or the spelling of a binder. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr List Array Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt TypedContracts.
From B28 Require Import BridgePolicy.
From B29 Require Import SharedImage DependentContract.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions RegionAudit.RegionAudit.
Module TypedPredicateAudit.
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
    let count := Array.length pa in
    need (Bool.and (Int.le 2 count) (Int.le count 12)) "BRIDGE_PRODUCER_ARITY";
    need (Int.equal count (Array.length qa)) "BRIDGE_TARGET_PRODUCER_ARITY";
    same (remap_by_origins sc tc pairs sh limit) th "BRIDGE_PRODUCER_HEAD_DRIFT";
    let ids := DependentContract.DependentContract.indices count in
    let slot := match List.filter (fun i=>match Constr.Unsafe.kind (get pa i) with
       Constr.Unsafe.Rel _=>same_path (origin_of sc (get pa i)) (down 1 (4::op))
       | _=>false end) ids with
      [i]=>i | _=>reject "BRIDGE_SOURCE_EVIDENCE_ORIGIN" end in
    need (Int.lt 0 slot) "BRIDGE_INDEX_POSITION";
    let ki := Int.sub slot 1 in
    List.iter (fun i=>if Int.equal i slot then () else
       same (remap_by_origins sc tc pairs (get pa i) limit) (get qa i) "BRIDGE_PRODUCER_ARGUMENT_DRIFT") ids;
    origin_is sc (get pa ki) (4::op) "BRIDGE_SOURCE_INDEX_ORIGIN";
    let e := args (get qa slot) constr:(@eq_ind) 6 "BRIDGE_ACTUAL_EQ_TRANSPORT" in
    origin_is tc (get e 1) (6::oq) "BRIDGE_TARGET_CARRIER_ORIGIN";
    origin_is tc (get qa ki) (down 1 (6::oq)) "BRIDGE_TARGET_INDEX_ORIGIN";
    origin_is tc (get e 3) (down 2 (6::oq)) "BRIDGE_TARGET_CARDINAL_ORIGIN";
    (* The old cardinal evidence's inferred type, not the inner R predicate,
       determines the type of the transported argument. *)
    let old_evidence_type := checked_type sc (NativeRewrite.NativeRewrite.native (get pa slot)) limit in
    let target_evidence_type := remap_by_origins sc tc pairs old_evidence_type limit in
    let cardargs := args target_evidence_type constr:(cardinal) 3 "TYPED_EXPECTED_CARDINAL" in
    let v := get cardargs 0 in let y := get cardargs 1 in
    same (get cardargs 2) (get qa ki) "TYPED_EXPECTED_INDEX";
    let (ps,psa) := split_app (get sa 1) "TYPED_SOURCE_PREDICATE" in
    let (pt,pta) := split_app (get ta 1) "TYPED_TARGET_PREDICATE" in
    need (Bool.and (Int.equal (Array.length psa) count) (Int.equal (Array.length pta) count)) "TYPED_PREDICATE_ARITY";
    same (remap_by_origins sc tc pairs ps limit) pt "TYPED_PREDICATE_HEAD";
    List.iter (fun i=>same (get psa i) (get pa i) "TYPED_SOURCE_PRED_PRODUCER";same (get pta i) (get qa i) "TYPED_TARGET_PRED_PRODUCER") ids;
    (* Source and actual target handler evidence types are precisely the
       corresponding predicates instantiated at their local index. *)
    let (sb,sbody) := peel_lams 2 (get sa 3) in
    let th := match rt with Direct=>get ta 3
     | Negative=>same (get ta 3) (TypedContracts.TypedContracts.structural_required (get ta 2)) "TYPED_TARGET_STABILITY";get ta 5
     | _=>reject "TYPED_INNER_ROUTE" end in
    let (tb,tbody) := peel_lams 2 th in
    same (List.nth sb 0) (ntype ()) "TYPED_SOURCE_HANDLER_INDEX";
    same (List.nth tb 0) (ntype ()) "TYPED_TARGET_HANDLER_INDEX";
    same (List.nth sb 1) (expose (Ref.ref limit) (app (lift 1 (get sa 1)) [|rel 1|])) "TYPED_SOURCE_HANDLER_TYPE";
    same (List.nth tb 1) (expose (Ref.ref limit) (app (lift 1 (get ta 1)) [|rel 1|])) "TYPED_TARGET_HANDLER_TYPE";
    let sty := checked_type sc (NativeRewrite.NativeRewrite.native (get sa 1)) limit in
    let tty := checked_type tc (NativeRewrite.NativeRewrite.native (get ta 1)) limit in
    need (NativeBridge.NativeBridge.context_conv (kernel_context tc limit) (remap_by_origins sc tc pairs sty limit) tty limit) "TYPED_PREDICATE_TYPE_DRIFT";
    log "ACTUAL_TYPED_PREDICATE_PRODUCER_SAME_RESTORED_EVIDENCE";
    log "ACTUAL_TYPED_HANDLER_TYPE";log (match rt with Direct=>"ACTUAL_TYPED_DIRECT" | Negative=>"ACTUAL_TYPED_NEGATIVE" | _=>"ACTUAL_TYPED_UNKNOWN" end);
    same (get e 0) (ens v) "BRIDGE_TRANSPORT_DOMAIN";
    same (get e 2) (lam (ens v) (card (lift 1 v) (rel 1) (lift 1 (get qa ki)))) "BRIDGE_TRANSPORT_MOTIVE";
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
    let ty := checked_type tc (NativeRewrite.NativeRewrite.native (get qa slot)) limit in
    need (NativeBridge.NativeBridge.context_conv (kernel_context tc limit) ty (card v y (get qa ki)) limit) "BRIDGE_RESTORED_EVIDENCE_TYPE";
    let oldty := checked_type sc (NativeRewrite.NativeRewrite.native sp) limit in
    let newty := checked_type tc (NativeRewrite.NativeRewrite.native tp) limit in
    let required := fun p=>let x := app constr:(@ex) [|ntype ();p|] in
      match rt with Direct=>x | Negative=>neg (neg x) | _=>reject "TYPED_INNER_ROUTE" end in
    need (NativeBridge.NativeBridge.context_conv (kernel_context sc limit) oldty (required (get sa 1)) limit) "TYPED_SOURCE_PRODUCER_TYPE";
    need (NativeBridge.NativeBridge.context_conv (kernel_context tc limit) newty (required (get ta 1)) limit) "TYPED_TARGET_PRODUCER_TYPE";
    log "ACTUAL_TYPED_PRODUCER_TYPES";
    (* Inspect actual wrapper application independently of the builder.
       Both actual handler prefixes must literally be their own predicate
       arguments lifted under the two new binders. The final subproof is
       separately inspected by the existing exact-leaf audit. *)
    let (wh,wa) := TypedContracts.TypedContracts.head sbody in
    let (vh,va) := TypedContracts.TypedContracts.head tbody in
    if Constr.equal wh constr:(cardinal_unicity) then
      same vh constr:(Local.equal_counts) "TYPED_ACTUAL_LEAF_HEAD"
    else
      (let bp := down 2 (4::ip) in
       let bq := down 2 ((match rt with Direct=>4 | _=>6 end)::iq) in
       let (sctx,_) := app_at normalized bp limit in
       let (tctx,_) := app_at actual bq limit in
       need (Int.equal (Array.length wa) (Int.add count 4)) "TYPED_ACTUAL_CONSUMER_SOURCE_ARITY";
       need (Int.equal (Array.length va) (Array.length wa)) "TYPED_ACTUAL_CONSUMER_TARGET_ARITY";
       same (remap_by_origins sctx tctx pairs wh limit) vh "TYPED_ACTUAL_CONSUMER_HEAD";
       List.iter (fun i=>same (get wa i) (lift 2 (get psa i)) "TYPED_ACTUAL_CONSUMER_SOURCE_PREFIX";
        same (get va i) (lift 2 (get pta i)) "TYPED_ACTUAL_CONSUMER_TARGET_PREFIX") ids;
       origin_is sctx (get wa count) (4::ip) "TYPED_ACTUAL_CONSUMER_SOURCE_WITNESS";
       origin_is sctx (get wa (Int.add count 1)) (down 1 (4::ip)) "TYPED_ACTUAL_CONSUMER_SOURCE_EVIDENCE";
       let hp := (match rt with Direct=>4 | _=>6 end)::iq in
       origin_is tctx (get va count) hp "TYPED_ACTUAL_CONSUMER_TARGET_WITNESS";
       origin_is tctx (get va (Int.add count 1)) (down 1 hp) "TYPED_ACTUAL_CONSUMER_TARGET_EVIDENCE";
       same (remap_by_origins sctx tctx pairs (get wa (Int.add count 2)) limit) (get va (Int.add count 2)) "TYPED_ACTUAL_CONSUMER_COUNT";
       let _ := checked_type sctx (NativeRewrite.NativeRewrite.native sbody) limit in
       let _ := checked_type tctx (NativeRewrite.NativeRewrite.native tbody) limit in
       log "ACTUAL_TYPED_EVIDENCE_CONSUMER_PASS");
    log_num "ACTUAL_TYPED_ARGUMENT_COUNT " count;
    log_num "ACTUAL_TYPED_EVIDENCE_SLOT " slot;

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
  Message.print (Message.concat (Message.of_string "ACTUAL_TYPED_PREDICATE_RECEIPT_PASS ") (Message.of_string label)).
End TypedPredicateAudit.
