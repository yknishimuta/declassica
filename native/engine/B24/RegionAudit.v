(* Independently inspect actual source and generated Qed bodies. Native
   comparisons use lexical paths, never textual binder names or proof
   irrelevance. This module is a result gate, not a transformation rule. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite NativeAssumptions.
From B23 Require Import NativeExact NativeParts.
From B24 Require Import NativeRegions.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions NativeAssumptions.NativeAssumptions.
Module RegionAudit.
Ltac2 origin_of ctx t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Rel r =>
    (match origin ctx r with Some p => p | None => reject "READBACK_DANGLING_ORIGIN" end)
  | _ => reject "READBACK_EXPECTED_REL" end.
Ltac2 origin_is ctx t p why := need (same_path (origin_of ctx t) p) why.
Ltac2 rec frame_index i ctx p :=
  match ctx with
  | [] => None
  | fr::tail => if same_path (frame_id fr) p then Some i else frame_index (Int.add i 1) tail p
  end.
Ltac2 map_origin pairs p :=
  match List.filter (fun x => let (s,_) := x in same_path p s) pairs with
  | [(_,q)] => Some q | [] => None | _ => reject "READBACK_ORIGIN_MAP_AMBIGUOUS" end.
Ltac2 step_path n := 4::down n [].
Ltac2 base_pairs n :=
  let rec outer i :=
    if Int.equal i n then [] else (down i [],down i [])::outer (Int.add i 1) in
  let s := step_path n in let t := step_path (Int.add n 2) in
  let step := List.map (fun i => (down i s,down i t)) [0;1;2;4;5] in
  List.append (outer 0) (List.append step [(down 6 s,down 7 t)]).
Ltac2 route_pairs t :=
  match t with SiteTrace p q r =>
    match r with
    | Copy => [(4::p,down 1 (6::q))]
    | Direct => [(4::p,4::q);(down 1 (4::p),down 1 (4::q))]
    | Negative => [(4::p,6::q);(down 1 (4::p),down 1 (6::q))]
    end
  end.
(* Independent path-based transport for literal producers/evidence.
   Unlike the builder's successor-level calculation, this uses actual
   source/target context frames collected by the B22 native walker. *)
Ltac2 remap_by_origins sc tc pairs t limit :=
  let slots := List.map (fun fr =>
    match map_origin pairs (frame_id fr) with
    | Some p => frame_index 1 tc p | None => None end) sc in
  let fuel := Ref.ref limit in
  let rec scan d t :=
    tick fuel;
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Rel r =>
      if Int.lt d r then
        (match List.nth_opt slots (Int.sub (Int.sub r d) 1) with
          | Some (Some _) => () | _ => reject "READBACK_UNMAPPED_FREE_ORIGIN" end)
      else ()
    | _ => Constr.Unsafe.iter_with_binders (fun d _ => Int.add d 1) scan d t
    end in
  scan 0 t;
  Constr.Unsafe.substnl (List.map (fun x => match x with Some i=>rel i | None=>constr:(I) end) slots) 0 t.
Ltac2 audit_site raw source actual n pairs tr limit :=
  match tr with SiteTrace p q r =>
    let (_,rawsite) := app_at raw p limit in
    let (sc,ssite) := app_at source p limit in
    let (tc,tsite) := app_at actual q limit in
    let ra := args rawsite constr:(@ex_ind) 5 "READBACK_RAW_EX" in
    let sa := args ssite constr:(@ex_ind) 5 "READBACK_SOURCE_EX" in
    same (expose (Ref.ref limit) (get ra 4)) (get sa 4) "READBACK_EXPOSURE_PRODUCER_DRIFT";
    let ta := args tsite (route_head r) (match r with Direct=>5 | _=>6 end) "READBACK_TARGET_SITE" in
    let _ := app_at source (5::p) limit in
    let _ := app_at actual (5::q) limit in
    (match r with
    | Copy =>
      let a := args (get sa 4) constr:(cardinal_Im_intro) 6 "READBACK_COPY_SOURCE" in
      let b := args (get ta 4) constr:(gen_copy) 6 "READBACK_COPY_TARGET" in
      List.iter (fun i => same (remap_by_origins sc tc pairs (get a i) limit)
                              (get b (match i with 2=>3 | 3=>2 | _=>i end)) "READBACK_COPY_ARGUMENT_DRIFT") [0;1;2;3;4;5];
      origin_is sc (get a 5) (down 2 (step_path n)) "READBACK_SOURCE_CARDINAL_ORIGIN";
      origin_is tc (get b 5) (down 2 (step_path (Int.add n 2))) "READBACK_TARGET_CARDINAL_ORIGIN";
      pairpath "ACTUAL_COPY_PRODUCER " (5::p) (5::q)
    | Direct =>
      same (remap_by_origins sc tc pairs (get sa 4) limit) (get ta 4) "READBACK_DIRECT_PRODUCER_DRIFT";
      pairpath "ACTUAL_LITERAL_PRODUCER " (5::p) (5::q)
    | Negative =>
      let na := args (get sa 4) constr:(@NNPP) 2 "READBACK_NEGATIVE_SOURCE" in
      same (remap_by_origins sc tc pairs (get na 1) limit) (get ta 4) "READBACK_NEGATIVE_EVIDENCE_DRIFT";
      pairpath "ACTUAL_NEGATIVE_EVIDENCE " (2::5::p) (5::q)
    end);
    pairpath "ACTUAL_SITE " p q
  end.
Ltac2 owner_route traces wp wq :=
  match List.filter (fun tr => match tr with SiteTrace p q _ =>
    Bool.and (same_path p wp) (same_path q wq) end) traces with
  | [SiteTrace _ _ r] => r | _ => reject "READBACK_OWNER_SITE_DRIFT" end.
Ltac2 check_eq direction e :=
  match direction with
  | Forward => args e constr:(@eq_ind) 6 "READBACK_FORWARD_DIRECTION"
  | Reverse => args e constr:(@eq_ind_r) 6 "READBACK_REVERSE_DIRECTION"
  end.
Ltac2 eq_evidence direction ea :=
  match direction with
  | Forward => get ea 5
  | Reverse =>
    let es := args (get ea 5) constr:(@eq_sym) 4 "READBACK_EQ_SYM" in
    same (get es 1) (get ea 1) "READBACK_EQ_SYM_SOURCE";
    same (get es 2) (get ea 4) "READBACK_EQ_SYM_TARGET";
    get es 3
  end.
Ltac2 audit_leaf source actual n traces tr limit :=
  match tr with LeafTrace p q wp wq dir =>
    let (sc,s) := app_at source p limit in
    let (tc,t) := app_at actual q limit in
    let a := args s constr:(cardinal_unicity) 6 "READBACK_SOURCE_LEAF" in
    let b := args t constr:(Local.equal_counts) 8 "READBACK_TARGET_LEAF" in
    let sad := args (get a 5) constr:(card_add) 6 "READBACK_SOURCE_CARD_ADD" in
    let tad := args (get b 7) constr:(card_add) 6 "READBACK_TARGET_CARD_ADD" in
    let se := check_eq dir (get sad 3) in let te := check_eq dir (get tad 3) in
    let sp := step_path n in let tp := step_path (Int.add n 2) in
    origin_is sc (get se 1) (4::wp) "READBACK_SOURCE_WITNESS_K";
    origin_is sc (get se 3) (down 1 (4::wp)) "READBACK_SOURCE_WITNESS_CB";
    let si := args (eq_evidence dir se) (let (h,_) := split_app (eq_evidence dir se) "READBACK_SOURCE_IH" in h) 2 "READBACK_SOURCE_IH_ARITY" in
    let (sh,_) := split_app (eq_evidence dir se) "READBACK_SOURCE_IH" in
    origin_is sc sh (down 3 sp) "READBACK_SOURCE_IH_ORIGIN";
    same (get si 0) (get se 1) "READBACK_SOURCE_IH_INDEX";
    same (get si 1) (get se 3) "READBACK_SOURCE_IH_PROOF";
    let (th,ti) := split_app (eq_evidence dir te) "READBACK_TARGET_IH" in
    need (Int.equal (Array.length ti) 4) "READBACK_TARGET_IH_ARITY";
    origin_is tc th (down 3 tp) "READBACK_TARGET_IH_ORIGIN";
    same (get ti 1) (get te 1) "READBACK_TARGET_IH_INDEX";
    same (get ti 2) (get te 3) "READBACK_TARGET_IH_PROOF";
    let r := owner_route traces wp wq in
    (match r with
     | Copy =>
       origin_is tc (get ti 0) (6::wq) "READBACK_TARGET_COPY_B";
       origin_is tc (get ti 1) (down 1 (6::wq)) "READBACK_TARGET_COPY_K";
       origin_is tc (get ti 2) (down 2 (6::wq)) "READBACK_TARGET_COPY_CB";
       origin_is tc (get ti 3) (down 3 (6::wq)) "READBACK_TARGET_COPY_SB"
     | _ =>
       let base := (match r with Direct=>4 | _=>6 end)::wq in
       origin_is tc (get ti 1) base "READBACK_TARGET_LITERAL_K";
       origin_is tc (get ti 2) (down 1 base) "READBACK_TARGET_LITERAL_CB";
       let s := args (get ti 3) constr:(gen_refl) 2 "READBACK_LITERAL_REFL" in
       same (get s 1) (get ti 0) "READBACK_LITERAL_CARRIER"
     end);
    same (get tad 1) (get ti 0) "READBACK_TARGET_ADD_CARRIER";
    same (get te 2) (eqmot (get tad 0) (get ti 0)) "READBACK_TARGET_TRANSPORT_MOTIVE";
    let iso := args (get b 5) constr:(gen_iso) 9 "READBACK_TARGET_ISO" in
    same (get iso 6) (get ti 0) "READBACK_ISO_CARRIER";
    same (get iso 8) (get ti 3) "READBACK_ISO_SAME_SET";
    let miss := args (get tad 5) constr:(gen_miss) 9 "READBACK_TARGET_MISS" in
    same (get miss 5) (get ti 0) "READBACK_MISS_CARRIER";
    same (get miss 8) (get ti 3) "READBACK_MISS_SAME_SET";
    origin_is tc (get miss 7) (down 5 tp) "READBACK_TARGET_FRESHNESS";
    origin_is sc (get a 3) (4::down 7 sp) "READBACK_SOURCE_SUCCESSOR_PROOF";
    origin_is tc (get b 6) (down 8 tp) "READBACK_TARGET_SUCCESSOR_PROOF";
    (* Read the actual source injectivity/freshness applications under their
       lambda; compare global-prefix origin of the captured injection. *)
    let (ic,it) := app_at source (1::1::6::6::p) limit in
    let ie := args it constr:(In_Image_elim) 7 "READBACK_SOURCE_INJECTION" in
    let (fc,ft) := app_at source (1::6::6::p) limit in
    let (fh,_) := split_app ft "READBACK_SOURCE_FRESH" in
    origin_is fc fh (down 5 sp) "READBACK_SOURCE_FRESHNESS";
    need (same_path (origin_of ic (get ie 4)) (origin_of tc (get miss 6))) "READBACK_INJECTIVITY_ORIGIN";
    pairpath "ACTUAL_LEAF " p q;
    pairpath "ACTUAL_WITNESS_OWNER " wp wq;
    pairpath "ACTUAL_WITNESS_COUNT_ORIGIN " (origin_of sc (get se 1)) (origin_of tc (get te 1));
    pairpath "ACTUAL_WITNESS_PROOF_ORIGIN " (origin_of sc (get se 3)) (origin_of tc (get te 3));
    log (match dir with Forward=>"ACTUAL_EQ_FORWARD" | Reverse=>"ACTUAL_EQ_REVERSE" end)
  end.
Ltac2 require_closed dst :=
  match assumptions dst with
  | [] => log "OUTPUT_NATIVE_ASSUMPTIONS_EMPTY"
  | rows =>
    List.iter (fun a => let (_,key,_) := a in
      Message.print (Message.concat (Message.of_string "OUTPUT_RETAINED_DEPENDENCY ") (Message.of_string key))) rows;
    reject "OUTPUT_ASSUMPTION_REJECTED"
  end.
Ltac2 check_source src hasclassic :=
  let ck := NativeRewrite.constant_of (NativeRewrite.native constr:(classic)) in
  let ek := NativeRewrite.constant_of (NativeRewrite.native constr:(Extensionality_Ensembles)) in
  let sa := List.filter (fun a =>
    let (kind,key,_) := a in
    if String.equal kind "SOURCE_CORELIB_EQ_INDEX_POLICY" then
      (Message.print (Message.concat (Message.of_string "SOURCE_KERNEL_BASIS ") (Message.of_string key)); false)
    else true) (assumptions src) in
  let is_axiom k a := let (s,_,c) := a in
    if String.equal s "AXIOM_CONSTANT" then match c with Some c=>Constant.equal c k | None=>false end else false in
  need (Int.equal (List.length sa) (if hasclassic then 2 else 1)) "READBACK_SOURCE_ASSUMPTION_COUNT";
  need (List.exist (is_axiom ek) sa) "READBACK_SOURCE_EXT_IDENTITY";
  need (Bool.equal hasclassic (List.exist (is_axiom ck) sa)) "READBACK_SOURCE_CLASSIC_IDENTITY";
  List.iter (fun a => let (_,key,_) := a in Message.print (Message.concat (Message.of_string "SOURCE_AXIOM_NATIVE ") (Message.of_string key))) sa.
Ltac2 readback label src dst nsites nleaves hasclassic limit :=
  let raw := checked_body src limit in
  let actual := checked_body dst limit in
  let (candidate,traces,leaves,normalized) := transform src limit in
  same actual candidate "ACTUAL_NATIVE_BODY_DRIFT";
  same (Constr.type src) (Constr.type dst) "ACTUAL_PUBLIC_TYPE_SYNTAX_DRIFT";
  need (NativeBridge.NativeBridge.context_conv [] (Constr.type src) (Constr.type dst) limit) "ACTUAL_PUBLIC_TYPE_DRIFT";
  log "ACTUAL_PUBLIC_TYPE_IDENTICAL";
  need (Int.equal nsites (List.length traces)) "ACTUAL_EXPECTED_SITE_COUNT";
  need (Int.equal nleaves (List.length leaves)) "ACTUAL_EXPECTED_LEAF_COUNT";
  let (bs,_) := outer (Ref.ref limit) raw in let n := List.length bs in
  let pairs := List.append (base_pairs n) (List.flat_map route_pairs traces) in
  validate_target_sites actual traces limit;
  List.iter (fun t => audit_site raw normalized actual n pairs t limit) traces;
  List.iter (fun t => audit_leaf normalized actual n traces t limit) leaves;
  let cs := Ref.ref 0 in
  walk (Ref.ref limit) (fun _ _ t => match t with IRApp h _ =>
    if Constr.equal (encode (Ref.ref limit) h) constr:(Local.equal_counts) then Ref.set cs (Int.add (Ref.get cs) 1) else ()
    | _ => () end) [] [] (decode (Ref.ref limit) actual);
  need (Int.equal (Ref.get cs) nleaves) "ACTUAL_CONSUMER_COUNT_DRIFT";
  check_source src hasclassic;
  require_closed dst;
  Message.print (Message.concat (Message.of_string "ACTUAL_READBACK_PASS ") (Message.of_string label)).
End RegionAudit.
