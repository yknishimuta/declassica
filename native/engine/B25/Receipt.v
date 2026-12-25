(* Acceptance gates on actual Qed declarations. Native literal-region audit
   validates the real source/target path correspondence and binder telescope,
   not just the generated candidate or its convertibility. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr List Array Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite NativeAssumptions.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import TypedContracts ImageRegions LiteralRegions Dispatch.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions RegionAudit.RegionAudit TypedContracts.TypedContracts LiteralRegions.LiteralRegions NativeAssumptions.NativeAssumptions.
Module Receipt.
Ltac2 rec take n p :=
  if Int.le n 0 then [] else match p with []=>reject "RECEIPT_SHORT_PATH" | x::xs=>x::take (Int.sub n 1) xs end.
(* Independently derive target path from nearest source handler of a
   negative region. Source paths are absolute, in the raw body. *)
Ltac2 translated p trs :=
  let best := List.fold_left (fun b tr=>match tr with
    | LiteralTrace sp tq Negative _ _ _ =>
      let anchor := 4::sp in
      if ancestor anchor p then
        (match b with None=>Some (anchor,6::tq)
         | Some (x,_)=>if Int.lt (List.length x) (List.length anchor) then Some (anchor,6::tq) else b end)
      else b
    | _=>b end) None trs in
  match best with None=>p | Some (s,t)=>List.append (take (Int.sub (List.length p) (List.length s)) p) t end.
Ltac2 native_same a b limit why := same (encode (Ref.ref limit) a) (encode (Ref.ref limit) b) why.
Ltac2 rec frames sc tc trs limit :=
  match (sc,tc) with
  | ([],[])=>()
  | (s::ss,t::tt)=>
    need (same_path (translated (frame_id s) trs) (frame_id t)) "RECEIPT_BINDER_ORIGIN_DRIFT";
    (match (s,t) with
    | (BindFrame _ _ _ sty,BindFrame _ _ _ tty)=>native_same sty tty limit "RECEIPT_BINDER_TYPE_DRIFT"
    | (LetFrame _ _ _ sty sv,LetFrame _ _ _ tty tv)=>
      native_same sty tty limit "RECEIPT_LET_TYPE_DRIFT"; native_same sv tv limit "RECEIPT_LET_VALUE_DRIFT"
    | _=>reject "RECEIPT_FRAME_KIND_DRIFT" end);
    frames ss tt trs limit
  | _=>reject "RECEIPT_TELESCOPE_DRIFT"
  end.
Ltac2 check_refs sc tc src dst trs limit :=
  let sr := free sc src limit in let tr := free tc dst limit in
  need (Int.equal (List.length sr) (List.length tr)) "RECEIPT_FREE_ORIGIN_COUNT";
  List.iter (fun x=>need (List.exist (same_path (translated x trs)) tr) "RECEIPT_FREE_ORIGIN_DRIFT") sr.
Ltac2 audit_literal_site raw actual trs t limit :=
  match t with LiteralTrace p q rt stab tr yr =>
    need (same_path (translated p trs) q) "RECEIPT_SITE_PATH_MAP";
    let (sc,s) := app_at raw p limit in let (tc,a) := app_at actual q limit in
    frames sc tc trs limit;
    let sa := args s constr:(@ex_ind) 5 "RECEIPT_SOURCE_EX" in
    let ta := args a (route_head rt) (match rt with Direct=>5 | Negative=>6 | _=>reject "RECEIPT_LITERAL_COPY" end) "RECEIPT_TARGET_EX" in
    List.iter (fun i=>
      same (get sa i) (get ta i) "RECEIPT_LITERAL_INTERFACE";
      check_refs sc tc (get sa i) (get ta i) trs limit) [0;1;2];
    let srcp := get sa 4 in
    let srty := checked_type sc (NativeRewrite.NativeRewrite.native srcp) limit in
    need (List.equal same_path tr (free sc srcp limit)) "RECEIPT_SOURCE_TERM_LEDGER";
    need (List.equal same_path yr (free sc srty limit)) "RECEIPT_SOURCE_TYPE_LEDGER";
    let payload := match rt with
       | Direct => need (match stab with None=>true | _=>false end) "RECEIPT_DIRECT_STABILITY"; srcp
       | Negative =>
         let na := args srcp constr:(@NNPP) 2 "RECEIPT_SOURCE_NNPP" in
         (match stab with
         | Some Structural=>same (get ta 3) (structural_required (get sa 2)) "RECEIPT_STABILITY_PROOF";
           log "ACTUAL_STRUCTURAL_STABILITY"
         | Some (ContextWitness p0)=>
           origin_is tc (get ta 3) (translated p0 trs) "RECEIPT_STABLE_BINDER_ORIGIN";
           let _ := checked_type tc (NativeRewrite.NativeRewrite.native (get ta 3)) limit in
           log_path "ACTUAL_STABILITY_BINDER " p0
         | _=>reject "RECEIPT_MISSING_STABILITY" end);
         get na 1
       | _=>reject "RECEIPT_LITERAL_COPY" end in
    same payload (get ta 4) "RECEIPT_PAYLOAD_DRIFT";
    check_refs sc tc payload (get ta 4) trs limit;
    let pt := checked_type sc (NativeRewrite.NativeRewrite.native payload) limit in
    let qt := checked_type tc (NativeRewrite.NativeRewrite.native (get ta 4)) limit in
    same pt qt "RECEIPT_PAYLOAD_TYPE_DRIFT";
    check_refs sc tc pt qt trs limit;
    let h0 := if String.equal (route_name rt) "DIRECT" then 4 else 6 in
    let (sc1,_) := app_at raw (down 2 (4::p)) limit in
    let (tc1,_) := app_at actual (down 2 (h0::q)) limit in
    frames sc1 tc1 trs limit;
    (if Bool.or (NativeRewrite.NativeRewrite.contains_constant (key constr:(@eq_rect)) (NativeRewrite.NativeRewrite.native (get sa 1)) limit)
                (NativeRewrite.NativeRewrite.contains_constant (key constr:(@eq_rect)) (NativeRewrite.NativeRewrite.native payload) limit)
     then log "ACTUAL_EXPLICIT_EQ_TRANSPORT_PRESERVED" else ());
    pairpath (String.concat "" ["ACTUAL_LITERAL_";route_name rt;" "]) p q;
    log_num "ACTUAL_TERM_DEPENDENCIES " (List.length tr);
    log_num "ACTUAL_TYPE_DEPENDENCIES " (List.length yr)
  end.
Ltac2 same_type src dst limit :=
  same (Constr.type src) (Constr.type dst) "RECEIPT_PUBLIC_SYNTAX_DRIFT";
  need (NativeBridge.NativeBridge.context_conv [] (Constr.type src) (Constr.type dst) limit) "RECEIPT_PUBLIC_TYPE_DRIFT";
  log "ACTUAL_PUBLIC_TYPE_IDENTICAL".
Ltac2 source_classic_only src :=
  let a := assumptions src in
  match a with
  | [("AXIOM_CONSTANT",_,Some c)]=>need (Constant.equal c (key constr:(classic))) "RECEIPT_SOURCE_CLASSIC";
    log "ACTUAL_SOURCE_CLASSIC_ONLY"
  | _=>reject "RECEIPT_SOURCE_ASSUMPTIONS" end.
Ltac2 literal label src dst nsites nn limit :=
  let raw := checked_body src limit in let actual := checked_body dst limit in
  let (candidate,trs) := LiteralRegions.LiteralRegions.transform src limit in
  same actual candidate "RECEIPT_CANDIDATE_BODY_DRIFT";
  same_type src dst limit;
  need (Int.equal (List.length trs) nsites) "RECEIPT_EXPECTED_SITE_COUNT";
  let targets := LiteralRegions.LiteralRegions.site_paths actual true limit in
  need (Int.equal (List.length targets) nsites) "RECEIPT_ACTUAL_SITE_COUNT";
  need (Int.equal (List.length (List.filter (fun t=>match t with LiteralTrace _ _ Negative _ _ _=>true | _=>false end) trs)) nn) "RECEIPT_EXPECTED_NEGATIVE_COUNT";
  List.iter (fun t=>audit_literal_site raw actual trs t limit) trs;
  source_classic_only src; require_closed dst;
  Message.print (Message.concat (Message.of_string "ACTUAL_LITERAL_RECEIPT_PASS ") (Message.of_string label)).
Ltac2 image label src dst previous nsites nleaves limit :=
  let raw := checked_body src limit in let actual := checked_body dst limit in
  let (candidate,traces,leaves,normalized) := ImageRegions.ImageRegions.transform src limit in
  same actual candidate "RECEIPT_CANDIDATE_BODY_DRIFT";
  same_type src dst limit;
  same actual (checked_body previous limit) "REGISTRY_LEGACY_BODY_DRIFT";
  log "REGISTRY_LEGACY_BODY_IDENTICAL";
  need (Int.equal nsites (List.length traces)) "RECEIPT_IMAGE_SITE_COUNT";
  need (Int.equal nleaves (List.length leaves)) "RECEIPT_IMAGE_LEAF_COUNT";
  let (bs,_) := outer (Ref.ref limit) raw in let n := List.length bs in
  let pairs := List.append (base_pairs n) (List.flat_map route_pairs traces) in
  validate_target_sites actual traces limit;
  List.iter (fun t=>audit_site raw normalized actual n pairs t limit) traces;
  List.iter (fun t=>audit_leaf normalized actual n traces t limit) leaves;
  check_source src true; require_closed dst;
  Message.print (Message.concat (Message.of_string "ACTUAL_IMAGE_RECEIPT_PASS ") (Message.of_string label)).
End Receipt.
