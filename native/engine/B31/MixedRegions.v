(* B31: one bounded, typed traversal for heterogeneous Prop regions.
   Native source/target frames and path maps; no tactic proof search.
   Proof regions include case branches and local proof definitions.
   Data, indices and motive annotations are transported without rewriting.
   Explicit constructive existential consumers and extensionality transport
   are local contracts, not theorem-name dispatch. *)
From Coq Require Import Sets.Ensembles Logic.Classical_Prop.
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt.
From B30 Require Import EqualityTransport.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
 NativeExact.NativeExact NativeRegions.NativeRegions.
Module MixedRegions.
Ltac2 key t := NativeRewrite.NativeRewrite.constant_of (NativeRewrite.NativeRewrite.native t).
Ltac2 is_head h c := NativeRewrite.NativeRewrite.is_const (key c) h.
Ltac2 nt t := NativeRewrite.NativeRewrite.native t.
Ltac2 en t := encode (Ref.ref 18000) t.
Ltac2 ct ctx t limit := checked_type ctx (nt t) limit.
Ltac2 cv ctx a b limit := types_conv ctx (nt a) (nt b) limit.
Ltac2 is_prop ctx t limit := String.equal (EqualityTransport.EqualityTransport.sort_of ctx t limit) "PROP".
Ltac2 remap sc tc pairs t limit := RegionAudit.RegionAudit.remap_by_origins sc tc pairs t limit.
Ltac2 copied sc tc pairs t limit := nt (remap sc tc pairs (en t) limit).
Ltac2 type_check sc tc pairs s d limit :=
 let expected := remap sc tc pairs (checked_type sc s limit) limit in
 let actual := checked_type tc d limit in
 need (cv tc expected actual limit) "MIXED_OPEN_TYPE_DRIFT".
Ltac2 Type route := [ ExNegative | ExDirect | EqTransport (bool) | DropEqualityLet ].
Ltac2 Type trace := [ Trace (path,path,route,(path * path) list,path option) ].
Ltac2 eq_ext ctx h a :=
 if EqualityTransport.EqualityTransport.is_elim h then
   (if Int.equal (Array.length a) 6 then
     let (_,e) := EqualityTransport.EqualityTransport.evidence ctx (en (get a 5)) in
     match EqualityTransport.EqualityTransport.ext_args e with Some _=>true | None=>false end
    else false)
 else false.
Ltac2 ext_value ctx t :=
 let (_,e) := EqualityTransport.EqualityTransport.evidence ctx (en t) in
 match EqualityTransport.EqualityTransport.ext_args e with Some _=>true | None=>false end.
Ltac2 interesting t limit :=
 let yes := Ref.ref false in
 walk (Ref.ref limit) (fun _ _ t=>match t with
 | IRApp h _ =>
   if List.exist (is_head h) [constr:(@ex_ind);constr:(@NNPP);constr:(Extensionality_Ensembles)]
      then Ref.set yes true
   else if EqualityTransport.EqualityTransport.is_elim h then Ref.set yes true else ()
 | _=>() end) [] [] t;
 Ref.get yes.
Ltac2 pick_neg ctx a limit :=
 let p := en (get a 4) in
 let a0 := en (get a 0) in let pred := en (get a 1) in let c := en (get a 2) in
 match get a 4 with
 | IRApp h b =>
   if is_head h constr:(@NNPP) then
     (need (Int.equal (Array.length b) 2) "MIXED_NNPP_ARITY";
      let target := en (get b 0) in
      let exty := app constr:(@ex) [|a0;pred|] in
      need (cv ctx target exty limit) "MIXED_EXISTENTIAL_TARGET";
      need (cv ctx (ct ctx p limit) exty limit) "MIXED_PRODUCER_TYPE";
      let (s,o) := NativeRewrite.NativeRewrite.required_stability ctx (nt constr:(Stable)) (nt c) limit in
      Some (s,o,get b 1))
   else None
 | _=>None end.
Ltac2 rec plan fuel limit sc tc pairs p q t traces :=
 tick fuel;
 let copy := fun x=>copied sc tc pairs x limit in
 let map := fun x=>remap sc tc pairs x limit in
 let below := fun i j x=>plan fuel limit sc tc pairs (i::p) (j::q) x traces in
 let record := fun r o=>Ref.set traces (Trace p q r pairs o::Ref.get traces) in
 let d := match t with
 | IRLam n r ty b =>
   let ty' := copy ty in
   IRLam n r ty' (plan fuel limit (BindFrame p n r ty::sc) (BindFrame q n r ty'::tc)
      ((p,q)::pairs) (1::p) (1::q) b traces)
 | IRLet n r ty v b =>
   if ext_value sc v then
    (record DropEqualityLet None;
     (* The dropped binder has no target slot: any surviving reference fails. *)
     plan fuel limit (LetFrame p n r ty v::sc) tc pairs (2::p) q b traces)
   else
    (let ty' := copy ty in
     let v' := if Bool.and (interesting v limit) (is_prop sc (en v) limit)
                then below 1 1 v else copy v in
     IRLet n r ty' v' (plan fuel limit (LetFrame p n r ty v::sc) (LetFrame q n r ty' v'::tc)
        ((p,q)::pairs) (2::p) (2::q) b traces))
 | IRCase ci pred r inv scr arms =>
   need (is_prop sc (en t) limit) "MIXED_NONPROP_CASE";
   let inv' := match inv with Some xs => Some (Array.map copy xs) | None => None end in
   let arms' := map_case_arms p q arms (fun p' q' arm =>
     if interesting arm limit then plan fuel limit sc tc pairs p' q' arm traces
     else copy arm) in
   IRCase ci (copy pred) r inv' (copy scr) arms'
 | IRApp h a =>
    if is_head h constr:(@ex_ind) then
      (need (Int.equal (Array.length a) 5) "MIXED_EX_ARITY";
       need (is_prop sc (en t) limit) "MIXED_EX_NONPROP";
       match pick_neg sc a limit with
       | Some (s,o,e) =>
         let branch := below 4 6 (get a 3) in
         let ev := plan fuel limit sc tc pairs (2::5::p) (5::q) e traces in
         let out := app constr:(@open_nn)
          [|en (copy (get a 0));en (copy (get a 1));en (copy (get a 2));
            en (copy s);en ev;en branch|] in
         record ExNegative (Some o); nt out
       | None =>
         let a' := Array.mapi (fun i x=>if Int.lt 2 i then below (Int.add 1 i) (Int.add 1 i) x else copy x) a in
         record ExDirect None; IRApp (copy h) a'
       end)
    else if eq_ext sc h a then
      (need (is_prop sc (en t) limit) "MIXED_COMPUTATION_UNVERIFIED";
       let (x,y,ss,i,o,flip) := EqualityTransport.EqualityTransport.contract sc h a limit in
       let proof := below 4 4 (get a 3) in
       let out := app (map (rel i)) [|map x;map y;map ss;en proof|] in
       record (EqTransport flip) (Some o); nt out)
    else
      (let h' := copy h in
       let a' := Array.mapi (fun i x=>
        if interesting x limit then
         (need (is_prop sc (en x) limit) "MIXED_NONPROP_OR_TYPE_REGION";
          below (Int.add 1 i) (Int.add 1 i) x)
        else copy x) a in
       (* Check each dependent prefix in the target context, not just result. *)
       let use := fun i=>let n := Int.add i 1 in
          let s := app (en h) (Array.map en (Array.sub a 0 n)) in
          let d := app (en h') (Array.map en (Array.sub a' 0 n)) in
          need (cv tc (map (ct sc s limit)) (ct tc d limit) limit) "MIXED_DEPENDENT_PREFIX_DRIFT" in
       Array.iteri (fun i _=>use i) a';
       IRApp h' a')
 | IRFix _ _ _ _=>reject "MIXED_RECURSIVE_UNSUPPORTED"
 | IRCoFix _ _ _=>reject "MIXED_RECURSIVE_UNSUPPORTED"
 | _=>copy t
 end in
 type_check sc tc pairs t d limit; d.
Ltac2 forbidden ir limit :=
 List.iter (fun c=> need (Bool.neg (NativeRewrite.NativeRewrite.contains_constant (key c) ir limit)) "MIXED_RETAINED_AXIOM")
 [constr:(@NNPP);constr:(@classic);constr:(Extensionality_Ensembles)].
Ltac2 count r traces :=
 List.length (List.filter (fun tr=>match tr with Trace _ _ k _ _=>r k end) traces).
Ltac2 candidate src limit :=
 let raw := checked_body src limit in
 RegionAudit.RegionAudit.check_source src true;
 need (is_prop [] src limit) "MIXED_ROOT_NONPROP";
 let traces := Ref.ref [] in
 let out := plan (Ref.ref limit) limit [] [] [] [] [] (nt raw) traces in
 forbidden out limit;
 let ts := Ref.get traces in
 need (Int.lt 0 (count (fun k=>match k with ExNegative=>true | _=>false end) ts)) "MIXED_NO_NEGATIVE_SITE";
 need (Int.lt 0 (count (fun k=>match k with EqTransport _=>true | _=>false end) ts)) "MIXED_NO_EQUALITY_SITE";
 let dst := rebuild_checked out limit in
 need (cv [] (Constr.type src) (Constr.type dst) limit) "MIXED_ROOT_TYPE_DRIFT";
 (dst,ts).
(* Independent structural inventory and actual declaration readback. *)
Ltac2 Type kind := [ NegSite | DirSite | EqSite ].
Ltac2 eq_kind a b :=
 match a with
 | NegSite=>match b with NegSite=>true | _=>false end
 | DirSite=>match b with DirSite=>true | _=>false end
 | EqSite=>match b with EqSite=>true | _=>false end end.
Ltac2 source_sites raw limit :=
 let out := Ref.ref [] in
 walk (Ref.ref limit) (fun p ctx t=>match t with
 | IRApp h a=>
   if is_head h constr:(@ex_ind) then
    (need (Int.equal (Array.length a) 5) "MIXED_SOURCE_EX_ARITY";
     let k := match get a 4 with IRApp h _=>if is_head h constr:(@NNPP) then NegSite else DirSite | _=>DirSite end in
     Ref.set out ((p,k)::Ref.get out))
   else if eq_ext ctx h a then Ref.set out ((p,EqSite)::Ref.get out) else ()
 | _=>() end) [] [] (nt raw); Ref.get out.
Ltac2 lookup_site p k rows :=
 need (Int.equal 1 (List.length (List.filter (fun (q,j)=>Bool.and (same_path p q) (eq_kind k j)) rows))) "MIXED_SOURCE_SITE_COVERAGE".
Ltac2 pair p q := log_path "MIXED_SOURCE_SITE " p; log_path "MIXED_TARGET_SITE " q.
Ltac2 audit_trace raw actual limit tr :=
 match tr with Trace p q r pairs o=>
 let (sc,s) := app_at raw p limit in let (tc,d) := app_at actual q limit in
 let map := fun x=>remap sc tc pairs x limit in
 let compared := fun x y=>same (map x) y "MIXED_READBACK_ARGUMENT_ORIGIN" in
 let witness := fun w v=>
   let o := match o with Some o=>o | None=>reject "MIXED_TRACE_WITNESS_MISSING" end in
   RegionAudit.RegionAudit.origin_is sc w o "MIXED_SOURCE_WITNESS_ORIGIN";
   let z := match RegionAudit.RegionAudit.map_origin pairs o with Some x=>x | None=>reject "MIXED_UNMAPPED_WITNESS" end in
   RegionAudit.RegionAudit.origin_is tc v z "MIXED_TARGET_WITNESS_ORIGIN";
   compared w v; log_path "MIXED_WITNESS_SOURCE " o; log_path "MIXED_WITNESS_TARGET " z in
 type_check sc tc pairs (nt s) (nt d) limit;
 (match r with
 | ExNegative=>
   let sa := args s constr:(@ex_ind) 5 "MIXED_READBACK_SOURCE_EX" in
   let da := args d constr:(@open_nn) 6 "MIXED_READBACK_TARGET_NEG" in
   List.iter (fun i=>compared (get sa i) (get da i)) [0;1;2];
   let (s0,_,e) := match pick_neg sc (Array.map nt sa) limit with Some x=>x | None=>reject "MIXED_READBACK_NEG" end in
   witness (en s0) (get da 3);
   (* Original negative evidence must be structurally preserved in this
      audit lane; transformed evidence is deliberately unsupported. *)
   compared (en e) (get da 4);
   log "MIXED_ACTUAL_NEGATIVE"
 | ExDirect=>
   let sa := args s constr:(@ex_ind) 5 "MIXED_READBACK_SOURCE_EX" in
   let da := args d constr:(@ex_ind) 5 "MIXED_READBACK_TARGET_EX" in
   List.iter (fun i=>compared (get sa i) (get da i)) [0;1;2;4];
   log "MIXED_ACTUAL_DIRECT"
 | EqTransport flip=>
   let (h,a) := split_app s "MIXED_READBACK_EQ" in
   let (x,y,ss,i,_,f) := EqualityTransport.EqualityTransport.contract sc (nt h) (Array.map nt a) limit in
   need (Bool.equal flip f) "MIXED_EQ_DIRECTION_DRIFT";
   let (hh,aa) := split_app d "MIXED_READBACK_EQ_TARGET" in
   need (Int.equal (Array.length aa) 4) "MIXED_TARGET_EQ_ARITY";
   witness (rel i) hh; compared x (get aa 0); compared y (get aa 1); compared ss (get aa 2);
   log (if flip then "MIXED_ACTUAL_EQ_REVERSE" else "MIXED_ACTUAL_EQ_FORWARD")
 | DropEqualityLet=>
   (match nt s with IRLet _ _ _ v _=>need (ext_value sc v) "MIXED_READBACK_DROP_NONEXT" | _=>reject "MIXED_READBACK_DROP_NOT_LET" end);
   log "MIXED_ACTUAL_DROP_EQUALITY_LET"
 end);
 pair p q
 end.
Ltac2 audit src dst limit :=
 let raw := checked_body src limit in let actual := checked_body dst limit in
 let (expected,ts) := candidate src limit in
 same expected actual "MIXED_ACTUAL_BODY_DRIFT";
 Receipt.Receipt.same_type src dst limit;
 let rows := source_sites raw limit in
 let n := count (fun r=>match r with DropEqualityLet=>false | _=>true end) ts in
 need (Int.equal n (List.length rows)) "MIXED_SOURCE_SITE_COUNT";
 List.iter (fun tr=>match tr with Trace p _ r _ _=>
   (match r with ExNegative=>lookup_site p NegSite rows | ExDirect=>lookup_site p DirSite rows
     | EqTransport _=>lookup_site p EqSite rows | DropEqualityLet=>() end);
   audit_trace raw actual limit tr end) ts;
 (* Explicit output inventory of the two existential forms; no silent extras. *)
 let neg := Ref.ref 0 in let dir := Ref.ref 0 in
 walk (Ref.ref limit) (fun _ _ t=>match t with IRApp h _=>
   if is_head h constr:(@open_nn) then Ref.set neg (Int.add 1 (Ref.get neg))
   else if is_head h constr:(@ex_ind) then Ref.set dir (Int.add 1 (Ref.get dir)) else () | _=>() end) [] [] (nt actual);
 need (Int.equal (Ref.get neg) (count (fun r=>match r with ExNegative=>true | _=>false end) ts)) "MIXED_OUTPUT_NEG_COUNT";
 need (Int.equal (Ref.get dir) (count (fun r=>match r with ExDirect=>true | _=>false end) ts)) "MIXED_OUTPUT_DIRECT_COUNT";
 RegionAudit.RegionAudit.require_closed dst;
 log_num "MIXED_SITE_COUNT " n;
 log "MIXED_RECEIPT_PASS".
End MixedRegions.
