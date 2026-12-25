(* Experimental native equality transport. Scope: lambda telescope and nested
   equality payloads, exact Ensemble extensionality evidence, unique local
   relation-stability witness. No inference of a missing witness. *)
From Coq Require Import Sets.Ensembles.
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import RegionAudit.
From B25 Require Import Receipt.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact.
Module EqualityTransport.
Ltac2 key t := NativeRewrite.constant_of (NativeRewrite.native t).
Ltac2 is_head t c := NativeRewrite.is_const (key c) t.
Ltac2 is_elim h := List.exist (fun c=>is_head h c)
 [constr:(@eq_ind);constr:(@eq_ind_r);constr:(@eq_rec);constr:(@eq_rec_r);constr:(@eq_rect);constr:(@eq_rect_r)].
Ltac2 reverse h := List.exist (fun c=>is_head h c) [constr:(@eq_ind_r);constr:(@eq_rec_r);constr:(@eq_rect_r)].
Ltac2 name h :=
 if is_head h constr:(@eq_ind) then "eq_ind" else
 if is_head h constr:(@eq_ind_r) then "eq_ind_r" else
 if is_head h constr:(@eq_rec) then "eq_rec" else
 if is_head h constr:(@eq_rec_r) then "eq_rec_r" else
 if is_head h constr:(@eq_rect) then "eq_rect" else "eq_rect_r".
Ltac2 natv t := NativeRewrite.native t.
Ltac2 enc t := encode (Ref.ref 12000) t.
Ltac2 ct ctx t limit := checked_type ctx (natv t) limit.
Ltac2 conv ctx a b limit := types_conv ctx (natv a) (natv b) limit.
Ltac2 sort_of ctx t limit :=
 let sort := ct ctx (ct ctx t limit) limit in
 if Constr.equal sort constr:(Prop) then "PROP"
 else if Constr.equal sort constr:(Set) then "SET" else
 match Constr.Unsafe.kind sort with
 | Constr.Unsafe.Sort _ => "OTHER_SORT" | _ => "SORT_UNEXPOSED" end.
Ltac2 rec expose_eq fuel ctx e :=
 tick fuel;
 match Constr.Unsafe.kind e with
 | Constr.Unsafe.Rel i =>
    (match List.nth_opt ctx (Int.sub i 1) with
    | Some (LetFrame _ _ _ _ v) => expose_eq fuel ctx (lift i (enc v))
    | _=> e end)
 | _=>e end.
(* Expose only a let-bound evidence and a single equality symmetry. *)
Ltac2 evidence ctx e :=
 let e := expose_eq (Ref.ref 64) ctx e in
 match Constr.Unsafe.kind e with
 | Constr.Unsafe.App h a =>
    if is_head (natv h) constr:(@eq_sym) then
      (need (Int.equal (Array.length a) 4) "EQ_SYM_ARITY"; (true,expose_eq (Ref.ref 64) ctx (get a 3)))
    else (false,e)
 | _=>(false,e) end.
Ltac2 ext_args e :=
 match Constr.Unsafe.kind e with
 | Constr.Unsafe.App h a =>
    if is_head (natv h) constr:(Extensionality_Ensembles) then
       (need (Int.equal (Array.length a) 4) "EQ_EXT_ARITY"; Some a)
    else None
 | _=>None end.
Ltac2 diagnose src limit :=
 let raw := checked_body src limit in
 walk (Ref.ref limit) (fun p ctx t =>
  match t with
  | IRApp h a =>
     if is_elim h then (
       log_path "EQ_SITE " p; log (name h); log_num "EQ_ARITY " (Array.length a);
       if Int.le 6 (Array.length a) then (
         let prefix := app (enc h) (Array.map enc (Array.sub a 0 6)) in
         let ty := ct ctx prefix limit in
         log (match sort_of ctx prefix limit with "PROP"=>"EQ_RESULT_PROP" | "SET"=>"EQ_RESULT_SET" | _=>"EQ_RESULT_OTHER_SORT" end);
         let (_,e) := evidence ctx (enc (get a 5)) in
         log (match ext_args e with Some _=>"EQ_EVIDENCE_ENSEMBLE_EXT" | None=>"EQ_EVIDENCE_OTHER" end);
         log (if reverse h then "EQ_REVERSE" else "EQ_FORWARD");
         let mot := enc (get a 2) in
         log (match Constr.Unsafe.kind mot with Constr.Unsafe.Lambda _ _=>"EQ_MOTIVE_LAMBDA" | _=>"EQ_MOTIVE_OTHER" end);
         let _ := ct ctx mot limit in
         let _ := ct ctx (enc (get a 5)) limit in
         let _ := ty in log "EQ_PREFIX_KERNEL_TYPED")
       else log "EQ_UNDERSATURATED")
      else ()
  | _=>() end) [] [] (natv raw);
 log "EQ_DIAGNOSTIC_COMPLETE_NONRECURSIVE".
Ltac2 witness_type u mot :=
 let e := ens u in
 prod e (prod (lift 1 e)
   (prod (subseteq (lift 2 u) (rel 2) (rel 1))
      (prod (app (lift 3 mot) [|rel 3|]) (app (lift 4 mot) [|rel 3|])))).
Ltac2 witness ctx wanted limit :=
 let rec loop frames i acc :=
   match frames with
   | []=>acc
   | f::rest=>
      let ty := ct ctx (rel i) limit in
      loop rest (Int.add i 1) (if conv ctx ty wanted limit then (i,frame_id f)::acc else acc)
   end in
 match loop ctx 1 [] with
 | [(i,p)] => (i,p)
 | []=>reject "EQ_STABLE_WITNESS_MISSING"
 | _=>reject "EQ_STABLE_WITNESS_AMBIGUOUS" end.
Ltac2 Type trace := [ EqTrace (path,path,bool) ].
(* Inspect source eliminator/evidence, validate carrier/endpoints and choose
   unique local witness from its precise type, never from binder spelling. *)
Ltac2 contract ctx h a limit :=
 need (Int.equal (Array.length a) 6) "EQ_EXACT_ARITY";
 let x := enc (get a 1) in let y := enc (get a 4) in let mot := enc (get a 2) in
 let (sym,e) := evidence ctx (enc (get a 5)) in
 let ea := match ext_args e with Some a=>a | None=>reject "EQ_EXT_EVIDENCE_UNSUPPORTED" end in
 let u := get ea 0 in
 need (conv ctx (enc (get a 0)) (ens u) limit) "EQ_CARRIER_DRIFT";
 let flip := Bool.equal sym (Bool.neg (reverse h)) in
 (* forward + no sym = false; reverse + no sym = true *)
 same (get ea 1) (if flip then y else x) "EQ_SOURCE_ENDPOINT_ORIGIN";
 same (get ea 2) (if flip then x else y) "EQ_TARGET_ENDPOINT_ORIGIN";
 let ss := get ea 3 in
 let ss := if flip then
   let a := app constr:(Included) [|u;y;x|] in
   let b := app constr:(Included) [|u;x;y|] in
   app constr:(conj) [|b;a;app constr:(@proj2) [|a;b;ss|];app constr:(@proj1) [|a;b;ss|]|]
   else ss in
 need (conv ctx (ct ctx ss limit) (subseteq u x y) limit) "EQ_RELATION_TYPE";
 let (i,origin) := witness ctx (witness_type u mot) limit in
 (x,y,ss,i,origin,flip).
Ltac2 rec rewrite_eq prop_only fuel ctx p t limit traces :=
 tick fuel;
 match t with
 | IRLam n r ty b=> IRLam n r ty (rewrite_eq prop_only fuel (BindFrame p n r ty::ctx) (1::p) b limit traces)
 | IRApp h a=>
   if is_elim h then
    (need (if prop_only then String.equal (sort_of ctx (enc t) limit) "PROP" else true) "EQ_COMPUTATION_UNVERIFIED";
     let (x,y,ss,i,o,flip) := contract ctx h a limit in
     let pr := rewrite_eq prop_only fuel ctx (4::p) (get a 3) limit traces in
     let out := app (rel i) [|x;y;ss;enc pr|] in
     need (conv ctx (checked_type ctx t limit) (ct ctx out limit) limit) "EQ_REPLACEMENT_TYPE";
     Ref.set traces (EqTrace p o flip::Ref.get traces);
     natv out)
   else t
 | _=>t end.
Ltac2 candidate prop_only src limit :=
 let raw := checked_body src limit in
 RegionAudit.RegionAudit.check_source src false;
 let traces := Ref.ref [] in
 let ir := rewrite_eq prop_only (Ref.ref limit) [] [] (natv raw) limit traces in
 need (Int.lt 0 (List.length (Ref.get traces))) "EQ_NO_SUPPORTED_SITE";
 let dst := rebuild_checked ir limit in
 need (conv [] (Constr.type src) (Constr.type dst) limit) "EQ_ROOT_TYPE";
 (dst,Ref.get traces).
Ltac2 transform src limit := candidate true src limit.
Ltac2 audit_candidate prop_only src dst limit :=
 let actual := checked_body dst limit in
 let (expected,traces) := candidate prop_only src limit in
 same expected actual "EQ_BODY_DRIFT";
 Receipt.Receipt.same_type src dst limit;
 List.iter (fun row=>match row with EqTrace p o flip=>
   let target := Ref.ref None in
   walk (Ref.ref limit) (fun q ctx t=> if same_path p q then Ref.set target (Some (ctx,t)) else ()) [] [] (natv actual);
   match Ref.get target with
   | None => reject "EQ_TARGET_PATH_MISSING"
   | Some (ctx,t) =>
      let (h,a) := split_app (enc t) "EQ_TARGET_APP" in
      need (Int.equal (Array.length a) 4) "EQ_TARGET_ARITY";
      RegionAudit.RegionAudit.origin_is ctx h o "EQ_TARGET_WITNESS_ORIGIN";
      let _ := ct ctx (enc t) limit in
      log_path "ACTUAL_EQ_SITE " p;
      log_path "ACTUAL_EQ_WITNESS " o;
      log (if flip then "ACTUAL_EQ_RELATION_FLIPPED" else "ACTUAL_EQ_RELATION_DIRECT")
   end end) traces;
 RegionAudit.RegionAudit.require_closed dst;
 log_num "ACTUAL_EQ_SITE_COUNT " (List.length traces);
 log (if prop_only then "ACTUAL_EQ_RECEIPT_PASS" else "EQ_TYPED_CANDIDATE_ONLY_COMPUTATION_UNVERIFIED").
Ltac2 audit src dst limit := audit_candidate true src dst limit.
End EqualityTransport.
