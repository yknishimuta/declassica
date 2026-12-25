(* B23 experimental native single-site cardinal_ind region rule.
   Role checks use actual kernel terms (including provenance, not proof
   convertibility). No dispatch on the source declaration name. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeParts.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeBridge.NativeBridge ContextIndex.ContextIndex.
Module NativeExact.
Ltac2 need b s := if b then () else reject s.
Ltac2 same a b s := need (Constr.equal a b) s.
Ltac2 rel n := Constr.Unsafe.make (Constr.Unsafe.Rel n).
Ltac2 lift n t := Constr.Unsafe.liftn n 1 t.
Ltac2 app h a :=
  if Int.equal (Array.length a) 0 then h else
    match Constr.Unsafe.kind h with
    | Constr.Unsafe.App g b => Constr.Unsafe.make (Constr.Unsafe.App g (Array.append b a))
    | _ => Constr.Unsafe.make (Constr.Unsafe.App h a)
    end.
Ltac2 binder ty := Constr.Binder.unsafe_make None Constr.Binder.Relevant ty.
Ltac2 lam ty b := Constr.Unsafe.make (Constr.Unsafe.Lambda (binder ty) b).
Ltac2 prod ty b := Constr.Unsafe.make (Constr.Unsafe.Prod (binder ty) b).
Ltac2 lams tys b := List.fold_right lam tys b.
Ltac2 prods tys b := List.fold_right prod tys b.
Ltac2 get a i := Array.get a i.
Ltac2 split_app t why :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a => (h,a)
  | _ => reject why end.
Ltac2 args t ref0 arity why :=
  let (h,a) := split_app t why in same h ref0 why;
  need (Int.equal (Array.length a) arity) why; a.
Ltac2 as_lam t why :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Lambda b t => (Constr.Binder.type b,t)
  | _ => reject why end.
Ltac2 as_prod t why :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod b t => (Constr.Binder.type b,t)
  | _ => reject why end.
Ltac2 rec peel_lams n t :=
  if Int.equal n 0 then ([],t) else
    let (b,c) := as_lam t "SUCCESSOR_TELESCOPE" in
    let (bs,body) := peel_lams (Int.sub n 1) c in (b::bs,body).
Ltac2 rec outer fuel t :=
  tick fuel;
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Lambda b c =>
    let (bs,body) := outer fuel c in (b::bs,body)
  | _ => ([],t)
  end.
Ltac2 rewrap bs body :=
  List.fold_right (fun b t => Constr.Unsafe.make (Constr.Unsafe.Lambda b t)) bs body.
Ltac2 lower n t :=
  let fuel := Ref.ref 12000 in
  let rec check d t :=
    tick fuel;
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Rel r =>
        need (Bool.neg (Bool.and (Int.lt d r) (Int.le r (Int.add d n)))) "OUTER_CAPTURE_DRIFT"
    | _ => Constr.Unsafe.iter_with_binders (fun d _ => Int.add d 1) check d t
    end in
  check 0 t;
  Constr.Unsafe.liftn (Int.sub 0 n) (Int.add 1 n) t.
(* Syntax-directed exposure, no delta/iota or proof search. Each recursive
   visit/reduction consumes fuel. Root conversion is separately checked.
   Node budget is not a formal time/space bound for kernel/substitution. *)
Ltac2 rec expose fuel t :=
  tick fuel;
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Cast v _ _ => expose fuel v
  | Constr.Unsafe.LetIn _ v b =>
    expose fuel (Constr.Unsafe.substnl [v] 0 b)
  | Constr.Unsafe.App h a =>
    let h := expose fuel h in
    (match Constr.Unsafe.kind h with
     | Constr.Unsafe.Lambda _ b =>
        let v := get a 0 in
        let rest := Array.sub a 1 (Int.sub (Array.length a) 1) in
        expose fuel (app (Constr.Unsafe.substnl [v] 0 b) rest)
     | _ => app h (Array.map (expose fuel) a)
     end)
  | Constr.Unsafe.Fix _ _ _ _ => reject "EXPOSURE_RECURSIVE_UNSUPPORTED"
  | Constr.Unsafe.CoFix _ _ _ => reject "EXPOSURE_RECURSIVE_UNSUPPORTED"
  | _ => Constr.Unsafe.map (expose fuel) t
  end.
Ltac2 ens u := app constr:(Ensemble) [|u|].
Ltac2 card u a n := app constr:(cardinal) [|u;a;n|].
Ltac2 image u v a f := app constr:(Im) [|u;v;a;f|].
Ltac2 add u a x := app constr:(Add) [|u;a;x|].
Ltac2 empty u := app constr:(Empty_set) [|u|].
Ltac2 subseteq v a y := app constr:(Same_set) [|v;a;y|].
Ltac2 member u a x := app constr:(In) [|u;a;x|].
Ltac2 neg p := app constr:(not) [|p|].
Ltac2 eqn x y := app constr:(@eq) [|constr:(nat);x;y|].
Ltac2 succ x := app constr:(S) [|x|].
Ltac2 ntype () := constr:(nat).
Ltac2 eqmot v y := lam (ntype ()) (card (lift 1 v) (lift 1 y) (rel 1)).
Ltac2 log s := Message.print (Message.of_string s).
Ltac2 log_path tag p := Message.print (Message.concat (Message.of_string tag) (path_message p)).
Ltac2 log_num tag n := Message.print (Message.concat (Message.of_string tag) (Message.of_int n)).
Ltac2 sites root limit :=
  let acc := Ref.ref [] in
  walk (Ref.ref limit) (fun p ctx t =>
    match t with
    | IRApp h a =>
      if NativeRewrite.is_const (ex_ind_const ()) h then
        (need (Int.equal (Array.length a) 5) "EX_ARITY";
         let ty := checked_type ctx t limit in
         let pt := checked_type ctx (get a 4) limit in
         Ref.set acc ((p,ctx,ty,pt)::Ref.get acc))
      else ()
    | _ => () end) [] [] (decode (Ref.ref limit) root);
  Ref.get acc.
(* Infer only the supported old motive, checking proof/carrier independence.
   f and V are captured from the actual image type, never looked up by name. *)
Ltac2 image_motive u mot :=
  let (ta,t) := as_lam mot "MOTIVE_SET" in
  same ta (ens u) "MOTIVE_SET";
  let (tn,t) := as_lam t "MOTIVE_INDEX" in same tn (ntype ()) "MOTIVE_INDEX";
  let (tm,t) := as_prod t "MOTIVE_COUNT" in same tm (ntype ()) "MOTIVE_COUNT";
  let (td,res) := as_prod t "MOTIVE_PROOF" in
  let c := args td constr:(cardinal) 3 "MOTIVE_CARDINAL" in
  let im := args (get c 1) constr:(Im) 4 "MOTIVE_IMAGE" in
  same (get c 2) (rel 1) "MOTIVE_COUNT_ORIGIN";
  same (get im 0) (lift 3 u) "MOTIVE_DOMAIN";
  same (get im 2) (rel 3) "MOTIVE_CARRIER_ORIGIN";
  same (get im 1) (get c 0) "MOTIVE_CODOMAIN";
  same res (eqn (rel 2) (rel 3)) "MOTIVE_RESULT_UNSUPPORTED";
  (lower 3 (get im 1),lower 3 (get im 3)).
Ltac2 Type orientation := [ Forward | Reverse ].
(* The exact base contract corresponds to the actual empty-image transport
   and source cardinal_unicity; not merely to the type of the base. *)
Ltac2 base_contract u v f base :=
  let b := args base constr:(@eq_ind_r) 6 "BASE_TRANSPORT" in
  same (get b 0) (ens v) "BASE_TRANSPORT_TYPE";
  same (get b 1) (empty v) "BASE_EMPTY_ORIGIN";
  same (get b 4) (image u v (empty u) f) "BASE_IMAGE_ORIGIN";
  same (get b 5) (app constr:(image_empty) [|u;v;f|]) "BASE_IMAGE_PROOF";
  same (get b 2) (lam (ens v) (prods [ntype ();card (lift 2 v) (rel 2) (rel 1)] (eqn (rel 2) constr:(O)))) "BASE_MOTIVE";
  let (ts,bp) := peel_lams 2 (get b 3) in
  same (List.nth ts 0) (ntype ()) "BASE_COUNT";
  same (List.nth ts 1) (card (lift 1 v) (empty (lift 1 v)) (rel 1)) "BASE_EVIDENCE_TYPE";
  let _ := args bp constr:(cardinal_unicity) 6 "BASE_CONSUMER" in
  same bp (app constr:(cardinal_unicity) [|lift 2 v;empty (lift 2 v);rel 2;rel 1;constr:(O);app constr:(card_empty) [|lift 2 v|]|]) "BASE_EVIDENCE_ORIGIN".
(* Source successor exact contract. Each rel index below is relative to the
   explicit cardinal_ind constructor/handler telescope checked here.
   Equality is syntactic up to alpha, not proof irrelevance. *)
Ltac2 step_contract u v f mot step fuel :=
  let ud := fun d => lift d u in let vd := fun d => lift d v in let fd := fun d => lift d f in
  let im := fun d a => image (ud d) (vd d) a (fd d) in
  let fx := fun d x => app (fd d) [|x|] in
  let (ts,tail) := peel_lams 7 step in
  let a := fun i => List.nth ts i in
  same (a 0) (ens u) "STEP_SET";
  same (a 1) (ntype ()) "STEP_INDEX";
  same (a 2) (card (ud 2) (rel 2) (rel 1)) "STEP_CARDINAL";
  same (a 3) (expose fuel (app (lift 3 mot) [|rel 3;rel 2|])) "STEP_IH_TYPE";
  same (a 4) (ud 4) "STEP_ELEMENT";
  same (a 5) (neg (member (ud 5) (rel 5) (rel 1))) "STEP_FRESHNESS_TYPE";
  same (a 6) (ntype ()) "STEP_COUNT";
  let oldadd := fun d a x => add (vd d) (im d a) (fx d x) in
  let tr := args tail constr:(@eq_ind_r) 6 "STEP_TRANSPORT" in
  same (get tr 0) (ens (vd 7)) "STEP_TRANSPORT_TYPE";
  same (get tr 1) (oldadd 7 (rel 7) (rel 3)) "STEP_TRANSPORT_ADD";
  same (get tr 4) (im 7 (add (ud 7) (rel 7) (rel 3))) "STEP_TRANSPORT_IMAGE";
  same (get tr 5) (app constr:(Im_add) [|ud 7;vd 7;rel 7;rel 3;fd 7|]) "STEP_TRANSPORT_PROOF";
  same (get tr 2) (lam (ens (vd 7)) (prod (card (vd 8) (rel 1) (rel 2)) (eqn (rel 3) (succ (rel 8))))) "STEP_TRANSPORT_MOTIVE";
  let (td,payload) := as_lam (get tr 3) "STEP_SUCCESSOR_PROOF" in
  same td (card (vd 7) (oldadd 7 (rel 7) (rel 3)) (rel 1)) "STEP_SUCCESSOR_PROOF_TYPE";
  let ex := args payload constr:(@ex_ind) 5 "STEP_SINGLE_EX_REGION_UNSUPPORTED" in
  same (get ex 0) (ntype ()) "PRODUCER_CARRIER";
  same (get ex 1) (lam (ntype ()) (card (vd 9) (im 9 (rel 9)) (rel 1))) "PRODUCER_PREDICATE";
  same (get ex 2) (eqn (rel 2) (succ (rel 7))) "EX_RESULT";
  let _ := args (get ex 4) constr:(cardinal_Im_intro) 6 "PRODUCER_HEAD" in
  same (get ex 4) (app constr:(cardinal_Im_intro) [|ud 8;vd 8;rel 8;fd 8;rel 7;rel 6|]) "PRODUCER_ORIGIN";
  let (ws,consumer) := peel_lams 2 (get ex 3) in
  same (List.nth ws 0) (ntype ()) "WITNESS_COUNT";
  same (List.nth ws 1) (card (vd 9) (im 9 (rel 9)) (rel 1)) "WITNESS_CARDINAL";
  (* d=10: A10 n9 ca8 IH7 x6 fresh5 m4 d3 k2 cb1. *)
  let d := args consumer constr:(cardinal_unicity) 6 "EXACT_CONSUMER" in
  same (get d 0) (vd 10) "CONSUMER_DOMAIN";
  same (get d 1) (oldadd 10 (rel 10) (rel 6)) "CONSUMER_CARRIER";
  same (get d 2) (rel 4) "CONSUMER_COUNT";
  same (get d 3) (rel 3) "CONSUMER_SUCCESSOR_EVIDENCE";
  same (get d 4) (succ (rel 9)) "CONSUMER_RESULT";
  let ad := args (get d 5) constr:(card_add) 6 "CONSUMER_CARD_ADD" in
  same (get ad 0) (vd 10) "ADD_DOMAIN";
  same (get ad 1) (im 10 (rel 10)) "ADD_CARRIER";
  same (get ad 2) (rel 9) "ADD_COUNT";
  same (get ad 4) (fx 10 (rel 6)) "ADD_ELEMENT";
  let (head,eq) := split_app (get ad 3) "EXACT_TRANSPORT" in
  need (Int.equal (Array.length eq) 6) "EXACT_TRANSPORT_ARITY";
  same (get eq 0) (ntype ()) "EXACT_TRANSPORT_DOMAIN";
  same (get eq 1) (rel 2) "EXACT_TRANSPORT_SOURCE";
  same (get eq 2) (eqmot (vd 10) (im 10 (rel 10))) "EXACT_TRANSPORT_MOTIVE";
  same (get eq 3) (rel 1) "EXACT_TRANSPORT_EVIDENCE";
  same (get eq 4) (rel 9) "EXACT_TRANSPORT_DESTINATION";
  let ih := app (rel 7) [|rel 2;rel 1|] in
  let direction :=
    if Constr.equal head constr:(@eq_ind) then
      (same (get eq 5) ih "EXACT_IH_ORIGIN"; Forward)
    else if Constr.equal head constr:(@eq_ind_r) then
      (same (get eq 5) (app constr:(@eq_sym) [|ntype ();rel 2;rel 9;ih|]) "EXACT_REVERSE_IH_ORIGIN"; Reverse)
    else reject "EXACT_TRANSPORT_HEAD" in
  let (ft,fb) := as_lam (get ad 5) "FRESHNESS_PROOF_SHAPE" in
  same ft (member (vd 10) (im 10 (rel 10)) (fx 10 (rel 6))) "FRESHNESS_PROOF_DOMAIN";
  let a := args fb (rel 6) 1 "FRESHNESS_BINDER_ORIGIN" in
  let e := args (get a 0) constr:(In_Image_elim) 7 "FRESHNESS_ELIMINATOR" in
  same (get e 0) (ud 11) "FRESHNESS_DOMAIN";
  same (get e 1) (vd 11) "FRESHNESS_CODOMAIN";
  same (get e 2) (rel 11) "FRESHNESS_SET";
  same (get e 3) (fd 11) "FRESHNESS_MAP";
  same (get e 5) (rel 7) "FRESHNESS_ELEMENT";
  same (get e 6) (rel 1) "FRESHNESS_LOCAL_EVIDENCE";
  let inj := lower 11 (get e 4) in
  let inj_idx := match Constr.Unsafe.kind inj with
  | Constr.Unsafe.Rel i => i | _ => reject "INJECTIVITY_NOT_OUTER_BINDER" end in
  (direction,inj,inj_idx).

(* Generalized motive, derived from the captured native image parameters.
   The new hypothesis is internal to the induction, not a new public premise. *)
Ltac2 generalized_motive u v f :=
  let vd := fun d => lift d v in
  lams [ens u;ntype ()]
    (prods [ens (vd 2);ntype ();card (vd 4) (rel 2) (rel 1);
             subseteq (vd 5) (rel 3) (image (lift 5 u) (vd 5) (rel 5) (lift 5 f))]
            (eqn (rel 3) (rel 5))).
Ltac2 build_base u v f :=
  lams [ens v;ntype ();card (lift 2 v) (rel 2) (rel 1);
        subseteq (lift 3 v) (rel 3) (image (lift 3 u) (lift 3 v) (empty (lift 3 u)) (lift 3 f))]
    (app constr:(gen_zero) [|lift 4 u;lift 4 v;lift 4 f;rel 4;rel 3;rel 2;rel 1|]).
Ltac2 build_step u v f inj mot direction :=
  let ud := fun d => lift d u in let vd := fun d => lift d v in let fd := fun d => lift d f in
  let im := fun d a => image (ud d) (vd d) a (fd d) in
  let fx := fun d x => app (fd d) [|x|] in
  (* d=14: A14 n13 ca12 IH11 x10 fresh9 C8 m7 cc6 sC5 B4 k3 cb2 sB1. *)
  let b := rel 4 in let k := rel 3 in let cb := rel 2 in let sb := rel 1 in
  let ih := app (rel 11) [|b;k;cb;sb|] in
  let (transport,ev) := match direction with
  | Forward => (constr:(@eq_ind),ih)
  | Reverse => (constr:(@eq_ind_r),app constr:(@eq_sym) [|ntype ();k;rel 13;ih|])
  end in
  let moved := app transport [|ntype ();k;eqmot (vd 14) b;cb;rel 13;ev|] in
  let miss := app constr:(gen_miss) [|ud 14;vd 14;fd 14;rel 14;rel 10;b;lift 14 inj;rel 9;sb|] in
  let ad := app constr:(card_add) [|vd 14;b;rel 13;moved;fx 14 (rel 10);miss|] in
  let iso := app constr:(gen_iso) [|ud 14;vd 14;fd 14;rel 14;rel 10;rel 8;b;rel 5;sb|] in
  let leaf := app constr:(Local.equal_counts)
    [|vd 14;rel 8;add (vd 14) b (fx 14 (rel 10));rel 7;succ (rel 13);iso;rel 6;ad|] in
  let branch := lams [ens (vd 10);ntype ();card (vd 12) (rel 2) (rel 1);
                 subseteq (vd 13) (rel 3) (im 13 (rel 13))] leaf in
  let copy := app constr:(gen_copy) [|ud 10;vd 10;fd 10;rel 10;rel 9;rel 8|] in
  let goal := eqn (rel 3) (succ (rel 9)) in
  let stable := app constr:(stable_nat_eq) [|rel 3;succ (rel 9)|] in
  let opener := app constr:(gen_open) [|vd 10;im 10 (rel 10);goal;stable;copy;branch|] in
  lams [ens u;ntype ();card (ud 2) (rel 2) (rel 1);
        app (lift 3 mot) [|rel 3;rel 2|];ud 4;neg (member (ud 5) (rel 5) (rel 1));
        ens (vd 6);ntype ();card (vd 8) (rel 2) (rel 1);
        subseteq (vd 9) (rel 3) (im 9 (add (ud 9) (rel 9) (rel 5)))] opener.

Ltac2 root_context bs := List.rev (List.map (fun b => (b,None)) bs).
Ltac2 checked_body source limit :=
  let (s,_,(ty,b)) := inspect source limit in
  need (String.equal s "BODY_OPAQUE") "EXACT_EXPECTED_OPAQUE_SOURCE";
  match b with
  | Some t => same ty (Constr.type source) "SOURCE_DECLARED_TYPE"; t
  | None => reject "EXACT_BODY_MISSING"
  end.
(* A single outer cardinal_ind after an arbitrary closed lambda prefix.
   Source arguments, recursor, captured map, injectivity and orientation
   are dynamic native values. Non-matching consumers are never discarded. *)
Ltac2 transform source limit :=
  let raw := checked_body source limit in
  let raw_ir := decode (Ref.ref limit) raw in
  let _ := rebuild_checked raw_ir limit in
  let original_sites := sites raw limit in
  match original_sites with
  | [(p,_,_,_)] => log_path "SOURCE_RAW_EX " p
  | _ => reject "EXACT_SINGLE_SITE_REQUIRED" end;
  let fuel := Ref.ref limit in
  let normalized := expose fuel raw in
  let _ := rebuild_checked (decode (Ref.ref limit) normalized) limit in
  need (context_term_conv [] raw normalized limit) "EXPOSURE_NOT_CONVERTIBLE";
  (match sites normalized limit with
   | [(p,_,ty,pt)] =>
      log_path "SOURCE_EXPOSED_EX " p;
      Message.print (Message.concat (Message.of_string "SOURCE_SITE_RESULT ") (Message.of_constr ty));
      Message.print (Message.concat (Message.of_string "SOURCE_PRODUCER_TYPE ") (Message.of_constr pt))
   | _ => reject "EXPOSURE_SITE_COUNT_DRIFT" end);
  let (bs,body) := outer fuel normalized in
  let (rh,_) := split_app body "RECURSOR_APPLICATION" in
  let r := args body constr:(cardinal_ind) 7 "RECURSOR_UNSUPPORTED" in
  let u := get r 0 in let mot := get r 1 in
  let (v,f) := image_motive u mot in
  let ctx := root_context bs in
  base_contract u v f (get r 2);
  let (direction,inj,idx) := step_contract u v f mot (get r 3) fuel in
  let inj_ty := context_type ctx inj limit in
  need (context_conv ctx inj_ty (app constr:(injective) [|u;v;f|]) limit) "INJECTIVITY_TYPE_DRIFT";
  log_num "SOURCE_OUTER_DEPTH " (List.length bs);
  log_num "SOURCE_INJECTIVITY_REL " idx;
  (match direction with Forward => log "SOURCE_EQ_FORWARD" | Reverse => log "SOURCE_EQ_REVERSE" end);
  (* Region typing: source recursor base/step and generated pieces are checked
     inside the actual outer context. The original motive differs by design. *)
  let _ := context_type ctx body limit in
  let gmot := generalized_motive u v f in
  let gb := build_base u v f in
  let gs := build_step u v f inj gmot direction in
  let _ := context_type ctx gmot limit in
  let _ := context_type ctx gb limit in
  let _ := context_type ctx gs limit in
  let induction := app rh [|u;gmot;gb;gs;get r 4;get r 5;get r 6|] in
  let _ := context_type ctx induction limit in
  let y := image u v (get r 4) f in
  let out := lams [ntype ();card (lift 1 v) (lift 1 y) (rel 1)]
    (app (lift 2 induction) [|lift 2 y;rel 2;rel 1;app constr:(gen_refl) [|lift 2 v;lift 2 y|]|]) in
  let oty := context_type ctx out limit in
  let sty := context_type ctx body limit in
  need (context_conv ctx oty sty limit) "RECURSOR_RESULT_TYPE_DRIFT";
  let out := rewrap bs out in
  let out := rebuild_checked (decode (Ref.ref limit) out) limit in
  need (context_conv [] (Constr.type out) (Constr.type source) limit) "PUBLIC_TYPE_DRIFT";
  let out_ir := decode (Ref.ref limit) out in
  (* No completed source theorem (or the replaced source consumers) may
     reappear inside the new term. Dependencies are checked separately. *)
  List.iter (fun c =>
    let kc := NativeRewrite.constant_of (NativeRewrite.native c) in
    need (Bool.neg (NativeRewrite.contains_constant kc out_ir limit)) "REPLACED_CONSTANT_REMAINS")
    [source;constr:(cardinal_Im_intro);constr:(image_empty);constr:(Im_add);constr:(cardinal_unicity);constr:(classic);constr:(NNPP)];
  log_num "EXPOSURE_STEPS " (Int.sub limit (Ref.get fuel));
  log "EXACT_NATIVE_CANDIDATE_CHECKED";
  out.
End NativeExact.
