(* B26 explicit Copy transport experiment. The source must already have
   a unique exact typed equality contract as a root binder. No set
   extensionality axiom is introduced; no arbitrary proof search. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact NativeParts RegionIndex.
From B24 Require Import RegionParts NativeRegions.
From B25 Require Import TypedContracts ImageRegions.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeBridge.NativeBridge ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions TypedContracts.TypedContracts ImageRegions.ImageRegions.
Module CopyTransport.
Ltac2 bridge_type u v f :=
  let y := image (lift 2 u) (lift 2 v) (rel 2) (lift 2 f) in
  prod (ens u) (prod (ens (lift 1 v))
    (prod (subseteq (lift 2 v) (rel 1) y)
      (app constr:(@eq) [|ens (lift 3 v);rel 2;lift 1 y|]))).
Ltac2 bridge_lookup ctx u v f limit :=
  let want := bridge_type u v f in
  let rec scan i xs :=
    match xs with []=>[] | _::tl=>
      let c := rel i in
      let found := scan (Int.add i 1) tl in
      if context_conv ctx (context_type ctx c limit) want limit then i::found else found
    end in
  match scan 1 ctx with
  | [i]=>log_num "COPY_BRIDGE_ROOT_REL " i; rel i
  | []=>reject "COPY_TRANSPORT_CONTRACT_MISSING"
  | _=>reject "COPY_TRANSPORT_CONTRACT_AMBIGUOUS"
  end.
Ltac2 restored bridge u v f td w :=
  match w with Witness _ _ _ _ b k cb sb=>
    need (Int.lt 0 b) "COPY_TRANSPORT_NOT_COPY";
    let vd := lift td v in let car := level td b in let idx := level td k in
    let im := image (lift td u) vd (level td 1) (lift td f) in
    let e := app (lift td bridge) [|level td 1;car;level td sb|] in
    app constr:(@eq_ind) [|ens vd;car;lam (ens vd) (card (lift 1 vd) (rel 1) (lift 1 idx));level td cb;im;e|]
  end.
Ltac2 plain bridge u v f fuel sd td ws t :=
  let used := Ref.ref [] in
  let rec scan d x :=
    tick fuel;
    match Constr.Unsafe.kind x with
    | Constr.Unsafe.Rel r=>
      if Bool.and (Int.lt d r) (Int.le r (Int.add d sd)) then
        let sp := Int.add (Int.sub sd (Int.sub r d)) 1 in
        if List.exist (Int.equal sp) (Ref.get used) then () else Ref.set used (sp::Ref.get used)
      else ()
    | Constr.Unsafe.Fix _ _ _ _=>reject "PLAIN_RECURSION_UNSUPPORTED"
    | Constr.Unsafe.CoFix _ _ _=>reject "PLAIN_RECURSION_UNSUPPORTED"
    | _=>Constr.Unsafe.iter_with_binders (fun d _=>Int.add d 1) scan d x
    end in
  scan 0 t;
  let sub sp :=
    match mapped_slot ws sp with
    | Preserve n=>level td n
    | Changed why=>
      if List.exist (Int.equal sp) (Ref.get used) then
        (need (String.equal why "COPY_LITERAL_EVIDENCE") "COPY_TRANSPORT_OTHER_CHANGED_BINDER";
         match List.filter (fun w=>match w with Witness _ _ _ cb b _ _ _=>Bool.and (Int.equal cb sp) (Int.lt 0 b) end) ws with
         | [w]=>log_num "COPY_TRANSPORT_OLD_LEVEL " sp; restored bridge u v f td w
         | _=>reject "COPY_TRANSPORT_WITNESS_ORIGIN"
         end)
      else constr:(I)
    end in
  let rec subs i :=
    if Int.lt sd i then [] else sub (Int.add (Int.sub sd i) 1)::subs (Int.add i 1) in
  Constr.Unsafe.substnl (subs 1) 0 (Constr.Unsafe.liftn td (Int.add 1 sd) t).
Ltac2 rec region bridge plans fuel u v f sd td ws p q expected st lt t :=
  tick fuel;
  let goal := goal_type sd td expected in
  let (h,a) := split_app t "REGION_TERM_UNSUPPORTED" in
  if Constr.equal h constr:(@ex_ind) then
    (need (Int.equal (Array.length a) 5) "REGION_EX_ARITY";
     same (get a 0) (ntype ()) "REGION_LITERAL_DOMAIN";
     same (get a 2) expected "REGION_EX_RESULT";
     let pred := get a 1 in
     (* Detect type-changed references even before the supported-predicate
        check, so a proof-dependent type cannot silently become literal. *)
     let tpred := plain bridge u v f fuel sd td ws pred in
     let sy := image (lift sd u) (lift sd v) (level sd 1) (lift sd f) in
     let ty := image (lift td u) (lift td v) (level td 1) (lift td f) in
     same pred (lam (ntype ()) (card (lift (Int.add sd 1) v) (lift 1 sy) (rel 1))) "REGION_LITERAL_PREDICATE_UNSUPPORTED";
     same tpred (lam (ntype ()) (card (lift (Int.add td 1) v) (lift 1 ty) (rel 1))) "REGION_LITERAL_PREDICATE_DRIFT";
     let (bs,body) := peel_lams 2 (get a 3) in
     same (List.nth bs 0) (ntype ()) "REGION_WITNESS_TYPE";
     same (List.nth bs 1) (card (lift (Int.add sd 1) v) (lift 1 sy) (rel 1)) "REGION_EVIDENCE_TYPE";
     let ev := get a 4 in
     let (_,pa) := head ev in
     let sk := Int.add sd 1 in let sc := Int.add sd 2 in
     let pbody := down 2 (4::p) in
     let y := lift td v in
     let route := plan_at p plans in
     if String.equal (route_name route) "COPY" then
       (same ev (app constr:(cardinal_Im_intro) [|lift sd u;lift sd v;level sd 1;lift sd f;level sd 2;level sd 3|]) "REGION_COPY_PRODUCER_ORIGIN";
        Ref.set st (SiteTrace p q Copy :: Ref.get st);
        let w := Witness p q sk sc (Int.add td 1) (Int.add td 2) (Int.add td 3) (Int.add td 4) in
        let branch := region bridge plans fuel u v f sc (Int.add td 4) (w::ws) pbody (down 4 (6::q)) (lift 2 expected) st lt body in
        let b := lams [ens y;ntype ();card (lift 2 y) (rel 2) (rel 1);
                       subseteq (lift 3 y) (rel 3) (lift 3 ty)] branch in
        let copy := app constr:(gen_copy) [|lift td u;y;lift td f;level td 1;level td 2;level td 3|] in
        app constr:(gen_open) [|y;ty;goal;structural_required goal;copy;b|])
     else
       (let rt := route in
        let tev := match rt with
          | Negative =>
            need (Int.equal (Array.length pa) 2) "REGION_NEGATIVE_ARITY";
            same (get pa 0) (app constr:(@ex) [|ntype ();pred|]) "REGION_NEGATIVE_PREDICATE";
            plain bridge u v f fuel sd td ws (get pa 1)
          | _ => plain bridge u v f fuel sd td ws ev end in
        Ref.set st (SiteTrace p q rt :: Ref.get st);
        let w := Witness p q sk sc 0 (Int.add td 1) (Int.add td 2) 0 in
        let ch := match rt with Negative => 6 | _ => 4 end in
        let branch := region bridge plans fuel u v f sc (Int.add td 2) (w::ws) pbody (down 2 (ch::q)) (lift 2 expected) st lt body in
        let b := lams [ntype ();card (lift 1 y) (lift 1 ty) (rel 1)] branch in
        match rt with
        | Negative => app constr:(@open_nn) [|ntype ();tpred;goal;structural_required goal;tev;b|]
        | _ => app h [|ntype ();tpred;goal;b;tev|]
        end))
  else if Constr.equal h constr:(@conj) then
    (need (Int.equal (Array.length a) 4) "REGION_CONJ_ARITY";
     same expected (app constr:(and) [|get a 0;get a 1|]) "REGION_CONJ_RESULT";
     app h [|goal_type sd td (get a 0);goal_type sd td (get a 1);
             region bridge plans fuel u v f sd td ws (3::p) (3::q) (get a 0) st lt (get a 2);
             region bridge plans fuel u v f sd td ws (4::p) (4::q) (get a 1) st lt (get a 3)|])
  else if Bool.or (Constr.equal h constr:(@proj1)) (Constr.equal h constr:(@proj2)) then
    (need (Int.equal (Array.length a) 3) "REGION_PROJECTION_ARITY";
     same expected (if Constr.equal h constr:(@proj1) then get a 0 else get a 1) "REGION_PROJECTION_RESULT";
     app h [|goal_type sd td (get a 0);goal_type sd td (get a 1);
       region bridge plans fuel u v f sd td ws (3::p) (3::q) (app constr:(and) [|get a 0;get a 1|]) st lt (get a 2)|])
  else
    (same expected (eqn (level sd 7) (succ (level sd 2))) "REGION_LEAF_RESULT";
     leaf u v f sd td ws p q lt t).
Ltac2 transform source limit :=
  let raw := checked_body source limit in
  let _ := rebuild_checked (decode (Ref.ref limit) raw) limit in
  let original_sites := sites raw limit in
  need (Bool.neg (Int.equal (List.length original_sites) 0)) "REGION_NO_SOURCE_SITE";
  (* Raw structural ledger independent of the rewrite recursion. *)
  let _ := RegionIndex.RegionIndex.all_regions raw limit in
  let gas := Ref.ref limit in
  let normalized := guarded_expose gas raw in
  let _ := rebuild_checked (decode (Ref.ref limit) normalized) limit in
  need (context_term_conv [] raw normalized limit) "EXPOSURE_NOT_CONVERTIBLE";
  let ns := sites normalized limit in
  need (Int.equal (List.length ns) (List.length original_sites)) "EXPOSURE_SITE_COUNT_DRIFT";
  List.iter (fun r => let (p,_,_,_) := r in
    let _ := at_site p ns in
    pairpath "RAW_EXPOSED " p p) original_sites;
  let plans := List.map (fun row =>
    let (p,ctx,_,_) := row in
    let (_,t) := app_at normalized p limit in
    let (_,a) := split_app t "REGISTERED_IMAGE_EX" in
    let ir := Array.map (NativeRewrite.NativeRewrite.native) a in
    let spec := producer ctx ImageRegion ir limit in
    let _ := match spec with
      | Producer rt _ _ _ _ _ tr yr =>
        log_path (String.concat "" ["REGISTRY_IMAGE_";route_name rt;" "]) p;
        log_num "REGISTRY_PRODUCER_TERM_ORIGINS " (List.length tr);
        log_num "REGISTRY_PRODUCER_TYPE_ORIGINS " (List.length yr)
      end in
    (p,spec)) ns in
  let (bs,body) := outer gas normalized in
  let (rh,_) := split_app body "RECURSOR_APPLICATION" in
  let r := args body constr:(cardinal_ind) 7 "RECURSOR_UNSUPPORTED" in
  let u := get r 0 in let mot := get r 1 in
  let (v,f) := image_motive u mot in
  let ctx := root_context bs in
  let bridge := bridge_lookup ctx u v f limit in
  base_contract u v f (get r 2);
  let payload := step_prefix u v f mot (get r 3) gas in
  let source_step := 4::down (List.length bs) [] in
  let target_step := 4::down (Int.add (List.length bs) 2) [] in
  let sp := 1::4::down 7 source_step in
  let tp := down 10 target_step in
  let st := Ref.ref [] in let lt := Ref.ref [] in
  let gmot := generalized_motive u v f in
  let gb := build_base u v f in
  let packed := region bridge plans gas u v f 8 10 [] sp tp (eqn (level 8 7) (succ (level 8 2))) st lt payload in
  let traces := List.rev (Ref.get st) in let leaves := List.rev (Ref.get lt) in
  need (Int.equal (List.length traces) (List.length ns)) "UNCONSUMED_SOURCE_REGION";
  List.iter (fun s => let (p,_,_,_) := s in
    match List.filter (fun t => match t with SiteTrace p' _ _ => same_path p p' end) traces with
    | [_] => () | _ => reject "UNCONSUMED_SOURCE_REGION" end) ns;
  need (Bool.neg (Int.equal (List.length leaves) 0)) "REGION_NO_EXACT_CONSUMER";
  let gs := step_wrap u v f gmot packed in
  let _ := context_type ctx gmot limit in let _ := context_type ctx gb limit in
  let _ := context_type ctx gs limit in
  let induction := app rh [|u;gmot;gb;gs;get r 4;get r 5;get r 6|] in
  let _ := context_type ctx induction limit in
  let y := image u v (get r 4) f in
  let out := lams [ntype ();card (lift 1 v) (lift 1 y) (rel 1)]
    (app (lift 2 induction) [|lift 2 y;rel 2;rel 1;app constr:(gen_refl) [|lift 2 v;lift 2 y|]|]) in
  let oty := context_type ctx out limit in
  need (context_conv ctx oty (context_type ctx body limit) limit) "RECURSOR_RESULT_TYPE_DRIFT";
  let out := rebuild_checked (decode (Ref.ref limit) (rewrap bs out)) limit in
  need (context_conv [] (Constr.type out) (Constr.type source) limit) "PUBLIC_TYPE_DRIFT";
  let out_ir := decode (Ref.ref limit) out in
  List.iter (fun c => let kc := NativeRewrite.constant_of (NativeRewrite.native c) in
    need (Bool.neg (NativeRewrite.contains_constant kc out_ir limit)) "REPLACED_CONSTANT_REMAINS")
    [source;constr:(cardinal_Im_intro);constr:(image_empty);constr:(Im_add);constr:(cardinal_unicity);constr:(classic);constr:(NNPP)];
  validate_target_sites out traces limit;
  List.iter (fun t => match t with SiteTrace p q r =>
    pairpath (String.concat "" ["SITE_";route_name r;" "]) p q end) traces;
  List.iter (fun t => match t with LeafTrace p q wp wq d =>
    pairpath (match d with Forward => "LEAF_FORWARD " | Reverse => "LEAF_REVERSE " end) p q;
    pairpath "LEAF_WITNESS_SITE " wp wq end) leaves;
  log_num "REGION_COUNT " (List.length traces);
  log_num "LEAF_COUNT " (List.length leaves);
  log_num "REGION_FUEL_USED " (Int.sub limit (Ref.get gas));
  log "REGION_CANDIDATE_CHECKED";
  (out,traces,leaves,normalized,bridge).
End CopyTransport.
