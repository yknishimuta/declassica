(* B24: lexical region transformer. Source and target levels are absolute
   within the successor telescope, not names. Exact old/new proof transport
   is allowed only at a checked consumer; plain terms cannot use changed
   literal cardinal evidence, old IH, or old successor cardinal proof. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact NativeParts RegionIndex.
From B24 Require Import RegionParts.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeBridge.NativeBridge ContextIndex.ContextIndex NativeExact.NativeExact.
Module NativeRegions.
Ltac2 Type route := [ Copy | Direct | Negative ].
Ltac2 route_name r := match r with Copy => "COPY" | Direct => "DIRECT" | Negative => "NEGATIVE" end.
(* old k, old evidence; new carrier, k, evidence, Same_set. Carrier and
   Same_set are 0 for the literal routes, which construct reflexivity. *)
Ltac2 Type witness := [ Witness (path,path,int,int,int,int,int,int) ].
Ltac2 Type site_trace := [ SiteTrace (path,path,route) ].
Ltac2 Type leaf_trace := [ LeafTrace (path,path,path,path,orientation) ].
Ltac2 level d p := rel (Int.add (Int.sub d p) 1).
Ltac2 pos d t why :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Rel r =>
    need (Bool.and (Int.le 1 r) (Int.le r d)) why; Int.add (Int.sub d r) 1
  | _ => reject why end.
Ltac2 down n p := List.fold_left (fun p _ => 1::p) p
  (let rec repeat n := if Int.equal n 0 then [] else ()::repeat (Int.sub n 1) in repeat n).
Ltac2 pairpath tag p q :=
  Message.print (Message.concat (Message.of_string tag) (Message.concat (path_message p)
    (Message.concat (Message.of_string " -> ") (path_message q)))).
Ltac2 at_site p xs :=
  match List.filter (fun r => let (q,_,_,_) := r in same_path p q) xs with
  | [x] => x | _ => reject "REGION_SOURCE_SITE_ID" end.
(* Expose beta/zeta/casts ONLY in subtrees with no ex_ind reference.
   No reduction may duplicate, delete or move a site across an ancestor.
   The actual native paths must also agree after the exposure. *)
Ltac2 rec has_ex gas t :=
  tick gas;
  if Constr.equal t constr:(@ex_ind) then true else
    let yes := Ref.ref false in
    Constr.Unsafe.iter (fun c => if Ref.get yes then () else Ref.set yes (has_ex gas c)) t;
    Ref.get yes.
Ltac2 rec guarded_expose gas t :=
  tick gas;
  if has_ex gas t then
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Cast _ _ _ => reject "EXPOSURE_SITE_ANCESTOR_REDEX"
    | Constr.Unsafe.LetIn _ _ _ => reject "EXPOSURE_SITE_ANCESTOR_REDEX"
    | Constr.Unsafe.Fix _ _ _ _ => reject "EXPOSURE_RECURSIVE_UNSUPPORTED"
    | Constr.Unsafe.CoFix _ _ _ => reject "EXPOSURE_RECURSIVE_UNSUPPORTED"
    | Constr.Unsafe.App h a =>
      let h := guarded_expose gas h in
      (match Constr.Unsafe.kind h with
       | Constr.Unsafe.Lambda _ _ => reject "EXPOSURE_SITE_ANCESTOR_REDEX"
       | _ => app h (Array.map (guarded_expose gas) a)
       end)
    | _ => Constr.Unsafe.map (guarded_expose gas) t
    end
  else expose gas t.
Ltac2 mapped_pos ws sp :=
  if Int.le sp 6 then
    (if Int.equal sp 4 then None else Some sp)
  else if Int.equal sp 7 then Some 8
  else if Int.equal sp 8 then None
  else
    let found := List.filter (fun w => match w with Witness _ _ k cb _ _ _ _ =>
      Bool.or (Int.equal k sp) (Int.equal cb sp) end) ws in
    match found with
    | [Witness _ _ sk _ b tk tc _] =>
      if Int.equal sp sk then Some tk else if Int.equal b 0 then Some tc else None
    | _ => reject "UNKNOWN_WITNESS_ORIGIN"
    end.
(* Lift root variables then simultaneously substitute the old step telescope.
   A pre-visit rejects every occurrence of a type-changed binder (including
   occurrences inside annotations). A dummy is never used on a legal term. *)
Ltac2 plain fuel sd td ws t :=
  let rec walk_plain d t :=
    tick fuel;
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Rel r =>
      if Bool.and (Int.lt d r) (Int.le r (Int.add d sd)) then
        (match mapped_pos ws (Int.add (Int.sub sd (Int.sub r d)) 1) with
         | Some _ => () | None => reject "LITERAL_EVIDENCE_TRANSPORT_UNSUPPORTED" end)
      else ()
    | Constr.Unsafe.Fix _ _ _ _ => reject "PLAIN_RECURSION_UNSUPPORTED"
    | Constr.Unsafe.CoFix _ _ _ => reject "PLAIN_RECURSION_UNSUPPORTED"
    | _ => Constr.Unsafe.iter_with_binders (fun d _ => Int.add d 1) walk_plain d t
    end in
  walk_plain 0 t;
  let rec subs i :=
    if Int.lt sd i then [] else
    let x := match mapped_pos ws (Int.add (Int.sub sd i) 1) with
      | Some p => level td p | None => constr:(I) end in
    x::subs (Int.add i 1) in
  Constr.Unsafe.substnl (subs 1) 0 (Constr.Unsafe.liftn td (Int.add 1 sd) t).
Ltac2 rec goal_type sd td goal :=
  if Constr.equal goal (eqn (level sd 7) (succ (level sd 2))) then
    eqn (level td 8) (succ (level td 2))
  else
    let a := args goal constr:(and) 2 "REGION_GOAL_UNSUPPORTED" in
    app constr:(and) [|goal_type sd td (get a 0);goal_type sd td (get a 1)|].
Ltac2 rec stable_goal g :=
  let (h,a) := split_app g "STABLE_GOAL_UNSUPPORTED" in
  if Constr.equal h constr:(@eq) then
    (need (Int.equal (Array.length a) 3) "STABLE_EQ_ARITY";
     same (get a 0) (ntype ()) "STABLE_EQ_DOMAIN";
     app constr:(stable_nat_eq) [|get a 1;get a 2|])
  else
    (same h constr:(and) "STABLE_GOAL_UNSUPPORTED";
     need (Int.equal (Array.length a) 2) "STABLE_AND_ARITY";
     app constr:(stable_and) [|get a 0;get a 1;stable_goal (get a 0);stable_goal (get a 1)|]).
Ltac2 witness_for ws sd k cb :=
  let sk := pos sd k "EXACT_WITNESS_INDEX_ORIGIN" in
  let sc := pos sd cb "EXACT_WITNESS_EVIDENCE_ORIGIN" in
  match List.filter (fun w => match w with Witness _ _ k cb _ _ _ _ =>
    Bool.and (Int.equal k sk) (Int.equal cb sc) end) ws with
  | [w] => w | _ => reject "EXACT_WITNESS_PAIR_ORIGIN" end.
Ltac2 quartet w td u v f :=
  match w with Witness _ _ _ _ b k cb sb =>
    let v := lift td v in
    if Int.equal b 0 then
      let y := image (lift td u) v (level td 1) (lift td f) in
      (y,level td k,level td cb,app constr:(gen_refl) [|v;y|])
    else (level td b,level td k,level td cb,level td sb)
  end.
Ltac2 step_prefix u v f mot step fuel :=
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
  payload.
(* Leaf: recover the selected source witness from actual eq_ind operands.
   It may be an outer witness, not the innermost one. *)
Ltac2 leaf u v f sd td ws p q traces t :=
  let ud := fun d => lift d u in let vd := fun d => lift d v in let fd := fun d => lift d f in
  let src := level sd in let dst := level td in
  let im := fun d a => image (ud d) (vd d) a (fd d) in
  let fx := fun d x => app (fd d) [|x|] in
  let d := args t constr:(cardinal_unicity) 6 "REGION_CONSUMER_UNSUPPORTED" in
  same (get d 0) (vd sd) "CONSUMER_DOMAIN";
  same (get d 1) (add (vd sd) (im sd (src 1)) (fx sd (src 5))) "CONSUMER_CARRIER";
  same (get d 2) (src 7) "CONSUMER_COUNT";
  same (get d 3) (src 8) "CONSUMER_SUCCESSOR_EVIDENCE";
  same (get d 4) (succ (src 2)) "CONSUMER_RESULT";
  let ad := args (get d 5) constr:(card_add) 6 "CONSUMER_CARD_ADD" in
  same (get ad 0) (vd sd) "ADD_DOMAIN";
  same (get ad 1) (im sd (src 1)) "ADD_CARRIER";
  same (get ad 2) (src 2) "ADD_COUNT";
  same (get ad 4) (fx sd (src 5)) "ADD_ELEMENT";
  let (head,e) := split_app (get ad 3) "EXACT_TRANSPORT" in
  need (Int.equal (Array.length e) 6) "EXACT_TRANSPORT_ARITY";
  same (get e 0) (ntype ()) "EXACT_TRANSPORT_DOMAIN";
  same (get e 2) (eqmot (vd sd) (im sd (src 1))) "EXACT_TRANSPORT_MOTIVE";
  same (get e 4) (src 2) "EXACT_TRANSPORT_DESTINATION";
  let w := witness_for ws sd (get e 1) (get e 3) in
  let ih := app (src 4) [|get e 1;get e 3|] in
  let dir :=
    if Constr.equal head constr:(@eq_ind) then
      (same (get e 5) ih "EXACT_IH_ORIGIN"; Forward)
    else if Constr.equal head constr:(@eq_ind_r) then
      (same (get e 5) (app constr:(@eq_sym) [|ntype ();get e 1;src 2;ih|]) "EXACT_REVERSE_IH_ORIGIN"; Reverse)
    else reject "EXACT_TRANSPORT_HEAD" in
  let (ft,fb) := as_lam (get ad 5) "FRESHNESS_PROOF_SHAPE" in
  same ft (member (vd sd) (im sd (src 1)) (fx sd (src 5))) "FRESHNESS_PROOF_DOMAIN";
  let a := args fb (level (Int.add sd 1) 6) 1 "FRESHNESS_BINDER_ORIGIN" in
  let ie := args (get a 0) constr:(In_Image_elim) 7 "FRESHNESS_ELIMINATOR" in
  let d1 := Int.add sd 1 in
  same (get ie 0) (ud d1) "FRESHNESS_DOMAIN";
  same (get ie 1) (vd d1) "FRESHNESS_CODOMAIN";
  same (get ie 2) (level d1 1) "FRESHNESS_SET";
  same (get ie 3) (fd d1) "FRESHNESS_MAP";
  same (get ie 5) (level d1 5) "FRESHNESS_ELEMENT";
  same (get ie 6) (rel 1) "FRESHNESS_LOCAL_EVIDENCE";
  let inj := lower d1 (get ie 4) in
  let _ := match Constr.Unsafe.kind inj with
    | Constr.Unsafe.Rel _ => () | _ => reject "INJECTIVITY_NOT_OUTER_BINDER" end in
  let (b,k,cb,sb) := quartet w td u v f in
  let ih2 := app (dst 4) [|b;k;cb;sb|] in
  let ev := match dir with Forward => ih2 | Reverse =>
    app constr:(@eq_sym) [|ntype ();k;dst 2;ih2|] end in
  let moved := app head [|ntype ();k;eqmot (vd td) b;cb;dst 2;ev|] in
  let miss := app constr:(gen_miss) [|ud td;vd td;fd td;dst 1;dst 5;b;lift td inj;dst 6;sb|] in
  let ad2 := app constr:(card_add) [|vd td;b;dst 2;moved;fx td (dst 5);miss|] in
  let iso := app constr:(gen_iso) [|ud td;vd td;fd td;dst 1;dst 5;dst 7;b;dst 10;sb|] in
  match w with Witness wp wq _ _ _ _ _ _ =>
    Ref.set traces (LeafTrace p q wp wq dir :: Ref.get traces);
    app constr:(Local.equal_counts) [|vd td;dst 7;add (vd td) b (fx td (dst 5));dst 8;succ (dst 2);iso;dst 9;ad2|]
  end.

Ltac2 rec region fuel u v f sd td ws p q expected st lt t :=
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
     let tpred := plain fuel sd td ws pred in
     let sy := image (lift sd u) (lift sd v) (level sd 1) (lift sd f) in
     let ty := image (lift td u) (lift td v) (level td 1) (lift td f) in
     same pred (lam (ntype ()) (card (lift (Int.add sd 1) v) (lift 1 sy) (rel 1))) "REGION_LITERAL_PREDICATE_UNSUPPORTED";
     same tpred (lam (ntype ()) (card (lift (Int.add td 1) v) (lift 1 ty) (rel 1))) "REGION_LITERAL_PREDICATE_DRIFT";
     let (bs,body) := peel_lams 2 (get a 3) in
     same (List.nth bs 0) (ntype ()) "REGION_WITNESS_TYPE";
     same (List.nth bs 1) (card (lift (Int.add sd 1) v) (lift 1 sy) (rel 1)) "REGION_EVIDENCE_TYPE";
     let ev := get a 4 in
     let (ph,pa) := match Constr.Unsafe.kind ev with
       | Constr.Unsafe.App ph pa => (ph,pa) | _ => (ev,Array.of_list []) end in
     let sk := Int.add sd 1 in let sc := Int.add sd 2 in
     let pbody := down 2 (4::p) in
     let y := lift td v in
     if Constr.equal ph constr:(cardinal_Im_intro) then
       (same ev (app constr:(cardinal_Im_intro) [|lift sd u;lift sd v;level sd 1;lift sd f;level sd 2;level sd 3|]) "REGION_COPY_PRODUCER_ORIGIN";
        Ref.set st (SiteTrace p q Copy :: Ref.get st);
        let w := Witness p q sk sc (Int.add td 1) (Int.add td 2) (Int.add td 3) (Int.add td 4) in
        let branch := region fuel u v f sc (Int.add td 4) (w::ws) pbody (down 4 (6::q)) (lift 2 expected) st lt body in
        let b := lams [ens y;ntype ();card (lift 2 y) (rel 2) (rel 1);
                       subseteq (lift 3 y) (rel 3) (lift 3 ty)] branch in
        let copy := app constr:(gen_copy) [|lift td u;y;lift td f;level td 1;level td 2;level td 3|] in
        app constr:(gen_open) [|y;ty;goal;stable_goal goal;copy;b|])
     else
       (let rt := if Constr.equal ph constr:(@NNPP) then Negative else Direct in
        let tev := match rt with
          | Negative =>
            need (Int.equal (Array.length pa) 2) "REGION_NEGATIVE_ARITY";
            same (get pa 0) (app constr:(@ex) [|ntype ();pred|]) "REGION_NEGATIVE_PREDICATE";
            plain fuel sd td ws (get pa 1)
          | _ => plain fuel sd td ws ev end in
        Ref.set st (SiteTrace p q rt :: Ref.get st);
        let w := Witness p q sk sc 0 (Int.add td 1) (Int.add td 2) 0 in
        let ch := match rt with Negative => 6 | _ => 4 end in
        let branch := region fuel u v f sc (Int.add td 2) (w::ws) pbody (down 2 (ch::q)) (lift 2 expected) st lt body in
        let b := lams [ntype ();card (lift 1 y) (lift 1 ty) (rel 1)] branch in
        match rt with
        | Negative => app constr:(@open_nn) [|ntype ();tpred;goal;stable_goal goal;tev;b|]
        | _ => app h [|ntype ();tpred;goal;b;tev|]
        end))
  else if Constr.equal h constr:(@conj) then
    (need (Int.equal (Array.length a) 4) "REGION_CONJ_ARITY";
     same expected (app constr:(and) [|get a 0;get a 1|]) "REGION_CONJ_RESULT";
     app h [|goal_type sd td (get a 0);goal_type sd td (get a 1);
             region fuel u v f sd td ws (3::p) (3::q) (get a 0) st lt (get a 2);
             region fuel u v f sd td ws (4::p) (4::q) (get a 1) st lt (get a 3)|])
  else if Bool.or (Constr.equal h constr:(@proj1)) (Constr.equal h constr:(@proj2)) then
    (need (Int.equal (Array.length a) 3) "REGION_PROJECTION_ARITY";
     same expected (if Constr.equal h constr:(@proj1) then get a 0 else get a 1) "REGION_PROJECTION_RESULT";
     app h [|goal_type sd td (get a 0);goal_type sd td (get a 1);
       region fuel u v f sd td ws (3::p) (3::q) (app constr:(and) [|get a 0;get a 1|]) st lt (get a 2)|])
  else
    (same expected (eqn (level sd 7) (succ (level sd 2))) "REGION_LEAF_RESULT";
     leaf u v f sd td ws p q lt t).
Ltac2 step_wrap u v f mot payload :=
  let ud := fun d => lift d u in let vd := fun d => lift d v in let fd := fun d => lift d f in
  let im := fun d a => image (ud d) (vd d) a (fd d) in
  lams [ens u;ntype ();card (ud 2) (rel 2) (rel 1);
        app (lift 3 mot) [|rel 3;rel 2|];ud 4;neg (member (ud 5) (rel 5) (rel 1));
        ens (vd 6);ntype ();card (vd 8) (rel 2) (rel 1);
        subseteq (vd 9) (rel 3) (im 9 (add (ud 9) (rel 9) (rel 5)))] payload.

Ltac2 app_at root p limit :=
  let rs := Ref.ref [] in
  walk (Ref.ref limit) (fun q ctx t =>
    if same_path p q then
      (let _ := checked_type ctx t limit in
       Ref.set rs ((ctx,encode (Ref.ref limit) t)::Ref.get rs))
    else ()) [] [] (decode (Ref.ref limit) root);
  match Ref.get rs with [x] => x | _ => reject "REGION_PATH_READBACK_MISSING" end.
Ltac2 route_head r :=
  match r with Copy => constr:(gen_open) | Direct => constr:(@ex_ind) | Negative => constr:(@open_nn) end.
Ltac2 validate_target_sites out traces limit :=
  let actual := Ref.ref [] in
  walk (Ref.ref limit) (fun q ctx t =>
    match t with IRApp h a =>
      let h := encode (Ref.ref limit) h in
      let r := if Constr.equal h constr:(gen_open) then Some Copy
        else if Constr.equal h constr:(@ex_ind) then Some Direct
        else if Constr.equal h constr:(@open_nn) then Some Negative else None in
      match r with Some r =>
        need (Int.equal (Array.length a) (match r with Direct => 5 | _ => 6 end)) "TARGET_SITE_ARITY";
        let _ := checked_type ctx t limit in
        let _ := checked_type ctx (get a 4) limit in
        Ref.set actual ((q,r)::Ref.get actual)
      | None => () end
    | _ => () end) [] [] (decode (Ref.ref limit) out);
  need (Int.equal (List.length traces) (List.length (Ref.get actual))) "TARGET_SITE_COUNT_DRIFT";
  List.iter (fun t => match t with SiteTrace p q r =>
    match List.filter (fun x => let (q',_) := x in same_path q q') (Ref.get actual) with
    | [(_,r')] => need (String.equal (route_name r) (route_name r')) "TARGET_SITE_ROUTE_DRIFT"
    | _ => reject "TARGET_SITE_PATH_DRIFT" end
  end) traces.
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
  let (bs,body) := outer gas normalized in
  let (rh,_) := split_app body "RECURSOR_APPLICATION" in
  let r := args body constr:(cardinal_ind) 7 "RECURSOR_UNSUPPORTED" in
  let u := get r 0 in let mot := get r 1 in
  let (v,f) := image_motive u mot in
  let ctx := root_context bs in
  base_contract u v f (get r 2);
  let payload := step_prefix u v f mot (get r 3) gas in
  let source_step := 4::down (List.length bs) [] in
  let target_step := 4::down (Int.add (List.length bs) 2) [] in
  let sp := 1::4::down 7 source_step in
  let tp := down 10 target_step in
  let st := Ref.ref [] in let lt := Ref.ref [] in
  let gmot := generalized_motive u v f in
  let gb := build_base u v f in
  let packed := region gas u v f 8 10 [] sp tp (eqn (level 8 7) (succ (level 8 2))) st lt payload in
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
  (out,traces,leaves,normalized).
End NativeRegions.
