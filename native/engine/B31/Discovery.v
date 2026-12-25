(* SPDX-License-Identifier: MIT *)
From Coq Require Import Logic.Classical_Prop.
From Ltac2 Require Import Ltac2 Constr Array Int List Ref Message Control.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import RegionAudit NativeRegions.
From B25 Require Import Receipt.
From B30 Require Import EqualityTransport.
From B31 Require Import EvidenceSearch ConstructiveLemmaSearch.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
 NativeExact.NativeExact.

Definition stable_classical_case (P G : Prop) (stable : Stable G)
  (yes : P -> G) (no : ~P -> G) : G.
Proof.
  apply stable. intro reject_goal.
  apply reject_goal, no. intro p. exact (reject_goal (yes p)).
Qed.

Module Discovery.
Ltac2 key t := NativeRewrite.NativeRewrite.constant_of (NativeRewrite.NativeRewrite.native t).
Ltac2 is_key c t := NativeRewrite.NativeRewrite.is_const c t.
Ltac2 show tag t := Message.print (Message.concat (Message.of_string tag) (Message.of_constr t)).
Ltac2 closed_site_type ctx t limit :=
  rebuild_checked (close_type ctx (decode (Ref.ref limit) (checked_type ctx t limit))) limit.
Ltac2 disjunction_case () :=
  match Constr.Unsafe.kind constr:(or) with
  | Constr.Unsafe.Ind ind _ => Constr.Unsafe.case ind
  | _ => reject "DISCOVERY_OR_REFERENCE"
  end.
Ltac2 let_origin ctx term :=
  match term with
  | IRRel i =>
    (match List.nth_opt ctx (Int.sub i 1) with
    | Some (LetFrame p _ _ _ _) => Some (1::p)
    | _ => None
    end)
  | _ => None
  end.
Ltac2 rec below p q :=
  match p with
  | [] => same_path p q
  | _::tail => if same_path p q then true else below tail q
  end.
Ltac2 site_context p ctx t limit :=
  log_path "NATIVE_DISCOVERY_SITE " p;
  show "NATIVE_DISCOVERY_TYPED_TELESCOPE " (checked_envelope ctx t limit);
  List.iteri (fun i frame =>
    log_path "NATIVE_DISCOVERY_BINDER " (frame_id frame);
    show "NATIVE_DISCOVERY_BINDER_TYPE " (checked_type ctx (IRRel (Int.add i 1)) limit))
    ctx.
Ltac2 inspect src references limit :=
  let raw := checked_body src limit in
  let keys := List.map key references in
  let matched := Ref.ref [] in
  let regions := Ref.ref [] in
  let left := Ref.ref 24 in
  let record_role p role ctx t info through :=
    Ref.set regions ((p,role,ctx,t,info,through)::Ref.get regions) in
  walk (Ref.ref limit) (fun p ctx t =>
    match t with
    | IRConst c _ =>
      if List.exist (Constant.equal c) keys then
        (let n := Ref.get left in
         need (Int.lt 0 n) "BUDGET_DISCOVERY_SITES";
         Ref.set left (Int.sub n 1);
         Ref.set matched ((p,ctx,t)::Ref.get matched))
      else ()
    | IRCase ci pred _ _ scr _ =>
      let role := if Constr.Unsafe.Case.equal ci (ex_case_info ()) then "existential-case"
                  else if Constr.Unsafe.Case.equal ci (disjunction_case ()) then "disjunction-case"
                  else "native-case" in
      record_role p role ctx t (Some (pred,scr)) (let_origin ctx scr)
    | IRApp h args =>
      if is_key (key constr:(@ex_ind)) h then
        record_role p "existential-eliminator" ctx t None
          (if Int.equal (Array.length args) 5 then let_origin ctx (get args 4) else None)
      else if EqualityTransport.EqualityTransport.is_elim h then
        record_role p "equality-transport" ctx t None
          (if Int.equal (Array.length args) 6 then let_origin ctx (get args 5) else None)
      else ()
    | _=>()
    end) [] [] (decode (Ref.ref limit) raw);
  List.iter (fun (p,ctx,t) =>
    site_context p ctx t limit;
    show "NATIVE_DISCOVERY_REFERENCE " (encode (Ref.ref limit) t);
    show "NATIVE_DISCOVERY_REFERENCE_TYPE " (closed_site_type ctx t limit);
    (match p with
    | 0::parent =>
      let (app_ctx,application) := NativeRegions.NativeRegions.app_at raw parent limit in
      show "NATIVE_DISCOVERY_APPLICATION_TYPE "
        (closed_site_type app_ctx (NativeRewrite.NativeRewrite.native application) limit)
    | _ => () end);
    List.iter (fun (q,role,ctx',t',info,through) =>
      let flow := match through with Some o => below p o | None => false end in
      if Bool.or (below p q) flow then
        (log (String.concat " " ["NATIVE_DISCOVERY_ROLE";role]);
         log_path "NATIVE_DISCOVERY_ROLE_PATH " q;
         show "NATIVE_DISCOVERY_REGION_TYPE " (checked_type ctx' t' limit);
         if flow then log "NATIVE_DISCOVERY_VIA_LOCAL_DEFINITION" else ();
         match info with
         | Some (motive,scrutinee) =>
           show "NATIVE_DISCOVERY_MOTIVE " (encode (Ref.ref limit) motive);
           show "NATIVE_DISCOVERY_SCRUTINEE_TYPE " (checked_type ctx' scrutinee limit);
           if below p (1::q) then log "NATIVE_DISCOVERY_IN_SCRUTINEE" else ()
         | None=>()
         end)
      else ()) (Ref.get regions)) (List.rev (Ref.get matched));
  log_num "NATIVE_DISCOVERY_COUNT " (List.length (Ref.get matched)).

Ltac2 classic_argument t :=
  match t with
  | IRApp h a =>
    if is_key (key constr:(classic)) h then
      (need (Int.equal (Array.length a) 1) "DISCOVERY_CLASSIC_ARITY"; Some (get a 0))
    else None
  | _ => None
  end.
Ltac2 Type split := [ CaseSplit (term,term,term array option,term array)
                    | ElimSplit (term,term,term,term,term,term) ].
Ltac2 Type composition := [ Composition (path, frame list, term, term, path list) ].
Ltac2 direct_split t :=
  match t with
  | IRCase ci pred _ inv scr arms =>
    if Constr.Unsafe.Case.equal ci (disjunction_case ()) then
      match classic_argument scr with
      | Some prop => Some (CaseSplit prop pred inv arms)
      | None => None
      end
    else None
  | _ => None
  end.
Ltac2 elim_split t :=
  match t with
  | IRApp h a =>
    if is_key (key constr:(@or_ind)) h then
      (need (Int.equal (Array.length a) 6) "DISCOVERY_OR_ELIM_ARITY";
       match classic_argument (get a 5) with
       | Some classic_prop =>
         Some (ElimSplit (get a 0) (get a 1) (get a 2)
                         (get a 3) (get a 4) classic_prop)
       | None => None
       end)
    else None
  | _ => None
  end.
Ltac2 local_split t :=
  match t with
  | IRLet _ _ _ value body =>
    match body with
    | IRCase ci _ _ _ (IRRel i) _ =>
      if Bool.and (Int.equal i 1) (Constr.Unsafe.Case.equal ci (disjunction_case ())) then
        match classic_argument value with Some _ => Some (value,body) | None => None end
      else None
    | _ => None
    end
  | _ => None
  end.
Ltac2 split_sites raw limit :=
  let rows := Ref.ref [] in
  walk (Ref.ref limit) (fun p _ t =>
    let add := fun () => Ref.set rows (p :: Ref.get rows) in
    match direct_split t with
    | Some _ => add ()
    | None => match local_split t with
              | Some _ => add ()
              | None => match elim_split t with Some _ => add () | None => () end
              end
    end) [] [] (decode (Ref.ref limit) raw);
  Ref.get rows.
Ltac2 split_view t limit :=
  match local_split t with
  | Some (value,body) =>
    let en := fun x => encode (Ref.ref limit) x in
    let exposed := Constr.Unsafe.substnl [en value] 0 (en body) in
    direct_split (decode (Ref.ref limit) exposed)
  | None => match direct_split t with Some s => Some s | None => elim_split t end
  end.
Ltac2 has_site expected p :=
  List.exist (fun site => below site p) expected.
Ltac2 proof_slot ctx t limit :=
  need (String.equal (EqualityTransport.EqualityTransport.sort_of ctx
    (encode (Ref.ref limit) t) limit) "PROP") "DISCOVERY_COMPUTATION_UNVERIFIED".
Ltac2 case_obligation ctx t pred inv arms limit :=
  let en := fun x => encode (Ref.ref limit) x in
  (match inv with None => () | Some _ => reject "DISCOVERY_CASE_INVERSION" end);
  need (Int.equal (Array.length arms) 2) "DISCOVERY_CASE_ARITY";
  let goal := checked_type ctx t limit in
  (match pred with
  | IRLam _ _ _ body =>
    (* The return predicate must be independent of the eliminated proof. *)
    same (en body) (lift 1 goal) "DISCOVERY_DEPENDENT_MOTIVE"
  | _ => reject "DISCOVERY_MOTIVE_TELESCOPE"
  end);
  goal.
Ltac2 split_obligation ctx t view limit :=
  match view with
  | CaseSplit prop pred inv arms =>
    (prop,case_obligation ctx t pred inv arms limit)
  | ElimSplit prop neg goal _ _ classic_prop =>
    let en := fun x => encode (Ref.ref limit) x in
    let expected_neg := NativeRewrite.NativeRewrite.native
      (app constr:(not) [|en prop|]) in
    need (types_conv ctx neg expected_neg limit) "DISCOVERY_OR_ELIM_COMPLEMENT";
    need (types_conv ctx prop classic_prop limit) "DISCOVERY_OR_ELIM_PROPOSITION";
    need (types_conv ctx goal (NativeRewrite.NativeRewrite.native
      (checked_type ctx t limit)) limit) "DISCOVERY_OR_ELIM_GOAL";
    (prop,en goal)
  end.
Ltac2 log_obligation p ctx goal limit :=
  let needed := EvidenceSearch.EvidenceSearch.stability_type goal in
  let closed := rebuild_checked (close_type ctx (EvidenceSearch.EvidenceSearch.ir needed)) limit in
  let closed_goal := rebuild_checked (close_type ctx (EvidenceSearch.EvidenceSearch.ir goal)) limit in
  let rec outside n frames :=
    match frames with
    | [] => []
    | _::rest => if Int.equal n 0 then rest else outside (Int.sub n 1) rest
    end in
  log_path "DISCOVERY_OBLIGATION_SITE " p;
  show "DISCOVERY_OBLIGATION_GOAL " closed_goal;
  List.iteri (fun i frame =>
    log_path "DISCOVERY_OBLIGATION_BINDER_ORIGIN " (frame_id frame);
    let ty := match frame with
      | BindFrame _ _ _ ty => ty
      | LetFrame _ _ _ ty _ => ty end in
    show "DISCOVERY_OBLIGATION_BINDER_TYPE "
      (rebuild_checked (close_type (outside i ctx) ty) limit)) ctx;
  show "DISCOVERY_OBLIGATION_STABILITY " closed.
(* A branch body can be hoisted only if it does not capture its branch
   hypothesis and is checked at the goal in the common telescope. *)
Ltac2 closed_branch ctx goal branch limit : term option :=
  match branch with
  | IRLam _ _ _ body =>
    let raw := encode (Ref.ref limit) body in
    let captured := Ref.ref false in
    let fuel := Ref.ref limit in
    let rec scan depth term :=
      tick fuel;
      match Constr.Unsafe.kind term with
      | Constr.Unsafe.Rel i => if Int.equal i (Int.add depth 1) then Ref.set captured true else ()
      | _ => Constr.Unsafe.iter_with_binders (fun d _ => Int.add d 1) scan depth term
      end in
    scan 0 raw;
    if Ref.get captured then None else
    (
      let proof := NativeRewrite.NativeRewrite.native (lower 1 raw) in
      if NativeRewrite.NativeRewrite.contains_constant (key constr:(classic)) proof limit
      then None else
      let actual := checked_type ctx proof limit in
      if types_conv ctx (NativeRewrite.NativeRewrite.native actual)
           (NativeRewrite.NativeRewrite.native goal) limit
      then Some proof else None)
  | _ => None
  end.
Ltac2 branch_candidate ctx goal first second limit : (term * bool * bool) option :=
  match (closed_branch ctx goal first limit,closed_branch ctx goal second limit) with
  | (Some first_proof,Some second_proof) =>
    need (Constr.equal (encode (Ref.ref limit) first_proof)
      (encode (Ref.ref limit) second_proof))
      "DISCOVERY_BRANCH_PROOF_AMBIGUOUS";
    Some (first_proof,true,true)
  | (Some candidate,None) => Some (candidate,false,true)
  | (None,Some candidate) => Some (candidate,false,false)
  | (None,None) => None
  end.
Ltac2 obligations src limit :=
  let raw := checked_body src limit in
  walk (Ref.ref limit) (fun p ctx t =>
    match split_view t limit with
    | Some view =>
      let (_,goal) := split_obligation ctx t view limit in
      log_obligation p ctx goal limit
    | None => ()
    end) [] [] (decode (Ref.ref limit) raw).
Ltac2 composition_kind t :=
  match t with
  | IRApp h _ =>
    (match h with
    | IRConst _ _ =>
      if is_key (key constr:(@ex_ind)) h then "EX_ELIM"
      else if EqualityTransport.EqualityTransport.is_elim h then "EQ_TRANSPORT"
      else if is_key (key constr:(@nat_ind)) h then "INDUCTION"
      else "APPLICATION"
    | IRCtor c _ =>
      if match Constr.Unsafe.kind constr:(@ex_intro) with
         | Constr.Unsafe.Constructor reference _ => Constructor.equal c reference
         | _ => false end
      then "EX_INTRO" else "INDUCTIVE_CONSTRUCTOR"
    | _ => "APPLICATION" end)
  | IRCase ci _ _ _ _ _ =>
    if Constr.Unsafe.Case.equal ci (ex_case_info ())
    then "EX_ELIM" else "INDUCTIVE_CASE"
  | IRLam _ _ _ _ => "BINDER"
  | IRLet _ _ _ _ _ => "LOCAL_DEFINITION"
  | _ => "SUBTERM"
  end.
(* B39-M/N: finite generation for an indexed Prop existential over nat.
   The checker, rather than this syntax-directed search, authorizes every
   generated base, step and final recursor application. *)
Ltac2 generated_consume fuel :=
  let n := Ref.get fuel in
  need (Int.lt 0 n) "DISCOVERY_GENERATION_BUDGET";
  let remaining := Int.sub n 1 in
  Ref.set fuel remaining;
  if Bool.or (Int.equal remaining 768)
       (Bool.or (Int.equal remaining 512) (Int.equal remaining 256))
  then log_num "DISCOVERY_SEARCH_FUEL_REMAINING " remaining else ().
Ltac2 generated_ex goal :=
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(@ex)) with
    | (Constr.Unsafe.Ind i _, Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length a) 2)
      then Some (get a 0,get a 1) else None
    | _ => None end)
  | _ => None end.
Ltac2 rec generated_abstract fuel selected depth t :=
  generated_consume fuel;
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Rel i =>
    if Int.le i depth then t
    else if Int.equal i (Int.add selected depth) then rel (Int.add depth 1)
    else rel (Int.add i 1)
  | _ => Constr.Unsafe.map_with_binders (fun d _ => Int.add d 1)
      (generated_abstract fuel selected) depth t
  end.
Ltac2 rec generated_occurs fuel selected depth t :=
  generated_consume fuel;
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Rel i => Int.equal i (Int.add selected depth)
  | _ =>
    let found := Ref.ref false in
    Constr.Unsafe.iter_with_binders (fun d _ => Int.add d 1)
      (fun d child => if generated_occurs fuel selected d child
        then Ref.set found true else ()) depth t;
    Ref.get found
  end.
Ltac2 generated_merge old new :=
  match (old,new) with
  | (None,None) => None
  | (Some proof,None) => Some proof
  | (None,Some proof) => Some proof
  | (Some first,Some second) =>
    need (Constr.equal first second) "DISCOVERY_GENERATION_AMBIGUOUS";
    Some first
  end.
Ltac2 generated_exact ctx goal fuel limit :=
  let rec scan i frames found :=
    match frames with
    | [] => found
    | _::tail =>
      generated_consume fuel;
      let ty := checked_type ctx (IRRel i) limit in
      let next := if types_conv ctx (NativeRewrite.NativeRewrite.native ty)
        (NativeRewrite.NativeRewrite.native goal) limit
        then generated_merge found (Some (rel i)) else found in
      scan (Int.add i 1) tail next
    end in
  match scan 1 ctx None with
  | Some proof => Some proof
  | None =>
    (match Constr.Unsafe.kind goal with
    | Constr.Unsafe.App h a =>
      (match (Constr.Unsafe.kind h,Constr.Unsafe.kind constr:(@eq)) with
      | (Constr.Unsafe.Ind i _,Constr.Unsafe.Ind j _) =>
        if Bool.and (Ind.equal i j) (Int.equal (Array.length a) 3) then
          (if NativeRewrite.NativeRewrite.equal_ir ctx
              (NativeRewrite.NativeRewrite.native (get a 1))
              (NativeRewrite.NativeRewrite.native (get a 2)) limit
          then Some (app constr:(@eq_refl) [|get a 0;get a 1|])
          else None)
        else None
      | _ => None end)
    | _ => None end)
  end.
Ltac2 generated_applications ctx goal fuel limit :=
  let branch_fuel := Ref.ref 128 in
  let branch () :=
    let left := Ref.get branch_fuel in
    if Int.le left 0 then false else
      (Ref.set branch_fuel (Int.sub left 1); generated_consume fuel; true) in
  let rec grow term depth found :=
    if Bool.neg (branch ()) then found else
    let ty := checked_type ctx (NativeRewrite.NativeRewrite.native term) limit in
    let found := if types_conv ctx (NativeRewrite.NativeRewrite.native ty)
        (NativeRewrite.NativeRewrite.native goal) limit
      then generated_merge found (Some term) else found in
    if Int.le depth 0 then found else
    match Constr.Unsafe.kind ty with
    | Constr.Unsafe.Prod b _ =>
      let rec arguments i frames found :=
        match frames with
        | [] => found
        | _::tail =>
          if Bool.neg (branch ()) then found else
          let aty := checked_type ctx (IRRel i) limit in
          let next := if types_conv ctx (NativeRewrite.NativeRewrite.native aty)
              (NativeRewrite.NativeRewrite.native (Constr.Binder.type b)) limit
            then grow (app term [|rel i|]) (Int.sub depth 1) found
            else found in
          arguments (Int.add i 1) tail next
        end in arguments 1 ctx found
    | _ => found end in
  let rec scan i frames found :=
    match frames with
    | [] => found
    | _::tail =>
      if Int.le (Ref.get branch_fuel) 0 then found else
        scan (Int.add i 1) tail (grow (rel i) 3 found)
    end in
  let result := scan 1 ctx None in
  log_num "DISCOVERY_APPLICATION_BRANCHES " (Int.sub 128 (Ref.get branch_fuel));
  if Int.le (Ref.get branch_fuel) 0 then log "DISCOVERY_APPLICATION_BRANCH_BUDGET" else ();
  result.
(* Witness-producing applications are considered only after the cheaper
   constructor and local-variable candidates fail. Every intermediate
   application is checked in the original typed context. *)
Ltac2 generated_nat_applications ctx fuel limit :=
  let rec arguments i frames args :=
    match frames with
    | [] => args
    | _::tail =>
      generated_consume fuel;
      let ty := checked_type ctx (IRRel i) limit in
      let args := if types_conv ctx (NativeRewrite.NativeRewrite.native ty)
          (NativeRewrite.NativeRewrite.native constr:(nat)) limit
        then List.append args [rel i; app constr:(S) [|rel i|]]
        else List.append args [rel i] in
      arguments (Int.add i 1) tail args
    end in
  let args := arguments 1 ctx [constr:(O)] in
  let rec grow term depth found :=
    generated_consume fuel;
    let ty := checked_type ctx (NativeRewrite.NativeRewrite.native term) limit in
    let found := if types_conv ctx (NativeRewrite.NativeRewrite.native ty)
        (NativeRewrite.NativeRewrite.native constr:(nat)) limit
      then List.append found [term] else found in
    if Int.le depth 0 then found else
    match Constr.Unsafe.kind ty with
    | Constr.Unsafe.Prod b _ =>
      let rec apply_args args found :=
        match args with
        | [] => found
        | arg::tail =>
          generated_consume fuel;
          let aty := checked_type ctx
            (NativeRewrite.NativeRewrite.native arg) limit in
          let found := if types_conv ctx (NativeRewrite.NativeRewrite.native aty)
              (NativeRewrite.NativeRewrite.native (Constr.Binder.type b)) limit
            then grow (app term [|arg|]) (Int.sub depth 1) found
            else found in
          apply_args tail found
        end in apply_args args found
    | _ => found end in
  let rec scan i frames found :=
    match frames with
    | [] => found
    | _::tail => scan (Int.add i 1) tail (grow (rel i) 2 found)
    end in scan 1 ctx [].
Ltac2 rec generated_prove ctx goal fuel depth used limit :=
  generated_consume fuel;
  if Int.le depth 0 then None else
  let goal := NativeExact.NativeExact.expose (Ref.ref limit) goal in
  match generated_exact ctx goal fuel limit with
  | Some proof => Some proof
  | None =>
    let structural := match Constr.Unsafe.kind goal with
    | Constr.Unsafe.Prod binder body =>
      let domain := Constr.Binder.type binder in
      let frame := BindFrame [(-3);List.length ctx] None (Constr.Binder.relevance binder)
        (NativeRewrite.NativeRewrite.native domain) in
      (* Introducing a source-typed binder consumes fuel, but not the
         inference depth reserved for proof search under the telescope. *)
      (match generated_prove (frame::ctx) body fuel depth used limit with
      | Some proof =>
        let result := lam domain proof in
        let actual := checked_type ctx (NativeRewrite.NativeRewrite.native result) limit in
        need (types_conv ctx (NativeRewrite.NativeRewrite.native actual)
          (NativeRewrite.NativeRewrite.native goal) limit)
          "DISCOVERY_GENERATED_PRODUCT_TYPE";
        log "DISCOVERY_GENERATED_PRODUCT_INTRO";
        Some result
      | None => None end)
    | Constr.Unsafe.App head args =>
      (match (Constr.Unsafe.kind head,Constr.Unsafe.kind constr:(and)) with
      | (Constr.Unsafe.Ind i _,Constr.Unsafe.Ind j _) =>
        if Bool.and (Ind.equal i j) (Int.equal (Array.length args) 2) then
          let lhs := get args 0 in
          let rhs := get args 1 in
          (match generated_prove ctx lhs fuel (Int.sub depth 1) used limit with
          | Some lproof =>
            (match generated_prove ctx rhs fuel (Int.sub depth 1) used limit with
            | Some rproof =>
              let result := app constr:(@conj) [|lhs;rhs;lproof;rproof|] in
              let actual := checked_type ctx (NativeRewrite.NativeRewrite.native result) limit in
              need (types_conv ctx (NativeRewrite.NativeRewrite.native actual)
                (NativeRewrite.NativeRewrite.native goal) limit)
                "DISCOVERY_GENERATED_CONJUNCTION_TYPE";
              log "DISCOVERY_GENERATED_CONJUNCTION_INTRO";
              Some result
            | None => None end)
          | None => None end)
        else None
      | _ => None end)
    | _ => None end in
    match structural with Some proof => Some proof | None =>
    let rec backward i frames found := match frames with
    | [] => found
    | _::tail =>
      generated_consume fuel;
      let ty := checked_type ctx (IRRel i) limit in
      let next := match Constr.Unsafe.kind ty with
      | Constr.Unsafe.Prod binder result =>
        if Constr.equal result (lift 1 goal) then
          let premise := Constr.Binder.type binder in
          let premise_sort := checked_type ctx (NativeRewrite.NativeRewrite.native premise) limit in
          if types_conv ctx (NativeRewrite.NativeRewrite.native premise_sort)
              (NativeRewrite.NativeRewrite.native constr:(Prop)) limit then
            (match generated_prove ctx premise fuel (Int.sub depth 1) used limit with
            | Some argument =>
              let proof := app (rel i) [|argument|] in
              let actual := checked_type ctx (NativeRewrite.NativeRewrite.native proof) limit in
              need (types_conv ctx (NativeRewrite.NativeRewrite.native actual)
                (NativeRewrite.NativeRewrite.native goal) limit)
                "DISCOVERY_BACKWARD_TYPE";
              log "DISCOVERY_BACKWARD_IMPLICATION";
              generated_merge found (Some proof)
            | None => found end)
          else found
        else found
      | _ => found end in
      backward (Int.add i 1) tail next
    end in
    let backward_proof := backward 1 ctx None in
    match backward_proof with Some proof => Some proof | None =>
    let direct := match generated_ex goal with
    | Some (carrier,predicate) =>
      if types_conv ctx (NativeRewrite.NativeRewrite.native carrier)
          (NativeRewrite.NativeRewrite.native constr:(nat)) limit then
        let rec witnesses i frames candidates :=
          match frames with
          | [] => candidates
          | _::tail =>
            generated_consume fuel;
            let ty := checked_type ctx (IRRel i) limit in
            let candidates := if types_conv ctx (NativeRewrite.NativeRewrite.native ty)
                (NativeRewrite.NativeRewrite.native constr:(nat)) limit
              then List.append candidates [rel i;app constr:(S) [|rel i|]]
              else candidates in
            witnesses (Int.add i 1) tail candidates
          end in
        let rec choose candidates found :=
          match candidates with
          | [] => found
          | witness::tail =>
            generated_consume fuel;
            let claim := app predicate [|witness|] in
            let claim := NativeExact.NativeExact.expose (Ref.ref limit) claim in
            let next := match generated_prove ctx claim fuel (Int.sub depth 1) used limit with
            | Some proof =>
              let result := app constr:(@ex_intro)
                [|carrier;predicate;witness;proof|] in
              let actual := checked_type ctx (NativeRewrite.NativeRewrite.native result) limit in
              need (types_conv ctx (NativeRewrite.NativeRewrite.native actual)
                (NativeRewrite.NativeRewrite.native goal) limit)
                "DISCOVERY_GENERATED_WITNESS_TYPE";
              log "DISCOVERY_GENERATED_EXISTENTIAL_WITNESS";
              generated_merge found (Some result)
            | None => found end in
            choose tail next
          end in
        let direct := choose (witnesses 1 ctx [constr:(O)]) None in
        match direct with
        | Some _ => direct
        | None => choose (generated_nat_applications ctx fuel limit) None
        end
      else None
    | None => generated_applications ctx goal fuel limit end in
    match direct with Some proof => Some proof | None =>
      let goal_sort := checked_type ctx (NativeRewrite.NativeRewrite.native goal) limit in
      if types_conv ctx (NativeRewrite.NativeRewrite.native goal_sort)
          (NativeRewrite.NativeRewrite.native constr:(Prop)) limit
      then
        let rec eliminate i frames found :=
          match frames with
          | [] => found
          | frame::tail =>
            generated_consume fuel;
            let origin := frame_id frame in
            let evidence_ty := checked_type ctx (IRRel i) limit in
            let next := if List.exist (same_path origin) used then found else
              match generated_ex (NativeExact.NativeExact.expose
                (Ref.ref limit) evidence_ty) with
              | Some (carrier,predicate) =>
                let xframe := BindFrame ((-1)::origin) None
                  Constr.Binder.Relevant (NativeRewrite.NativeRewrite.native carrier) in
                let pred_x := app (lift 1 predicate) [|rel 1|] in
                let pframe := BindFrame ((-2)::origin) None
                  Constr.Binder.Relevant (NativeRewrite.NativeRewrite.native pred_x) in
                let handler_goal := lift 2 goal in
                (match generated_prove (pframe::xframe::ctx) handler_goal fuel
                    (Int.sub depth 1) (origin::used) limit with
                | Some body =>
                  let handler := lam carrier (lam pred_x body) in
                  let proof := app constr:(@ex_ind)
                    [|carrier;predicate;goal;handler;rel i|] in
                  let actual := checked_type ctx (NativeRewrite.NativeRewrite.native proof) limit in
                  need (types_conv ctx (NativeRewrite.NativeRewrite.native actual)
                    (NativeRewrite.NativeRewrite.native goal) limit)
                    "DISCOVERY_GENERATED_ELIM_TYPE";
                  log_path "DISCOVERY_GENERATED_PROP_EXISTENTIAL_ELIM " origin;
                  generated_merge found (Some proof)
                | None => found end)
              | None => found end in
            eliminate (Int.add i 1) tail next
          end in eliminate 1 ctx None
      else None
    end
    end
    end
  end.
Ltac2 generated_independent_trailing ctx selected fuel limit :=
  let rec scan i frames :=
    if Int.le selected i then true else
    match frames with
    | [] => false
    | frame::tail =>
      let ty := checked_type ctx (IRRel i) limit in
      let dependent_ty := generated_occurs fuel selected 0 ty in
      let dependent_value := match frame with
      | LetFrame _ _ _ _ value =>
        generated_occurs fuel selected 0 (lift i (encode (Ref.ref limit) value))
      | _ => false end in
      if Bool.or dependent_ty dependent_value then false
      else scan (Int.add i 1) tail
    end in scan 1 ctx.
Ltac2 generated_induction ctx goal limit :=
  match generated_ex goal with
  | None => None
  | Some _ =>
    let fuel := Ref.ref 4096 in
    let rec choose i frames found :=
      match frames with
      | [] => found
      | frame::tail =>
        generated_consume fuel;
        let ty := checked_type ctx (IRRel i) limit in
        let next := if Bool.and
            (types_conv ctx (NativeRewrite.NativeRewrite.native ty)
              (NativeRewrite.NativeRewrite.native constr:(nat)) limit)
            (generated_occurs fuel i 0 goal) then
          if Bool.neg (generated_independent_trailing ctx i fuel limit) then
            (log_path "DISCOVERY_GENERATION_DEPENDENT_CONTEXT_UNSUPPORTED "
              (frame_id frame); found)
          else
          match frame with
          | BindFrame origin _ _ _ =>
            let body := generated_abstract fuel i 0 goal in
            let motive := lam constr:(nat) body in
            let motive_ty := checked_type ctx (NativeRewrite.NativeRewrite.native motive) limit in
            need (types_conv ctx (NativeRewrite.NativeRewrite.native motive_ty)
              (NativeRewrite.NativeRewrite.native constr:(nat -> Prop)) limit)
              "DISCOVERY_GENERATED_MOTIVE_TYPE";
            let base_goal := Constr.Unsafe.substnl [constr:(O)] 0 body in
            show "DISCOVERY_GENERATED_BASE_GOAL " base_goal;
            (match generated_prove ctx base_goal fuel 6 [] limit with
            | None => found
            | Some base =>
              log "DISCOVERY_GENERATED_BASE_CHECKED";
              let kframe := BindFrame ((-3)::origin) None Constr.Binder.Relevant
                (NativeRewrite.NativeRewrite.native constr:(nat)) in
              let lifted_body := Constr.Unsafe.liftn 1 2 body in
              let ih_ty := Constr.Unsafe.substnl [rel 1] 0 lifted_body in
              let ihframe := BindFrame ((-4)::origin) None Constr.Binder.Relevant
                (NativeRewrite.NativeRewrite.native ih_ty) in
              let step_body := Constr.Unsafe.liftn 2 2 body in
              let step_goal := Constr.Unsafe.substnl
                [app constr:(S) [|rel 2|]] 0 step_body in
              show "DISCOVERY_GENERATED_STEP_GOAL " step_goal;
              show "DISCOVERY_GENERATED_IH_TYPE " ih_ty;
              (match generated_prove (ihframe::kframe::ctx) step_goal fuel 8 [] limit with
              | None => log "DISCOVERY_GENERATED_STEP_UNRESOLVED"; found
              | Some step_proof =>
                let step := lam constr:(nat) (lam ih_ty step_proof) in
                let candidate := app constr:(@nat_ind)
                  [|motive;base;step;rel i|] in
                let actual := checked_type ctx (NativeRewrite.NativeRewrite.native candidate) limit in
                need (types_conv ctx (NativeRewrite.NativeRewrite.native actual)
                  (NativeRewrite.NativeRewrite.native goal) limit)
                  "DISCOVERY_GENERATED_INDUCTION_TYPE";
                log_path "DISCOVERY_GENERATED_INDUCTION_BINDER " origin;
                show "DISCOVERY_GENERATED_INDUCTION_MOTIVE " motive;
                log_num "DISCOVERY_GENERATION_STEPS "
                  (Int.sub 4096 (Ref.get fuel));
                generated_merge found (Some candidate)
              end)
            end)
          | _ => found end
        else found in
        choose (Int.add i 1) tail next
      end in choose 1 ctx None
  end.
Ltac2 rec transform_cases fuel limit expected sites pruned witnesses composed p ctx t :=
  tick fuel;
  let en := fun x => encode (Ref.ref limit) x in
  let process := fun p' ctx' x =>
    if has_site expected p' then
      (proof_slot ctx' x limit;
       let original := decode (Ref.ref limit) (checked_type ctx' x limit) in
       let built := transform_cases fuel limit expected sites pruned witnesses composed p' ctx' x in
       let resulting := decode (Ref.ref limit) (checked_type ctx' built limit) in
       need (types_conv ctx' original resulting limit) "DISCOVERY_COMPOSE_TYPE_DRIFT";
       need (Bool.neg (List.exist (fun record =>
         match record with Composition site _ _ _ _ => same_path site p' end)
         (Ref.get composed))) "DISCOVERY_COMPOSE_DUPLICATE";
       let dependencies := List.filter (fun site => below site p')
         (List.map (fun record => match record with
           Composition site _ _ _ _ => site end) (Ref.get composed)) in
       Ref.set composed (Composition p' ctx' original built dependencies::Ref.get composed);
       log_path "DISCOVERY_COMPOSE_SITE " p';
       log (String.concat " " ["DISCOVERY_COMPOSE_KIND";composition_kind x]);
       show "DISCOVERY_COMPOSE_GOAL "
         (rebuild_checked (close_type ctx' original) limit);
       show "DISCOVERY_COMPOSE_SOURCE " (checked_envelope ctx' x limit);
       show "DISCOVERY_COMPOSE_RESULT " (checked_envelope ctx' built limit);
       show "DISCOVERY_COMPOSE_SOURCE_TERM " (encode (Ref.ref limit) x);
       show "DISCOVERY_COMPOSE_RESULT_TERM " (encode (Ref.ref limit) built);
       List.iter (log_path "DISCOVERY_COMPOSE_DEPENDENCY ") dependencies;
       List.iteri (fun i frame =>
         log_path "DISCOVERY_COMPOSE_BINDER_ORIGIN " (frame_id frame);
         show "DISCOVERY_COMPOSE_BINDER_TYPE "
           (checked_type ctx' (IRRel (Int.add i 1)) limit)) ctx';
       built)
    else x in
  let down := fun i fr => process (i::p) (fr::ctx) in
  match split_view t limit with
  | Some view =>
    let (proposition,goal) := split_obligation ctx t view limit in
    log_obligation p ctx goal limit;
    let ready := match view with
      | ElimSplit _ _ _ first second _ => branch_candidate ctx goal first second limit
      | CaseSplit _ _ _ _ => None end in
    let planned := match ready with
      | Some _ => view
      | None => match view with
        | ElimSplit prop neg result first second classic_prop =>
          ElimSplit prop neg result
            (process (4::p) ctx first) (process (5::p) ctx second) classic_prop
        | CaseSplit _ _ _ _ => view end end in
    let common := match ready with
      | Some proof => Some proof
      | None => match planned with
        | ElimSplit _ _ _ first second _ => branch_candidate ctx goal first second limit
        | CaseSplit _ _ _ _ => None end end in
    (match common with
    | Some (proof,shared,first_selected) =>
      Ref.set sites (p :: Ref.get sites);
      (match ready with
      | Some _ =>
        let discarded := List.filter (fun site =>
          Bool.and (below site p) (Bool.neg (same_path site p))) expected in
        Ref.set pruned (List.append discarded (Ref.get pruned));
        List.iter (log_path "DISCOVERY_PRUNED_SITE ") discarded
      | None =>
        let dropped := (if first_selected then 5 else 4)::p in
        let discarded := List.filter (fun site => below site dropped) expected in
        Ref.set sites (List.filter (fun site => Bool.neg (below site dropped))
          (Ref.get sites));
        Ref.set witnesses (List.filter (fun pair =>
          let (site,_) := pair in Bool.neg (below site dropped)) (Ref.get witnesses));
        Ref.set composed (List.filter (fun record =>
          match record with Composition site _ _ _ _ => Bool.neg (below site dropped) end)
          (Ref.get composed));
        Ref.set pruned (List.append discarded
          (List.filter (fun site => Bool.neg (below site dropped)) (Ref.get pruned)));
        List.iter (log_path "DISCOVERY_PRUNED_SITE ") discarded
      end);
      log_path (if shared then "DISCOVERY_COMMON_BRANCH " else "DISCOVERY_INDEPENDENT_BRANCH ") p;
      proof
    | None =>
      let enumeration := ConstructiveLemmaSearch.ConstructiveLemmaSearch.enumeration_add_bound
        ctx goal limit in
      match enumeration with
      | Some proof =>
        let envelope := rebuild_checked (close ctx
          (NativeRewrite.NativeRewrite.native proof)) limit in
        EvidenceSearch.EvidenceSearch.audit envelope;
        Ref.set sites (p :: Ref.get sites);
        Ref.set witnesses ((p,envelope)::Ref.get witnesses);
        log_path "DISCOVERY_CONSTRUCTIVE_ENUMERATION_BOUND " p;
        NativeRewrite.NativeRewrite.native proof
      | None =>
      let generated := generated_induction ctx goal limit in
      match generated with
      | Some proof =>
        Ref.set sites (p :: Ref.get sites);
        log_path "DISCOVERY_GENERATED_CASE " p;
        NativeRewrite.NativeRewrite.native proof
      | None =>
      let decision := ConstructiveLemmaSearch.ConstructiveLemmaSearch.decision_for_membership
        ctx (en proposition) limit in
      match decision with
      | Some proof =>
        let (yes,no) := match planned with
        | CaseSplit _ _ _ arms =>
          let branches := map_case_arms p p arms
            (fun p' _ arm => process p' ctx arm) in
          (get branches 0,get branches 1)
        | ElimSplit _ _ _ first second _ => (first,second)
        end in
        let neg := app constr:(not) [|en proposition|] in
        let out := NativeRewrite.NativeRewrite.native
          (app constr:(@or_ind)
            [|en proposition;neg;goal;en yes;en no;proof|]) in
        let actual := NativeRewrite.NativeRewrite.native (checked_type ctx out limit) in
        need (types_conv ctx (NativeRewrite.NativeRewrite.native goal) actual limit)
          "DISCOVERY_DECISION_CASE_TYPE_DRIFT";
        let envelope := rebuild_checked (close ctx
          (NativeRewrite.NativeRewrite.native proof)) limit in
        EvidenceSearch.EvidenceSearch.audit envelope;
        Ref.set sites (p :: Ref.get sites);
        Ref.set witnesses ((p,envelope)::Ref.get witnesses);
        log_path "DISCOVERY_CONSTRUCTIVE_DECISION " p;
        out
      | None =>
      let coverage := ConstructiveLemmaSearch.ConstructiveLemmaSearch.cover_bound
        ctx goal limit in
      match coverage with
      | Some proof =>
        let envelope := rebuild_checked (close ctx
          (NativeRewrite.NativeRewrite.native proof)) limit in
        EvidenceSearch.EvidenceSearch.audit envelope;
        Ref.set sites (p :: Ref.get sites);
        Ref.set witnesses ((p,envelope)::Ref.get witnesses);
        log_path "DISCOVERY_CONSTRUCTIVE_COVER_BOUND " p;
        NativeRewrite.NativeRewrite.native proof
      | None =>
      let stability := EvidenceSearch.EvidenceSearch.search ctx goal 512 16 limit in
      let envelope := rebuild_checked (close ctx (EvidenceSearch.EvidenceSearch.ir stability)) limit in
      let (yes,no) := match planned with
      | CaseSplit _ _ _ arms =>
        let branches := map_case_arms p p arms
          (fun p' _ arm => process p' ctx arm) in
        (get branches 0,get branches 1)
      | ElimSplit _ _ _ first second _ => (first,second)
      end in
      let out := NativeRewrite.NativeRewrite.native
        (app constr:(@stable_classical_case)
          [|en proposition;goal;stability;en yes;en no|]) in
      let actual := NativeRewrite.NativeRewrite.native (checked_type ctx out limit) in
      need (types_conv ctx (NativeRewrite.NativeRewrite.native goal) actual limit) "DISCOVERY_CASE_TYPE_DRIFT";
      Ref.set sites (p :: Ref.get sites);
      Ref.set witnesses ((p,envelope)::Ref.get witnesses);
      log_path "DISCOVERY_STABLE_CASE " p;
      (match view with ElimSplit _ _ _ _ _ _ => log "DISCOVERY_STABLE_OR_ELIM"
                      | CaseSplit _ _ _ _ => () end);
      out end end end end end)
  | None =>
    match t with
    | IRLam n r ty b => IRLam n r ty (down 1 (BindFrame p n r ty) b)
    | IRLet n r ty v b =>
      let v' := process (1::p) ctx v in
      IRLet n r ty v' (down 2 (LetFrame p n r ty v') b)
    | IRCast value kind ty =>
      need (Bool.neg (has_site expected (1::p))) "DISCOVERY_TYPE_SITE_UNSUPPORTED";
      IRCast (process (0::p) ctx value) kind ty
    | IRCase ci pred rel inv scr arms =>
      need (Bool.neg (has_site expected (0::p))) "DISCOVERY_MOTIVE_SITE_UNSUPPORTED";
      need (Bool.neg (has_site expected (1::p))) "DISCOVERY_SCRUTINEE_SITE_UNSUPPORTED";
      need (Bool.neg (has_site expected (2::p))) "DISCOVERY_INVERSION_SITE_UNSUPPORTED";
      let arms' := map_case_arms p p arms
        (fun p' _ arm => process p' ctx arm) in
      IRCase ci pred rel inv scr arms'
    | IRApp h args =>
      IRApp (process (0::p) ctx h)
        (Array.mapi (fun i v => process ((Int.add i 1)::p) ctx v) args)
    | _ => t
    end
  end.
Ltac2 candidate_with_evidence src limit :=
  let raw := checked_body src limit in
  let proof := decode (Ref.ref limit) raw in
  proof_slot [] proof limit;
  let expected := split_sites raw limit in
  need (Bool.neg (List.is_empty expected)) "DISCOVERY_NO_STABLE_CASE";
  let rewritten := Ref.ref [] in
  let pruned := Ref.ref [] in
  let witnesses := Ref.ref [] in
  let composed := Ref.ref [] in
  let out := transform_cases (Ref.ref limit) limit expected rewritten pruned witnesses composed [] [] proof in
  List.iter (fun record => match record with
    | Composition site ctx original built dependencies =>
      let actual := decode (Ref.ref limit) (checked_type ctx built limit) in
      need (types_conv ctx original actual limit) "DISCOVERY_COMPOSE_TYPE_DRIFT";
      List.iter (fun dependency =>
        need (Bool.and (Bool.neg (same_path dependency site)) (below dependency site))
          "DISCOVERY_COMPOSE_DEPENDENCY_INVALID";
        need (List.exist (fun record => match record with
          | Composition path _ _ _ _ => same_path path dependency end)
          (Ref.get composed)) "DISCOVERY_COMPOSE_DEPENDENCY_MISSING") dependencies;
      log_path "DISCOVERY_FINAL_COMPOSE_SITE " site
    end) (Ref.get composed);
  let actual := Ref.get rewritten in
  let accounted := List.append actual (Ref.get pruned) in
  need (Int.equal (List.length expected) (List.length accounted)) "DISCOVERY_UNVISITED_CASE";
  List.iter (fun p => need (List.exist (same_path p) accounted) "DISCOVERY_UNVISITED_CASE") expected;
  need (Bool.neg (NativeRewrite.NativeRewrite.contains_constant (key constr:(classic)) out limit))
    "DISCOVERY_RETAINED_CLASSIC";
  (rebuild_checked out limit,Ref.get witnesses).
Ltac2 candidate src limit := let (proof,_) := candidate_with_evidence src limit in proof.
(* Fresh universe instances of polymorphic registered lemmas differ between
   candidate generation and replay.  Align only those constants for the
   structural body receipt; every other node remains subject to exact equality.
   Both bodies are independently kernel checked at the identical public type. *)
Ltac2 registered_lemma c :=
  List.exist (fun entry => match entry with
    | ConstructiveLemmaSearch.ConstructiveLemmaSearch.Entry _ term =>
      let rec head t := match t with
      | IRCast value _ _ => head value
      | IRConst k _ => k
      | _ => reject "CONSTRUCTIVE_LEMMA_REGISTRY_HEAD" end in
      Constant.equal c (head (NativeRewrite.NativeRewrite.native term))
    end) (ConstructiveLemmaSearch.ConstructiveLemmaSearch.registry ()).
Ltac2 rec align_lemma_instances expected actual :=
  match (expected,actual) with
  | (IRConst c u, IRConst d _) =>
    if Bool.and (Constant.equal c d) (registered_lemma c)
    then IRConst d u else actual
  | (IRApp h a, IRApp k b) =>
    if Int.equal (Array.length a) (Array.length b) then
      IRApp (align_lemma_instances h k)
        (Array.mapi (fun i t => align_lemma_instances t (Array.get b i)) a)
    else actual
  | (IRLam _ _ ty body, IRLam n r ty' body') =>
    IRLam n r (align_lemma_instances ty ty')
      (align_lemma_instances body body')
  | (IRProd _ _ ty body, IRProd n r ty' body') =>
    IRProd n r (align_lemma_instances ty ty')
      (align_lemma_instances body body')
  | (IRLet _ _ ty value body, IRLet n r ty' value' body') =>
    IRLet n r (align_lemma_instances ty ty')
      (align_lemma_instances value value')
      (align_lemma_instances body body')
  | _ => actual
  end.
Ltac2 audit src dst limit :=
  Receipt.Receipt.same_type src dst limit;
  let (expected,witnesses) := candidate_with_evidence src limit in
  let actual := checked_body dst limit in
  let aligned := align_lemma_instances
    (decode (Ref.ref limit) expected) (decode (Ref.ref limit) actual) in
  same expected (encode (Ref.ref limit) aligned) "DISCOVERY_ACTUAL_BODY_DRIFT";
  List.iter (fun (p,envelope) =>
    log_path "DISCOVERY_EVIDENCE_AUDIT_SITE " p;
    EvidenceSearch.EvidenceSearch.audit envelope) witnesses;
  RegionAudit.RegionAudit.require_closed dst;
  log "DISCOVERY_RECEIPT_PASS".

(* Source-guided regions are selected from real kernel terms.  A reference is
   supplied by the complete dependency graph, not inferred from a theorem
   name.  Each selected open subterm and its replacement are checked in the
   same lexical telescope before the whole body is checked again. *)
Ltac2 Type guided_region := [ GuidedRegion (path, frame list, term, constr, path list, constr) ].
Ltac2 guided_region_node t := match t with
  | IRApp _ _ => true | IRCase _ _ _ _ _ _ => true
  | IRLet _ _ _ _ _ => true | IRCast _ _ _ => true
  | _ => false end.
Ltac2 guided_contains keys t limit :=
  List.for_all (fun k => NativeRewrite.NativeRewrite.contains_constant k t limit) keys.
Ltac2 guided_contains_any keys t limit :=
  List.exist (fun k => NativeRewrite.NativeRewrite.contains_constant k t limit) keys.
Ltac2 guided_reference_count keys t limit :=
  let count := Ref.ref 0 in
  walk (Ref.ref limit) (fun _ _ node => match node with
    | IRConst c _ => if List.exist (Constant.equal c) keys
      then Ref.set count (Int.add 1 (Ref.get count)) else ()
    | _ => () end) [] [] t;
  Ref.get count.
Ltac2 guided_reflexive ctx goal limit :=
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h,Constr.Unsafe.kind constr:(@eq)) with
    | (Constr.Unsafe.Ind i _,Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length a) 3) then
        (if NativeRewrite.NativeRewrite.equal_ir ctx
            (NativeRewrite.NativeRewrite.native (get a 1))
            (NativeRewrite.NativeRewrite.native (get a 2)) limit
         then Some (app constr:(@eq_refl) [|get a 0;get a 1|])
         else None)
      else None
    | _ => None end)
  | _ => None end.
Ltac2 guided_regions raw references limit :=
  need (Bool.neg (List.is_empty references)) "DISCOVERY_REGION_REFERENCES_EMPTY";
  let keys := List.map key references in
  let tree := decode (Ref.ref limit) raw in
  need (guided_contains keys tree limit) "DISCOVERY_REGION_REFERENCE_MISSING";
  let rows := Ref.ref [] in
  let budget := Ref.ref 24 in
  walk (Ref.ref limit) (fun p ctx t =>
    if Bool.and (guided_region_node t) (guided_contains_any keys t limit) then
      let n := Ref.get budget in
      need (Int.lt 0 n) "DISCOVERY_REGION_BUDGET";
      Ref.set budget (Int.sub n 1);
      if String.equal (EqualityTransport.EqualityTransport.sort_of ctx
           (encode (Ref.ref limit) t) limit) "PROP" then
        let goal := checked_type ctx t limit in
        let origins := List.map frame_id ctx in
        let envelope := checked_envelope ctx t limit in
        Ref.set rows (GuidedRegion p ctx t goal origins envelope::Ref.get rows)
      else ()
    else ()) [] [] tree;
  need (Bool.neg (List.is_empty (Ref.get rows))) "DISCOVERY_REGION_NO_PROOF_SCOPE";
  log_num "DISCOVERY_REGION_COUNT " (List.length (Ref.get rows));
  List.rev (Ref.get rows).
Ltac2 rec guided_replace fuel target replacement p ctx t limit :=
  tick fuel;
  if same_path p target then
    (let old_type := checked_type ctx t limit in
     let new_type := checked_type ctx replacement limit in
     need (types_conv ctx (NativeRewrite.NativeRewrite.native old_type)
       (NativeRewrite.NativeRewrite.native new_type) limit)
       "DISCOVERY_REGION_INSERT_TYPE";
     replacement)
  else
    let child := fun i x => guided_replace fuel target replacement (i::p) ctx x limit in
    let down := fun i frame x => guided_replace fuel target replacement
      (i::p) (frame::ctx) x limit in
    match t with
    | IRLam n r ty body => IRLam n r ty (down 1 (BindFrame p n r ty) body)
    | IRLet n r ty value body =>
      let value' := child 1 value in
      let old_value_ty := checked_type ctx value limit in
      let new_value_ty := checked_type ctx value' limit in
      need (types_conv ctx (NativeRewrite.NativeRewrite.native old_value_ty)
        (NativeRewrite.NativeRewrite.native new_value_ty) limit)
        "DISCOVERY_REGION_LET_VALUE_DRIFT";
      IRLet n r ty value' (down 2 (LetFrame p n r ty value') body)
    | IRCast value kind ty => IRCast (child 0 value) kind ty
    | IRApp head args => IRApp (child 0 head)
        (Array.mapi (fun i arg => child (Int.add i 1) arg) args)
    | IRCase ci pred rel inv scr arms =>
      need (Bool.neg (below target (0::p))) "DISCOVERY_REGION_MOTIVE_UNSUPPORTED";
      need (Bool.neg (below target (1::p))) "DISCOVERY_REGION_SCRUTINEE_UNSUPPORTED";
      IRCase ci pred rel inv scr (map_case_arms p p arms
        (fun arm_path _ arm => guided_replace fuel target replacement arm_path ctx arm limit))
    | _ => need (Bool.neg (below target p)) "DISCOVERY_REGION_PATH_UNSUPPORTED"; t
    end.
Ltac2 guided_candidate src references limit :=
  let raw := checked_body src limit in
  let keys := List.map key references in
  let original := decode (Ref.ref limit) raw in
  need (guided_contains keys original limit) "DISCOVERY_REGION_REFERENCE_MISSING";
  let rec solve current chosen remaining :=
    let count := guided_reference_count keys current limit in
    if Int.equal count 0 then
      (let candidate := rebuild_checked current limit in
       need (types_conv [] (NativeRewrite.NativeRewrite.native (Constr.type src))
         (NativeRewrite.NativeRewrite.native (Constr.type candidate)) limit)
         "DISCOVERY_REGION_PUBLIC_TYPE";
       log_num "DISCOVERY_REGION_COMPOSED_COUNT " (List.length chosen);
       (candidate,chosen))
    else
    (need (Int.lt 0 remaining) "DISCOVERY_REGION_COMPOSITION_BUDGET";
     let rows := guided_regions (encode (Ref.ref limit) current) references limit in
     let attempts := Ref.ref 7 in
     let rec choose rows := match rows with
    | [] => reject "DISCOVERY_REGION_NO_CONSTRUCTIVE_PROOF"
    | GuidedRegion p ctx original goal origins source_envelope::tail =>
      if List.exist (fun prior => below prior p) chosen then
        (log_path "DISCOVERY_REGION_NESTED_REPLACEMENT_SKIPPED " p;
         choose tail)
      else
      (
      let left := Ref.get attempts in
      need (Int.lt 0 left) "DISCOVERY_REGION_ATTEMPT_BUDGET";
      Ref.set attempts (Int.sub left 1);
      log_path "DISCOVERY_REGION_ATTEMPT " p;
      show "DISCOVERY_REGION_ATTEMPT_GOAL "
        (rebuild_checked (close_type ctx (NativeRewrite.NativeRewrite.native goal)) limit);
      let fuel := Ref.ref 1024 in
      let direct := match guided_reflexive ctx goal limit with
        | Some proof => Some proof
        | None => generated_exact ctx goal fuel limit end in
      let solved := match direct with
        | Some _ => direct
        | None =>
          generated_prove ctx goal fuel 8 [] limit
        end in
      match solved with
      | None =>
        log_num "DISCOVERY_REGION_SEARCH_STEPS " (Int.sub 1024 (Ref.get fuel));
        log_path "DISCOVERY_REGION_EVIDENCE_MISSING " p;
        choose tail
      | Some proof =>
        log_path "DISCOVERY_REGION_SOLVED " p;
        let replacement := NativeRewrite.NativeRewrite.native proof in
        let old_type := checked_type ctx original limit in
        log "DISCOVERY_REGION_OLD_TYPE_OK";
        let new_type := checked_type ctx replacement limit in
        log "DISCOVERY_REGION_NEW_TYPE_OK";
        need (types_conv ctx (NativeRewrite.NativeRewrite.native old_type)
          (NativeRewrite.NativeRewrite.native new_type) limit)
          "DISCOVERY_REGION_PROOF_TYPE";
        let output := guided_replace (Ref.ref limit) p replacement [] [] current limit in
        log "DISCOVERY_REGION_REPLACED";
        let next_count := guided_reference_count keys output limit in
        need (Int.lt next_count count) "DISCOVERY_REGION_NO_PROGRESS";
        let candidate := rebuild_checked output limit in
        need (types_conv [] (NativeRewrite.NativeRewrite.native (Constr.type src))
          (NativeRewrite.NativeRewrite.native (Constr.type candidate)) limit)
          "DISCOVERY_REGION_PUBLIC_TYPE";
        need (Bool.neg (List.exist (same_path p) chosen))
          "DISCOVERY_REGION_DUPLICATE_REPLACEMENT";
        log_path "DISCOVERY_REGION_SELECTED " p;
        List.iter (log_path "DISCOVERY_REGION_BINDER_ORIGIN ") origins;
        show "DISCOVERY_REGION_SOURCE_ENVELOPE " source_envelope;
        show "DISCOVERY_REGION_RESULT_ENVELOPE " (checked_envelope ctx replacement limit);
        log_num "DISCOVERY_REGION_SEARCH_STEPS " (Int.sub 1024 (Ref.get fuel));
        solve output (p::chosen) (Int.sub remaining 1)
      end)
    end in choose rows) in
  solve original [] 24.
Ltac2 guided_audit src dst references limit :=
  Receipt.Receipt.same_type src dst limit;
  let (expected,_) := guided_candidate src references limit in
  same expected (checked_body dst limit) "DISCOVERY_REGION_ACTUAL_BODY_DRIFT";
  RegionAudit.RegionAudit.require_closed dst;
  log "DISCOVERY_REGION_RECEIPT_PASS".
End Discovery.
