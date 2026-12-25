(* SPDX-License-Identifier: MIT *)
(* B46-V typed constructive lemma catalogue and bounded membership search. *)
From Ltac2 Require Import Ltac2 Constr List Int Message Array Ref
  Env Std Unification TransparentState.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite NativeAssumptions.
From B23 Require Import NativeExact.
From B31 Require Import ConstructiveLemmas.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
  NativeExact.NativeExact.

Module ConstructiveLemmaSearch.
Ltac2 Type entry := [ Entry (string, constr) ].
Ltac2 ir t := NativeRewrite.NativeRewrite.native t.

(* The explicit ascriptions are checked by Rocq when this module is compiled.
   The term, not the display name, identifies each kernel declaration. *)
Ltac2 registry () := [
  Entry "finite-members-eq" constr:((@finite_members_eq_dec :
    forall (U : Type) (X : Ensembles.Ensemble U),
      Finite_sets.Finite U X -> forall a b : U,
      Ensembles.In U X a -> Ensembles.In U X b -> a = b \/ a <> b));
  Entry "cardinal-finite" constr:((@cardinal_implies_finite :
    forall (U : Type) (A : Ensembles.Ensemble U) (n : nat),
      Finite_sets.cardinal U A n -> Finite_sets.Finite U A));
  Entry "finite-relative-membership" constr:((@relative_in_decidable :
    forall (U : Type) (A B : Ensembles.Ensemble U),
      Finite_sets.Finite U A -> Finite_sets.Finite U B ->
      Ensembles.Included U A B -> forall x : U,
      Ensembles.In U B x -> Ensembles.In U A x \/ ~ Ensembles.In U A x));
  Entry "relative-membership" constr:((@cardinal_relative_in_decidable :
    forall (U : Type) (A B : Ensembles.Ensemble U) (n m : nat),
      Finite_sets.cardinal U A n -> Finite_sets.cardinal U B m ->
      Ensembles.Included U A B -> forall x : U,
      Ensembles.In U B x -> Ensembles.In U A x \/ ~ Ensembles.In U A x));
  Entry "cardinal-list-relation" constr:((@cardinal_list_relation :
    forall (U : Type) (A : Ensembles.Ensemble U) (n : nat),
      Finite_sets.cardinal U A n ->
      exists l : list U, List.NoDup l /\ List.length l = n /\
        (forall y : U, Ensembles.In U A y <-> List.In y l)));
  Entry "cardinal-inclusion-bound" constr:((@cardinal_inclusion_bound :
    forall (U : Type) (A B : Ensembles.Ensemble U) (n m : nat),
      Finite_sets.cardinal U A n -> Finite_sets.cardinal U B m ->
      Ensembles.Included U A B -> n <= m));
  Entry "cardinal-list-cover-bound" constr:((@cardinal_list_cover_bound :
    forall (U : Type) (B : Ensembles.Ensemble U) (m : nat) (cover : list U),
      Finite_sets.cardinal U B m ->
      (forall y : U, Ensembles.In U B y -> List.In y cover) ->
      m <= List.length cover));
  Entry "included-add" constr:((@included_add :
    forall (U : Type) (A : Ensembles.Ensemble U) (x : U),
      Ensembles.Included U A (Ensembles.Add U A x)));
  Entry "in-add-self" constr:((@in_add_self :
    forall (U : Type) (A : Ensembles.Ensemble U) (x : U),
      Ensembles.In U (Ensembles.Add U A x) x));
  Entry "add-cover-from-relation" constr:((@add_cover_from_relation :
    forall (U : Type) (A : Ensembles.Ensemble U) (x : U) (l : list U),
      (forall y : U, Ensembles.In U A y <-> List.In y l) ->
      forall y : U, Ensembles.In U (Ensembles.Add U A x) y ->
        List.In y (x :: l))) ].

Ltac2 check_entry limit e :=
  match e with
  | Entry label term =>
    log (String.concat " " ["CONSTRUCTIVE_LEMMA_CHECK";label]);
    let _ := checked_type [] (ir term) limit in
    let assumptions := NativeAssumptions.NativeAssumptions.evidence_assumptions term in
    need (List.is_empty assumptions) "CONSTRUCTIVE_LEMMA_ASSUMPTIONS";
    log (String.concat " " ["CONSTRUCTIVE_LEMMA_REGISTERED";label])
  end.
Ltac2 check_registry limit := List.iter (check_entry limit) (registry ()).

(* The first native-typed search operation is deliberately narrow: a finite
   super-set must itself be represented by a cardinal proof in the actual
   telescope.  All arguments are taken from typed kernel objects. *)
Ltac2 cardinal_shape t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(Finite_sets.cardinal)) with
    | (Constr.Unsafe.Ind i _, Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length a) 3)
      then Some (Array.get a 0, Array.get a 1, Array.get a 2) else None
    | _ => None end)
  | _ => None end.
Ltac2 membership_shape t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(Ensembles.In)) with
    | (Constr.Unsafe.Constant i _, Constr.Unsafe.Constant j _) =>
      if Bool.and (Constant.equal i j) (Int.equal (Array.length a) 3)
      then Some (Array.get a 0, Array.get a 1, Array.get a 2) else None
    | _ => None end)
  | _ => None end.
Ltac2 add_shape t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(Ensembles.Add)) with
    | (Constr.Unsafe.Constant i _, Constr.Unsafe.Constant j _) =>
      if Bool.and (Constant.equal i j) (Int.equal (Array.length a) 3)
      then Some (Array.get a 0, Array.get a 1, Array.get a 2) else None
    | _ => None end)
  | _ => None end.
Ltac2 same_in ctx a b limit :=
  NativeRewrite.NativeRewrite.equal_ir ctx (ir a) (ir b) limit.
Ltac2 fresh_for_carrier ctx u reference limit :=
  match Constr.Unsafe.kind reference with
  | Constr.Unsafe.Constant c _ =>
    let fresh := Env.instantiate (Std.ConstRef c) in
    let carrier_sort := checked_type ctx (ir u) limit in
    let binder_sort := match Constr.Unsafe.kind (Constr.type fresh) with
      | Constr.Unsafe.Prod b _ => Constr.Binder.type b
      | _ => reject "CONSTRUCTIVE_DECISION_LEMMA_TELESCOPE" end in
    need (Unification.conv Unification.CUMUL (TransparentState.current ())
      carrier_sort binder_sort) "CONSTRUCTIVE_DECISION_UNIVERSE";
    fresh
  | _ => reject "CONSTRUCTIVE_DECISION_LEMMA_INSTANCE" end.
Ltac2 cardinal_entries ctx limit :=
  let rec scan i frames found :=
    match frames with
    | [] => List.rev found
    | frame::tail =>
      let ty := checked_type ctx (IRRel i) limit in
      let next := match cardinal_shape ty with
      | Some (u,a,n) =>
        (i,frame_id frame,u,a,n)::found
      | None => found end in
      scan (Int.add i 1) tail next
    end in scan 1 ctx [].
Ltac2 decision_for_membership ctx proposition limit :=
  match membership_shape proposition with
  | None => None
  | Some (u,a,x) =>
    let entries := cardinal_entries ctx limit in
    let candidates := Ref.ref [] in
    List.iter (fun (i,origin_i,u_i,a_i,n) =>
      let carrier_ok := same_in ctx u u_i limit in
      let set_ok := same_in ctx a a_i limit in
      if Bool.and carrier_ok set_ok then
        List.iter (fun (j,origin_j,u_j,b,m) =>
          if same_in ctx u u_j limit then
            match add_shape b with
            | Some (u_b,a_b,x_b) =>
              if Bool.and (same_in ctx u u_b limit)
                   (Bool.and (same_in ctx a a_b limit) (same_in ctx x x_b limit)) then
                let inc := app (fresh_for_carrier ctx u constr:(@included_add) limit) [|u;a;x|] in
                let mem := app (fresh_for_carrier ctx u constr:(@in_add_self) limit) [|u;a;x|] in
                let proof := app (fresh_for_carrier ctx u
                  constr:(@cardinal_relative_in_decidable) limit)
                  [|u;a;b;n;m;rel i;rel j;inc;x;mem|] in
                let expected := app constr:(or)
                  [|proposition;app constr:(not) [|proposition|]|] in
                let actual := checked_type ctx (ir proof) limit in
                need (types_conv ctx (ir actual) (ir expected) limit)
                  "CONSTRUCTIVE_DECISION_TYPE_DRIFT";
                Ref.set candidates ((proof,origin_i,origin_j)::Ref.get candidates)
              else ()
            | None => () end
          else ()) entries
      else ()) entries;
    match Ref.get candidates with
    | [] => None
    | [(proof,origin_i,origin_j)] =>
      check_registry limit;
      log_path "CONSTRUCTIVE_DECISION_CARDINAL_ORIGIN " origin_i;
      log_path "CONSTRUCTIVE_DECISION_SUPERSET_ORIGIN " origin_j;
      log "CONSTRUCTIVE_DECISION_LEMMA cardinal_relative_in_decidable";
      log "CONSTRUCTIVE_DECISION_PREMISES included_add in_add_self";
      Some proof
    | _ => reject "CONSTRUCTIVE_DECISION_AMBIGUOUS"
    end
  end.
(* A coverage premise is never invented.  Search only actual local binders,
   instantiate the registered bound at their types, and reject ambiguity. *)
Ltac2 cover_target goal :=
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.App head args =>
    (match (Constr.Unsafe.kind head, Constr.Unsafe.kind constr:(le)) with
    | (Constr.Unsafe.Ind i _, Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length args) 2) then
        let m := Array.get args 0 in
        match Constr.Unsafe.kind (Array.get args 1) with
        | Constr.Unsafe.App len largs =>
          (match (Constr.Unsafe.kind len, Constr.Unsafe.kind constr:(@List.length)) with
          | (Constr.Unsafe.Constant c _, Constr.Unsafe.Constant d _) =>
            if Bool.and (Constant.equal c d) (Int.equal (Array.length largs) 2)
            then Some (Array.get largs 0,m,Array.get largs 1) else None
          | _ => None end)
        | _ => None end
      else None
    | _ => None end)
  | _ => None end.
Ltac2 cover_bound ctx goal limit :=
  match cover_target goal with
  | None => None
  | Some (u,m,cover) =>
    let found := Ref.ref [] in
    List.iter (fun (i,origin_i,u_i,b,m_i) =>
      if Bool.and (same_in ctx u u_i limit) (same_in ctx m m_i limit) then
        (
        let partial := app (fresh_for_carrier ctx u
          constr:(@cardinal_list_cover_bound) limit)
          [|u;b;m;cover;rel i|] in
        let premise := match Constr.Unsafe.kind (checked_type ctx (ir partial) limit) with
        | Constr.Unsafe.Prod binder _ => Constr.Binder.type binder
        | _ => reject "CONSTRUCTIVE_COVER_LEMMA_TELESCOPE" end in
        let rec scan j frames := match frames with
        | [] => ()
        | frame::tail =>
          let available := checked_type ctx (IRRel j) limit in
          if types_conv ctx (ir available) (ir premise) limit then
            let proof := app partial [|rel j|] in
            let result := checked_type ctx (ir proof) limit in
            need (types_conv ctx (ir result) (ir goal) limit)
              "CONSTRUCTIVE_COVER_RESULT_TYPE";
            Ref.set found ((proof,origin_i,frame_id frame)::Ref.get found)
          else ();
          scan (Int.add j 1) tail
        end in scan 1 ctx)
      else ()) (cardinal_entries ctx limit);
    match Ref.get found with
    | [] => None
    | [(proof,origin_card,origin_cover)] =>
      check_registry limit;
      log_path "CONSTRUCTIVE_COVER_CARDINAL_ORIGIN " origin_card;
      log_path "CONSTRUCTIVE_COVER_PREMISE_ORIGIN " origin_cover;
      log "CONSTRUCTIVE_COVER_LEMMA cardinal_list_cover_bound";
      Some proof
    | _ => reject "CONSTRUCTIVE_COVER_AMBIGUOUS"
    end
  end.
Ltac2 successor_bound_target goal :=
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(le)) with
    | (Constr.Unsafe.Ind i _, Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length a) 2) then
        match Constr.Unsafe.kind (Array.get a 1) with
        | Constr.Unsafe.App s args =>
          (match (Constr.Unsafe.kind s, Constr.Unsafe.kind constr:(S)) with
          | (Constr.Unsafe.Constructor c _, Constr.Unsafe.Constructor d _) =>
            if Bool.and (Constructor.equal c d) (Int.equal (Array.length args) 1)
            then Some (Array.get a 0,Array.get args 0) else None
          | _ => None end)
        | _ => None end
      else None
    | _ => None end)
  | _ => None end.
Ltac2 ex_parts t := match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(@ex)) with
    | (Constr.Unsafe.Ind i _, Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length a) 2)
      then (Array.get a 0,Array.get a 1)
      else reject "CONSTRUCTIVE_ENUMERATION_SHAPE"
    | _ => reject "CONSTRUCTIVE_ENUMERATION_SHAPE" end)
  | _ => reject "CONSTRUCTIVE_ENUMERATION_SHAPE" end.
Ltac2 and_parts t := match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(and)) with
    | (Constr.Unsafe.Ind i _, Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length a) 2)
      then (Array.get a 0,Array.get a 1)
      else reject "CONSTRUCTIVE_ENUMERATION_PROPERTIES"
    | _ => reject "CONSTRUCTIVE_ENUMERATION_PROPERTIES" end)
  | _ => reject "CONSTRUCTIVE_ENUMERATION_PROPERTIES" end.
Ltac2 list_instance carrier :=
  match Constr.Unsafe.kind carrier with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h, Constr.Unsafe.kind constr:(@list)) with
    | (Constr.Unsafe.Ind i universe, Constr.Unsafe.Ind j _) =>
      need (Bool.and (Ind.equal i j) (Int.equal (Array.length a) 1))
        "CONSTRUCTIVE_ENUMERATION_LIST_TYPE";
      universe
    | _ => reject "CONSTRUCTIVE_ENUMERATION_LIST_TYPE" end)
  | _ => reject "CONSTRUCTIVE_ENUMERATION_LIST_TYPE" end.
Ltac2 at_instance reference universe :=
  match Constr.Unsafe.kind reference with
  | Constr.Unsafe.Constant c _ => Constr.Unsafe.make (Constr.Unsafe.Constant c universe)
  | Constr.Unsafe.Constructor c _ =>
    Constr.Unsafe.make (Constr.Unsafe.Constructor c universe)
  | _ => reject "CONSTRUCTIVE_ENUMERATION_INSTANCE" end.
(* A typed relational reconstruction, keyed by the goal and actual cardinal
   evidence rather than a declaration name.  The list witness exists only
   inside the Prop eliminator's handler. *)
Ltac2 enumeration_add_bound ctx goal limit :=
  match successor_bound_target goal with
  | None => None
  | Some (m,n) =>
    let found := Ref.ref [] in
    let entries := cardinal_entries ctx limit in
    let pairs_left := Ref.ref 64 in
    List.iter (fun (i,origin_i,u,a,n_i) =>
      if same_in ctx n n_i limit then
        List.iter (fun (j,origin_j,u_j,b,m_j) =>
          let remaining := Ref.get pairs_left in
          need (Int.lt 0 remaining) "BUDGET_CONSTRUCTIVE_ENUMERATION_PAIRS";
          Ref.set pairs_left (Int.sub remaining 1);
          if Bool.and (same_in ctx u u_j limit) (same_in ctx m m_j limit) then
            match add_shape b with
            | Some (u_b,a_b,x) =>
              if Bool.and (same_in ctx u u_b limit) (same_in ctx a a_b limit) then
                let enumeration := app (fresh_for_carrier ctx u
                  constr:(@cardinal_list_relation) limit) [|u;a;n;rel i|] in
                let (carrier,predicate) := ex_parts
                  (checked_type ctx (ir enumeration) limit) in
                let universe := list_instance carrier in
                let xframe := BindFrame ((-1)::origin_i) None
                  Constr.Binder.Relevant (ir carrier) in
                let pred_x := app (lift 1 predicate) [|rel 1|] in
                let pframe := BindFrame ((-2)::origin_i) None
                  Constr.Binder.Relevant (ir pred_x) in
                let local := pframe::xframe::ctx in
                let (nodup,rest) := and_parts
                  (NativeExact.NativeExact.expose (Ref.ref limit)
                    (checked_type local (IRRel 1) limit)) in
                let rest_proof := app constr:(@proj2) [|nodup;rest;rel 1|] in
                let (length_eq,membership) := and_parts rest in
                let length_proof := app constr:(@proj1)
                  [|length_eq;membership;rest_proof|] in
                let member_proof := app constr:(@proj2)
                  [|length_eq;membership;rest_proof|] in
                let u2 := lift 2 u in let a2 := lift 2 a in
                let x2 := lift 2 x in let n2 := lift 2 n in
                let m2 := lift 2 m in let b2 := lift 2 b in
                let hb2 := lift 2 (rel j) in
                let cover := app (at_instance constr:(@cons) universe)
                  [|u2;x2;rel 2|] in
                let cover_evidence := app (fresh_for_carrier local u2
                  constr:(@add_cover_from_relation) limit)
                  [|u2;a2;x2;rel 2;member_proof|] in
                let enumeration_b := app (fresh_for_carrier local u2
                  constr:(@cardinal_list_relation) limit)
                  [|u2;b2;m2;hb2|] in
                let (carrier_b,predicate_b) := ex_parts
                  (checked_type local (ir enumeration_b) limit) in
                let _ := list_instance carrier_b in
                let xframe_b := BindFrame ((-1)::origin_j) None
                  Constr.Binder.Relevant (ir carrier_b) in
                let pred_b_x := app (lift 1 predicate_b) [|rel 1|] in
                let pframe_b := BindFrame ((-2)::origin_j) None
                  Constr.Binder.Relevant (ir pred_b_x) in
                let local_b := pframe_b::xframe_b::local in
                let (nodup_b,rest_b) := and_parts
                  (NativeExact.NativeExact.expose (Ref.ref limit)
                    (checked_type local_b (IRRel 1) limit)) in
                let rest_b_proof := app constr:(@proj2)
                  [|nodup_b;rest_b;rel 1|] in
                let (length_eq_b,membership_b) := and_parts rest_b in
                let nodup_b_proof := app constr:(@proj1)
                  [|nodup_b;rest_b;rel 1|] in
                let length_b_proof := app constr:(@proj1)
                  [|length_eq_b;membership_b;rest_b_proof|] in
                let member_b_proof := app constr:(@proj2)
                  [|length_eq_b;membership_b;rest_b_proof|] in
                let u4 := lift 2 u2 in let b4 := lift 2 b2 in
                let m4 := lift 2 m2 in let n4 := lift 2 n2 in
                let cover4 := lift 2 cover in
                let cover_evidence4 := lift 2 cover_evidence in
                let list_in_hyp := app (at_instance constr:(@List.In) universe)
                  [|lift 1 u4;rel 1;rel 3|] in
                let in_b_y := app constr:(Ensembles.In)
                  [|lift 2 u4;lift 2 b4;rel 2|] in
                let list_in_b_y := app (at_instance constr:(@List.In) universe)
                  [|lift 2 u4;rel 2;rel 4|] in
                let iff_b_y := app (lift 2 member_b_proof) [|rel 2|] in
                let forward := prod in_b_y (lift 1 list_in_b_y) in
                let reverse := prod list_in_b_y (lift 1 in_b_y) in
                let to_set := app constr:(@proj2)
                  [|forward;reverse;iff_b_y|] in
                let covered := app (lift 2 cover_evidence4)
                  [|rel 2;app to_set [|rel 1|]|] in
                let inclusion := lam u4 (lam list_in_hyp covered) in
                let bound_lists := app (at_instance
                  constr:(@List.NoDup_incl_length) universe)
                  [|u4;rel 2;cover4;nodup_b_proof;inclusion|] in
                let length_b := app (at_instance constr:(@List.length) universe)
                  [|u4;rel 2|] in
                let cover_length := app (at_instance constr:(@List.length) universe)
                  [|u4;cover4|] in
                let motive_b := lam constr:(nat)
                  (app constr:(le) [|rel 1;lift 1 cover_length|]) in
                let transported_b := app constr:(@eq_ind)
                  [|constr:(nat);length_b;motive_b;bound_lists;
                    m4;length_b_proof|] in
                let length_a := lift 2
                  (app (at_instance constr:(@List.length) universe)
                    [|u2;rel 2|]) in
                let motive_a := lam constr:(nat)
                  (app constr:(le) [|lift 1 m4;app constr:(S) [|rel 1|]|]) in
                let transported := app constr:(@eq_ind)
                  [|constr:(nat);length_a;motive_a;transported_b;
                    n4;lift 2 length_proof|] in
                let handler_b := lam carrier_b (lam pred_b_x transported) in
                let local_goal := lift 2 goal in
                let nested := app constr:(@ex_ind)
                  [|carrier_b;predicate_b;local_goal;handler_b;enumeration_b|] in
                let nested_actual := checked_type local (ir nested) limit in
                need (types_conv local (ir nested_actual) (ir local_goal) limit)
                  "CONSTRUCTIVE_ENUMERATION_NESTED_TYPE";
                let handler := lam carrier (lam pred_x nested) in
                let proof := app constr:(@ex_ind)
                  [|carrier;predicate;goal;handler;enumeration|] in
                let final_type := checked_type ctx (ir proof) limit in
                need (types_conv ctx (ir final_type) (ir goal) limit)
                  "CONSTRUCTIVE_ENUMERATION_RESULT_TYPE";
                Ref.set found ((proof,origin_i,origin_j)::Ref.get found)
              else ()
            | None => () end
          else ()) entries
      else ()) entries;
    match Ref.get found with
    | [] => None
    | [(proof,origin_a,origin_b)] =>
      check_registry limit;
      log_num "CONSTRUCTIVE_ENUMERATION_PAIRS " (Int.sub 64 (Ref.get pairs_left));
      log_path "CONSTRUCTIVE_ENUMERATION_CARDINAL_ORIGIN " origin_a;
      log_path "CONSTRUCTIVE_ENUMERATION_COVERED_CARDINAL_ORIGIN " origin_b;
      log "CONSTRUCTIVE_ENUMERATION_EX_ELIM_TWO cardinal_list_relation";
      log "CONSTRUCTIVE_ENUMERATION_COVER add_cover_from_relation";
      log "CONSTRUCTIVE_ENUMERATION_BOUND NoDup_incl_length";
      log "CONSTRUCTIVE_ENUMERATION_TRANSPORT_TWO eq_ind";
      Some proof
    | _ => reject "CONSTRUCTIVE_ENUMERATION_AMBIGUOUS"
    end
  end.
End ConstructiveLemmaSearch.

(* Bounded type-directed premise search for isolated research controls.  The
   only hints are checked constructive declarations and constructor facts.
   No reference proof or theorem-specific cardinality result is a hint. *)
Create HintDb declassica_constructive discriminated.
#[export] Hint Resolve
  cardinal_implies_finite cardinal_relative_in_decidable
  cardinal_inclusion_bound cardinal_list_cover_bound
  cardinal_list_relation included_add in_add_self
  add_cover_from_relation
  : declassica_constructive.
Ltac declassica_constructive_premises :=
  solve [eauto 8 with declassica_constructive].
