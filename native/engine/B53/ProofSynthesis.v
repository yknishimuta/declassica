(* SPDX-License-Identifier: MIT *)
(* B53 research route. Pending nodes are planner data, never Rocq evars. *)
From Ltac2 Require Import Ltac2 Constr Array Int List Ref Message.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite NativeAssumptions.
From B23 Require Import NativeExact.
From B31 Require Import Discovery.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
  NativeExact.NativeExact.

Module ProofSynthesis.
Ltac2 Type rec plan := [
 | Pending (int, frame list, constr)
 | Abstract (frame list, constr, plan)
 | Both (frame list, constr, constr, constr, plan, plan)
 | ExistsLater (int, int, frame list, constr, constr)
].
Ltac2 Type solved := [ Solved (int, frame list, constr, constr) ].
Ltac2 Type obligation := [
 | NeedProof (int, frame list, constr)
 | NeedWitness (int, frame list, constr)
 | NeedDependentProof (int, frame list, constr, int)
].
Ltac2 Type search_state := [ SearchState (plan, obligation list, solved list ref, int ref) ].
Ltac2 rec obligations p := match p with
 | Pending id ctx goal => [NeedProof id ctx goal]
 | Abstract _ _ child => obligations child
 | Both _ _ _ _ left right => List.append (obligations left) (obligations right)
 | ExistsLater witness_id proof_id ctx carrier predicate =>
   [NeedWitness witness_id ctx carrier;
    NeedDependentProof proof_id ctx predicate witness_id]
 end.
Ltac2 next_id counter :=
  let id := Ref.get counter in Ref.set counter (Int.add id 1); id.
Ltac2 ir t := NativeRewrite.NativeRewrite.native t.
Ltac2 checked ctx goal proof limit :=
  let actual := checked_type ctx (ir proof) limit in
  need (types_conv ctx (ir actual) (ir goal) limit) "B53_PROOF_TYPE";
  proof.
Ltac2 same_relevance x y := match (x,y) with
 | (Constr.Binder.Relevant,Constr.Binder.Relevant) => true
 | (Constr.Binder.Irrelevant,Constr.Binder.Irrelevant) => true
 | _ => false end.
Ltac2 same_frames a b limit :=
  let rec eq a b := match (a,b) with
  | ([],[]) => true
  | (x::xs,y::ys) =>
    if Bool.neg (same_path (frame_id x) (frame_id y)) then false else
    (match (x,y) with
    | (BindFrame _ _ rx tx,BindFrame _ _ ry ty) =>
      if Bool.and (same_relevance rx ry)
        (Constr.equal (encode (Ref.ref limit) tx) (encode (Ref.ref limit) ty))
      then eq xs ys else false
    | (LetFrame _ _ rx tx vx,LetFrame _ _ ry ty vy) =>
      if Bool.and (same_relevance rx ry)
        (Bool.and (Constr.equal (encode (Ref.ref limit) tx) (encode (Ref.ref limit) ty))
          (Constr.equal (encode (Ref.ref limit) vx) (encode (Ref.ref limit) vy)))
      then eq xs ys else false
    | _ => false end)
  | _ => false end in eq a b.
Ltac2 cache_lookup cache ctx goal limit :=
  let rec find rows := match rows with
  | [] => None
  | Solved _ old_ctx old_goal proof::tail =>
    if Bool.and (same_frames old_ctx ctx limit) (Constr.equal old_goal goal)
    then Some (checked ctx goal proof limit) else find tail
  end in find (Ref.get cache).
Ltac2 shape goal which arity :=
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h,Constr.Unsafe.kind which) with
    | (Constr.Unsafe.Ind i _,Constr.Unsafe.Ind j _) =>
      if Bool.and (Ind.equal i j) (Int.equal (Array.length a) arity)
      then Some a else None
    | _ => None end)
  | _ => None end.
Ltac2 rec plan_goal ids ctx goal depth :=
  if Int.le depth 0 then Pending (next_id ids) ctx goal else
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.Prod binder body =>
    let frame := BindFrame [(-53);next_id ids] (Constr.Binder.name binder)
      (Constr.Binder.relevance binder) (ir (Constr.Binder.type binder)) in
    Abstract ctx goal (plan_goal ids (frame::ctx) body (Int.sub depth 1))
  | _ =>
    match shape goal constr:(and) 2 with
    | Some args =>
      let l := Array.get args 0 in let r := Array.get args 1 in
      Both ctx goal l r (plan_goal ids ctx l (Int.sub depth 1))
        (plan_goal ids ctx r (Int.sub depth 1))
    | None =>
      match shape goal constr:(ex) 2 with
      | Some args => ExistsLater (next_id ids) (next_id ids) ctx
          (Array.get args 0) (Array.get args 1)
      | None => Pending (next_id ids) ctx goal end
    end
  end.
(* A witness is inferred from the dependent proof obligation x = t or t = x.
   The other side must be independent of the existential binder. *)
Ltac2 equality_witness predicate :=
  match Constr.Unsafe.kind predicate with
  | Constr.Unsafe.Lambda _ body =>
    (match shape body constr:(@eq) 3 with
    | Some args =>
      let left := Array.get args 1 in let right := Array.get args 2 in
      let candidate := match Constr.Unsafe.kind left with
      | Constr.Unsafe.Rel i => if Int.equal i 1 then Some right else None
      | _ => None end in
      let candidate := match candidate with Some _ => candidate | None =>
        match Constr.Unsafe.kind right with
        | Constr.Unsafe.Rel i => if Int.equal i 1 then Some left else None
        | _ => None end end in
      match candidate with
      | Some term => Some (lower 1 term)
      | None => None end
    | None => None end)
  | _ => None end.
Ltac2 rec solve cache fuel p limit :=
  tick fuel;
  match p with
  | Pending id ctx goal =>
    (match cache_lookup cache ctx goal limit with
    | Some proof => log_num "B53_SHARED_OBLIGATION " id; proof
    | None =>
      let local := Ref.ref 256 in
      let proof := match Discovery.Discovery.generated_prove ctx goal local 8 [] limit with
      | Some proof => proof
      | None => reject "B53_UNRESOLVED_OBLIGATION" end in
      let proof := checked ctx goal proof limit in
      Ref.set cache (Solved id ctx goal proof::Ref.get cache);
      log_num "B53_SOLVED_OBLIGATION " id; proof end)
  | Abstract ctx goal body =>
    let (_,ctx_goal) := match Constr.Unsafe.kind goal with
    | Constr.Unsafe.Prod binder inner => (binder,inner)
    | _ => reject "B53_ABSTRACT_SHAPE" end in
    let proof := solve cache fuel body limit in
    let binder := match Constr.Unsafe.kind goal with
    | Constr.Unsafe.Prod b _ => b | _ => reject "B53_ABSTRACT_SHAPE" end in
    let result := Constr.Unsafe.make (Constr.Unsafe.Lambda binder proof) in
    let _ := ctx_goal in checked ctx goal result limit
  | Both ctx goal lhs rhs left right =>
    let lp := solve cache fuel left limit in
    let rp := solve cache fuel right limit in
    checked ctx goal (app constr:(@conj) [|lhs;rhs;lp;rp|]) limit
  | ExistsLater witness_id proof_id ctx carrier predicate =>
    let witness := match equality_witness predicate with
    | Some term => term
    | None => reject "B53_WITNESS_CONSTRAINT_UNSOLVED" end in
    let _ := checked_type ctx (ir witness) limit in
    let witness_ty := checked_type ctx (ir witness) limit in
    need (types_conv ctx (ir witness_ty) (ir carrier) limit)
      "B53_WITNESS_TYPE";
    log_num "B53_WITNESS_INFERRED_FROM_PROOF_GOAL " witness_id;
    let property := app predicate [|witness|] in
    let proof_plan := Pending proof_id ctx property in
    let property_proof := solve cache fuel proof_plan limit in
    let goal := app constr:(@ex) [|carrier;predicate|] in
    checked ctx goal
      (app constr:(@ex_intro) [|carrier;predicate;witness;property_proof|]) limit
  end.
Ltac2 synthesize goal limit :=
  let ids := Ref.ref 0 in
  let plan := plan_goal ids [] goal 24 in
  let state := SearchState plan (obligations plan) (Ref.ref []) (Ref.ref 256) in
  let proof := match state with
  | SearchState planned pending cache fuel =>
    log_num "B53_CREATED_OBLIGATIONS " (List.length pending);
    solve cache fuel planned limit
  end in
  let proof := checked [] goal proof limit in
  log "B53_ALL_METAS_RESOLVED";
  proof.
(* Source references are search hints only. Their actual bodies and axiom
   closures are checked; the original classical proof is never returned. *)
Ltac2 synthesize_from_source source goal limit :=
  let raw := checked_body source limit in
  let found := Ref.ref None in
  let budget := Ref.ref 64 in
  walk (Ref.ref limit) (fun path _ node =>
    match node with
    | IRConst _ _ =>
      let left := Ref.get budget in
      if Int.le left 0 then () else
      (Ref.set budget (Int.sub left 1);
       let candidate := encode (Ref.ref limit) node in
       let deps := NativeAssumptions.NativeAssumptions.evidence_assumptions candidate in
       if List.is_empty deps then
         let ty := checked_type [] node limit in
         if types_conv [] (ir ty) (ir goal) limit then
           (match Ref.get found with
           | None =>
             log_path "B53_SOURCE_HINT_ORIGIN " path;
             Ref.set found (Some candidate)
           | Some prior => if Constr.equal prior candidate then ()
             else reject "B53_SOURCE_HINT_AMBIGUOUS" end)
         else ()
       else ())
    | _ => () end) [] [] (decode (Ref.ref limit) raw);
  match Ref.get found with
  | Some candidate =>
    log "B53_SOURCE_CONSTRUCTIVE_HINT_SELECTED";
    checked [] goal candidate limit
  | None => reject "B53_SOURCE_NO_CONSTRUCTIVE_HINT"
  end.
End ProofSynthesis.
