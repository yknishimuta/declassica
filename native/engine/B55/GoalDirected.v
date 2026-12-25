(* SPDX-License-Identifier: MIT *)
(* B55 research route: the public proposition, not source intermediates,
   determines obligations.  This module does not alter the project driver. *)
From Ltac2 Require Import Ltac2 Constr Array Int List Ref Std Message Control.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite NativeAssumptions.
From B23 Require Import NativeExact.
From B31 Require Import Discovery ConstructiveLemmaSearch.
From B53 Require Import ProofSynthesis.
From B54 Require Import ProofGeneration.
Require Stdlib.Sets.Powerset_facts.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
  NativeExact.NativeExact ProofSynthesis.ProofSynthesis.

Module GoalDirected.
Ltac2 ir t := NativeRewrite.NativeRewrite.native t.
Ltac2 proof ctx goal term limit := ProofSynthesis.ProofSynthesis.checked ctx goal term limit.
Ltac2 consume fuel :=
  let n := Ref.get fuel in
  need (Int.lt 0 n) "B55_SEARCH_BUDGET";
  Ref.set fuel (Int.sub n 1).

Ltac2 rec local_exact i frames ctx goal limit := match frames with
| [] => None
| frame::tail =>
  let actual := checked_type ctx (IRRel i) limit in
  if types_conv ctx (ir actual) (ir goal) limit then
    (log_path "B55_LOCAL_ORIGIN " (frame_id frame); Some (rel i))
  else local_exact (Int.add i 1) tail ctx goal limit
end.
Ltac2 local ctx goal limit := local_exact 1 ctx ctx goal limit.
Ltac2 project ctx goal limit :=
  ProofGeneration.ProofGeneration.local_projection ctx goal limit.

Ltac2 included_args goal :=
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.App h a =>
    (match (Constr.Unsafe.kind h,Constr.Unsafe.kind constr:(Ensembles.Included)) with
    | (Constr.Unsafe.Constant c _,Constr.Unsafe.Constant d _) =>
      if Bool.and (Constant.equal c d) (Int.equal (Array.length a) 3)
      then Some (Array.get a 0,Array.get a 1,Array.get a 2) else None
    | _ => None end)
  | _ => None end.

(* A typed, constructive library lemma already used by the source proof.
   Selection is by its conclusion and actual local premises, never by the
   target theorem's name.  Its transitive closure is audited below. *)
Ltac2 included_add_candidate ctx goal limit :=
  match included_args goal with
  | None => None
  | Some (u,a,b) =>
    let rec choose i frames := match frames with
    | [] => None
    | _::tail =>
      let x := rel i in
      let xty := checked_type ctx (ir x) limit in
      if types_conv ctx (ir xty) (ir u) limit then
        let not_in := app constr:(not)
          [|app constr:(Ensembles.In) [|u;a;x|]|] in
        match local ctx not_in limit with
        | None => choose (Int.add i 1) tail
        | Some hnot =>
          let aadd := app constr:(Ensembles.Add) [|u;a;x|] in
          let badd := app constr:(Ensembles.Add) [|u;b;x|] in
          let inc_add := app constr:(Ensembles.Included) [|u;aadd;badd|] in
          match project ctx inc_add limit with
          | None => choose (Int.add i 1) tail
          | Some hincl =>
            let lemma :=
              ConstructiveLemmaSearch.ConstructiveLemmaSearch.fresh_for_carrier
                ctx u constr:(@Powerset_facts.incl_add_x) limit in
            let deps := NativeAssumptions.NativeAssumptions.evidence_assumptions lemma in
            need (List.is_empty deps) "B55_HELPER_ASSUMPTIONS";
            let result := app lemma [|u;a;b;x;hnot;hincl|] in
            log "B55_CONSTRUCTIVE_HELPER incl_add_x";
            Some (proof ctx goal result limit)
          end
        end
      else choose (Int.add i 1) tail
    end in choose 1 ctx
  end.

Ltac2 equality_args goal := shape goal constr:(@eq) 3.
Ltac2 not_argument goal :=
  match Constr.Unsafe.kind (Std.eval_hnf goal) with
  | Constr.Unsafe.Prod binder body =>
    if Constr.equal body constr:(False) then Some (Constr.Binder.type binder)
    else None
  | _ => None end.

(* Detect a single varying argument of the same typed application.  Any
   dependent codomain that does not admit the lambda is rejected by checked. *)
Ltac2 congruent_function ctx left right a b limit :=
  match (Constr.Unsafe.kind left,Constr.Unsafe.kind right) with
  | (Constr.Unsafe.App lh la,Constr.Unsafe.App rh ra) =>
    if Bool.neg (Bool.and (Constr.equal lh rh)
      (Int.equal (Array.length la) (Array.length ra))) then None else
    let rec differing i found :=
      if Int.le (Array.length la) i then found else
      let l := Array.get la i in let r := Array.get ra i in
      if Constr.equal l r then differing (Int.add i 1) found else
      match found with
      | Some _ => None
      | None =>
        if Bool.and (Constr.equal l a) (Constr.equal r b)
        then differing (Int.add i 1) (Some i) else None
      end in
    match differing 0 None with
    | None => None
    | Some index =>
      let domain := checked_type ctx (ir a) limit in
      let args := Array.mapi (fun i arg =>
        if Int.equal i index then rel 1 else lift 1 arg) la in
      let fn := lam domain (app (lift 1 lh) args) in
      let _ := checked_type ctx (ir fn) limit in
      Some fn
    end
  | _ => None end.

Ltac2 contradiction_from_congruence ctx goal limit :=
  if Bool.neg (Constr.equal goal constr:(False)) then None else
  let rec scan_negative i frames := match frames with
  | [] => None
  | _::tail =>
    let evidence := rel i in
    let ty := checked_type ctx (ir evidence) limit in
    let ty := Std.eval_hnf ty in
    match shape ty constr:(and) 2 with
    | None => scan_negative (Int.add i 1) tail
    | Some parts =>
      let positive := Array.get parts 0 in
      let negative := Array.get parts 1 in
      match not_argument negative with
      | None => scan_negative (Int.add i 1) tail
      | Some outer_eq =>
        match equality_args outer_eq with
        | None => scan_negative (Int.add i 1) tail
        | Some outer =>
          let left := Array.get outer 1 in
          let right := Array.get outer 2 in
          let rec scan_equality j locals := match locals with
          | [] => None
          | _::rest =>
            let eq_ty := checked_type ctx (IRRel j) limit in
            match equality_args eq_ty with
            | None => scan_equality (Int.add j 1) rest
            | Some inner =>
              let a := Array.get inner 1 in
              let b := Array.get inner 2 in
              match congruent_function ctx left right a b limit with
              | None => scan_equality (Int.add j 1) rest
              | Some fn =>
                let domain := Array.get inner 0 in
                let codomain := checked_type ctx (ir left) limit in
                let mapped_eq := app constr:(@f_equal)
                  [|domain;codomain;fn;a;b;rel j|] in
                let neg := app constr:(@proj2)
                  [|positive;negative;evidence|] in
                let result := app neg [|mapped_eq|] in
                log "B55_EQUALITY_CONGRUENCE";
                Some (proof ctx goal result limit)
              end
            end
          end in
          match scan_equality 1 ctx with
          | Some result => Some result
          | None => scan_negative (Int.add i 1) tail end
        end
      end
    end
  end in scan_negative 1 ctx.

Ltac2 rec spend fuel n :=
  if Int.le n 0 then () else (consume fuel; spend fuel (Int.sub n 1)).
Ltac2 general_first ctx goal fuel depth preferred limit :=
  if preferred then None else
  match included_args goal with
  | None => None
  | Some _ =>
    let cap := if Int.lt (Ref.get fuel) 32 then Ref.get fuel else 32 in
    let local_fuel := Ref.ref cap in
    let answer := Control.plus
      (fun () => Discovery.Discovery.generated_prove ctx goal local_fuel
        (Int.sub depth 1) [] limit)
      (fun _ => None) in
    let spent := Int.sub cap (Ref.get local_fuel) in
    spend fuel spent;
    log_num "B55_GOAL_ONLY_GENERAL_STATES " spent;
    answer
  end.
Ltac2 rec search ctx goal fuel depth preferred limit :=
  consume fuel;
  need (Int.lt 0 depth) "B55_SEARCH_DEPTH";
  match local ctx goal limit with
  | Some direct => proof ctx goal direct limit
  | None =>
    match project ctx goal limit with
    | Some direct => proof ctx goal direct limit
    | None =>
      let general := general_first ctx goal fuel depth preferred limit in
      match general with
      | Some result => proof ctx goal result limit
      | None => match included_add_candidate ctx goal limit with
      | Some result => result
      | None =>
        match contradiction_from_congruence ctx goal limit with
        | Some result => result
        | None =>
          let exposed := match Constr.Unsafe.kind goal with
          | Constr.Unsafe.App h _ =>
            (match Constr.Unsafe.kind h with
            | Constr.Unsafe.Constant _ _ => Std.eval_hnf goal
            | _ => goal end)
          | _ => goal end in
          if Bool.neg (Constr.equal exposed goal) then
            proof ctx goal (search ctx exposed fuel (Int.sub depth 1) preferred limit) limit
          else
          match Constr.Unsafe.kind goal with
          | Constr.Unsafe.Prod binder body =>
            let frame := BindFrame [(-55);List.length ctx]
              (Constr.Binder.name binder) (Constr.Binder.relevance binder)
              (ir (Constr.Binder.type binder)) in
            let child := search (frame::ctx) body fuel (Int.sub depth 1) preferred limit in
            proof ctx goal (Constr.Unsafe.make (Constr.Unsafe.Lambda binder child)) limit
          | _ =>
            match shape goal constr:(and) 2 with
            | Some parts =>
              let a := Array.get parts 0 in let b := Array.get parts 1 in
              let lp := search ctx a fuel (Int.sub depth 1) preferred limit in
              let rp := search ctx b fuel (Int.sub depth 1) preferred limit in
              proof ctx goal (app constr:(@conj) [|a;b;lp;rp|]) limit
            | None =>
              match Discovery.Discovery.generated_prove ctx goal fuel
                (Int.sub depth 1) [] limit with
              | Some result => proof ctx goal result limit
              | None => reject "B55_UNRESOLVED_PUBLIC_OBLIGATION" end
            end
          end
        end
      end end
    end
  end.

Ltac2 synthesize_with_hint goal preferred limit :=
  let fuel := Ref.ref 256 in
  let result := search [] goal fuel 24 preferred limit in
  let result := proof [] goal result limit in
  let assumptions := NativeAssumptions.NativeAssumptions.evidence_assumptions result in
  need (List.is_empty assumptions) "B55_FORBIDDEN_DEPENDENCY";
  log_num "B55_STATES_VISITED " (Int.sub 256 (Ref.get fuel));
  result.
Ltac2 synthesize_goal goal limit := synthesize_with_hint goal false limit.

Ltac2 synthesize_from_source_at_goal source goal limit :=
  let raw := checked_body source limit in
  let hint := NativeRewrite.NativeRewrite.contains_constant
    (NativeRewrite.NativeRewrite.constant_of
      (ir constr:(@Powerset_facts.incl_add_x))) (ir raw) limit in
  if hint then log "B55_SOURCE_CONSTRUCTIVE_HELPER_HINT incl_add_x" else ();
  let source_type := Constr.type source in
  (* Source and target are separately instantiated polymorphic declarations.
     Unification establishes their universe correspondence in the current
     proof context; the final checked term and strict body audit remain. *)
  let aligned := Control.plus
    (fun () => Std.unify source_type goal; true)
    (fun _ => false) in
  need aligned
    "B55_PUBLIC_TYPE_DRIFT";
  synthesize_with_hint goal hint limit.
Ltac2 synthesize_from_source source limit :=
  synthesize_from_source_at_goal source (Constr.type source) limit.
End GoalDirected.
