(* SPDX-License-Identifier: MIT *)
(* Adapt a checked goal solver to proof-local named hypotheses.  This module
   adds no reconstruction rule; it only closes and reapplies the actual goal. *)
From Ltac2 Require Import Ltac2 Constr Control List.
From B55 Require Import GoalDirected.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeRewrite.
From B31 Require Import ConstructiveLemmaSearch.
Import NativeIR.NativeIR ScopedSites.ScopedSites.

Module ProjectLocal.
Ltac2 rec enumeration ctx goal limit :=
  match Constr.Unsafe.kind goal with
  | Constr.Unsafe.Prod binder body =>
    let frame := BindFrame [(-81);List.length ctx]
      (Constr.Binder.name binder) (Constr.Binder.relevance binder)
      (NativeRewrite.NativeRewrite.native (Constr.Binder.type binder)) in
    let inner := enumeration (frame::ctx) body limit in
    Constr.Unsafe.make (Constr.Unsafe.Lambda binder inner)
  | _ =>
    match ConstructiveLemmaSearch.ConstructiveLemmaSearch.enumeration_add_bound
      ctx goal limit with
    | Some proof => proof
    | None => Control.throw (Invalid_argument None)
    end
  end.

Ltac2 synthesize goal limit :=
  let locals := Control.hyps () in
  let closed := List.fold_left (fun body (id, value, ty) =>
    match value with
    | Some definition => Constr.Unsafe.substnl [definition] 0
        (Constr.Unsafe.closenl [id] 1 body)
    | None =>
      let binder := Constr.Binder.unsafe_make (Some id) Constr.Binder.Relevant ty in
      Constr.Unsafe.make (Constr.Unsafe.Prod binder
        (Constr.Unsafe.closenl [id] 1 body))
    end) goal (List.rev locals) in
  let proof := Control.plus
    (fun () => enumeration [] closed limit)
    (fun _ => GoalDirected.GoalDirected.synthesize_goal closed limit) in
  List.fold_left (fun proof (id, value, _) =>
    match value with
    | Some _ => proof
    | None => Constr.Unsafe.make (Constr.Unsafe.App proof
        [|Constr.Unsafe.make (Constr.Unsafe.Var id)|])
    end)
    proof locals.
End ProjectLocal.
