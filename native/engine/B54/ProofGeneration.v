(* SPDX-License-Identifier: MIT *)
(* B54 research route, separate from the formal project driver. *)
From Ltac2 Require Import Ltac2 Constr Array Int List Ref Control Std Message.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B53 Require Import ProofSynthesis.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
  NativeExact.NativeExact ProofSynthesis.ProofSynthesis.

Module ProofGeneration.
Ltac2 ir t := NativeRewrite.NativeRewrite.native t.
Ltac2 pending_goal id goal :=
  log_num "B74_PENDING_ID " id;
  Message.print (Message.concat (Message.of_string "B74_PENDING_TYPE ")
    (Message.of_constr goal)).
Ltac2 equality_instance ty := match Constr.Unsafe.kind ty with
  | Constr.Unsafe.App h _ => match Constr.Unsafe.kind h with
    | Constr.Unsafe.Ind _ u => u
    | _ => reject "B74_EQUALITY_INSTANCE" end
  | _ => reject "B74_EQUALITY_INSTANCE" end.
Ltac2 equality_constant reference universe :=
  match Constr.Unsafe.kind reference with
  | Constr.Unsafe.Constant c _ =>
    Constr.Unsafe.make (Constr.Unsafe.Constant c universe)
  | _ => reject "B74_EQUALITY_CONSTANT" end.
Ltac2 local_projection ctx goal limit :=
  let rec visit i rows := match rows with
  | [] => None
  | _::tail =>
    let evidence := rel i in
    let raw_ty := checked_type ctx (ir evidence) limit in
    let ty := match Constr.Unsafe.kind raw_ty with
    | Constr.Unsafe.App h _ =>
      (match Constr.Unsafe.kind h with
      | Constr.Unsafe.Constant _ _ => Std.eval_hnf raw_ty
      | _ => raw_ty end)
    | _ => raw_ty end in
    match shape ty constr:(and) 2 with
    | None => visit (Int.add i 1) tail
    | Some args =>
      let a := Array.get args 0 in let b := Array.get args 1 in
      if types_conv ctx (ir a) (ir goal) limit then
        Some (checked ctx goal (app constr:(@proj1) [|a;b;evidence|]) limit)
      else if types_conv ctx (ir b) (ir goal) limit then
        Some (checked ctx goal (app constr:(@proj2) [|a;b;evidence|]) limit)
      else visit (Int.add i 1) tail
    end
  end in visit 1 ctx.

(* B74: a typed local equality can transport a proof of a unary predicate.
   The predicate, both endpoints, and the equality are read from the current
   kernel context. No declaration name or reference proof is consulted. *)
Ltac2 local_transport ctx goal limit :=
  let target := match Constr.Unsafe.kind goal with
  | Constr.Unsafe.App h args =>
    if Int.equal (Array.length args) 1 then Some (h,Array.get args 0)
    else None
  | _ => None end in
  match target with
  | None => None
  | Some (head,destination) =>
    let budget := Ref.ref 64 in
    let rec proofs i rows := match rows with
    | [] => None
    | _::tail =>
      let source_proof := rel i in
      let source_type := checked_type ctx (ir source_proof) limit in
      let source := match Constr.Unsafe.kind source_type with
      | Constr.Unsafe.App h args =>
        if Bool.and (Constr.equal h head) (Int.equal (Array.length args) 1)
        then Some (Array.get args 0) else None
      | _ => None end in
      let found := match source with
      | None => None
      | Some origin =>
        let rec equalities j remaining := match remaining with
        | [] => None
        | _::rest =>
          need (Int.lt 0 (Ref.get budget)) "B74_TRANSPORT_BUDGET";
          Ref.set budget (Int.sub (Ref.get budget) 1);
          let equality := rel j in
          let equality_type := checked_type ctx (ir equality) limit in
          let args := shape equality_type constr:(@eq) 3 in
          let candidate := match args with
          | None => None
          | Some args =>
            let universe := equality_instance equality_type in
            let carrier := Array.get args 0 in
            let lhs := Array.get args 1 in
            let rhs := Array.get args 2 in
            let forward := Bool.and (Constr.equal origin lhs)
              (Constr.equal destination rhs) in
            let reverse := Bool.and (Constr.equal origin rhs)
              (Constr.equal destination lhs) in
            (* The fixed eliminator universe is verified here only for nat.
               Other carriers remain typed obligations, not guessed terms. *)
            if Bool.and (Constr.equal carrier constr:(nat))
              (Bool.or forward reverse) then
              let evidence := if forward then equality else
                app (equality_constant constr:(@eq_sym) universe)
                  [|carrier;lhs;rhs;equality|] in
              let motive := lam carrier (app (lift 1 head) [|rel 1|]) in
              let proof := app (equality_constant constr:(@eq_ind) universe)
                [|carrier;origin;motive;source_proof;destination;evidence|] in
              Some (checked ctx goal proof limit)
            else None end in
          match candidate with Some _ => candidate
          | None => equalities (Int.add j 1) rest end
        end in equalities 1 ctx
      end in
      match found with Some _ => found
      | None => proofs (Int.add i 1) tail end
    end in proofs 1 ctx
  end.

Ltac2 rec solve_extended cache fuel p limit :=
  tick fuel;
  match p with
  | Pending id ctx goal =>
    (match cache_lookup cache ctx goal limit with
    | Some proof => proof
    | None =>
      let proof := match local_projection ctx goal limit with
      | Some proof => log_num "B54_SOLVED_INTERMEDIATE " id; proof
      | None => match local_transport ctx goal limit with
        | Some proof => log_num "B74_SOLVED_TRANSPORT " id; proof
        | None =>
          pending_goal id goal;
          solve cache fuel (Pending id ctx goal) limit
        end end in
      let proof := checked ctx goal proof limit in
      Ref.set cache (Solved id ctx goal proof :: Ref.get cache); proof end)
  | Abstract ctx goal child =>
    let binder := match Constr.Unsafe.kind goal with
    | Constr.Unsafe.Prod b _ => b | _ => reject "B54_ABSTRACT_SHAPE" end in
    checked ctx goal
      (Constr.Unsafe.make (Constr.Unsafe.Lambda binder
        (solve_extended cache fuel child limit))) limit
  | Both ctx goal a b left right =>
    let lp := solve_extended cache fuel left limit in
    let rp := solve_extended cache fuel right limit in
    checked ctx goal (app constr:(@conj) [|a;b;lp;rp|]) limit
  | ExistsLater witness_id proof_id ctx carrier predicate =>
    let goal := app constr:(@ex) [|carrier;predicate|] in
    let rec locals i rows := match rows with
    | [] => []
    | _::tail =>
      let t := rel i in
      let ty := checked_type ctx (ir t) limit in
      let rest := locals (Int.add i 1) tail in
      if types_conv ctx (ir ty) (ir carrier) limit then t::rest else rest
    end in
    let candidates := locals 1 ctx in
    let candidates := match equality_witness predicate with
      | Some t => t::candidates | None => candidates end in
    let candidates := if types_conv ctx (ir carrier) (ir constr:(nat)) limit
      then List.append candidates [constr:(O)] else candidates in
    let rec choose choices := match choices with
    | [] => reject "B54_NO_TYPED_WITNESS"
    | witness::rest =>
      Control.plus (fun () =>
        let witness_ty := checked_type ctx (ir witness) limit in
        need (types_conv ctx (ir witness_ty) (ir carrier) limit)
          "B54_WITNESS_TYPE";
        let property := app predicate [|witness|] in
        let proof := solve_extended cache fuel (Pending proof_id ctx property) limit in
        let result := app constr:(@ex_intro)
          [|carrier;predicate;witness;proof|] in
        let _ := witness_id in checked ctx goal result limit)
      (fun _ => choose rest)
    end in choose candidates
  end.

Ltac2 synthesize goal limit :=
  let ids := Ref.ref 0 in
  let plan := plan_goal ids [] goal 24 in
  let cache := Ref.ref [] in let fuel := Ref.ref 256 in
  checked [] goal (solve_extended cache fuel plan limit) limit.

(* Limited nat induction, with the preceding dependent telescope retained in
   the kernel context. The result is abstracted over exactly those binders. *)
Ltac2 rec induct ctx goal remaining limit :=
  need (Int.lt 0 remaining) "B54_INDUCTION_BINDER_BUDGET";
  let (binder,body) := match Constr.Unsafe.kind goal with
  | Constr.Unsafe.Prod b inner => (b,inner)
  | _ => reject "B54_INDUCTION_GOAL_SHAPE" end in
  if types_conv ctx (ir (Constr.Binder.type binder)) (ir constr:(nat)) limit then
    let motive := Constr.Unsafe.make (Constr.Unsafe.Lambda binder body) in
    let result_sort := checked_type
      (BindFrame [(-54);remaining] (Constr.Binder.name binder)
        (Constr.Binder.relevance binder) (ir constr:(nat)) :: ctx)
      (ir body) limit in
    need (types_conv ctx (ir result_sort) (ir constr:(Prop)) limit)
      "B54_INDUCTION_ELIMINATION_SORT";
    let base_ty := app motive [|constr:(O)|] in
    let ih_ty := app (lift 1 motive) [|rel 1|] in
    let step_result := app (lift 2 motive) [|app constr:(S) [|rel 2|]|] in
    let step_ty := prod constr:(nat) (prod ih_ty step_result) in
    let ids := Ref.ref 0 in
    let base := solve_extended (Ref.ref []) (Ref.ref 256)
      (plan_goal ids ctx base_ty 24) limit in
    let step := solve_extended (Ref.ref []) (Ref.ref 256)
      (plan_goal ids ctx step_ty 24) limit in
    checked ctx goal (app constr:(@nat_ind) [|motive;base;step|]) limit
  else
    let frame := BindFrame [(-54);remaining] (Constr.Binder.name binder)
      (Constr.Binder.relevance binder) (ir (Constr.Binder.type binder)) in
    let child := induct (frame::ctx) body (Int.sub remaining 1) limit in
    checked ctx goal (Constr.Unsafe.make (Constr.Unsafe.Lambda binder child)) limit.
Ltac2 synthesize_nat_induction goal limit := induct [] goal 8 limit.
End ProofGeneration.
