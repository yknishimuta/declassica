From Coq Require Import Sets.Finite_sets.
From Ltac2 Require Import Ltac2 Constr List Ref Int Array.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B31 Require Import UnifiedReceipt MixedRegions.
From B31Tests Require Import CardinalSources.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
 NativeExact.NativeExact MixedRegions.MixedRegions.
Definition cardinal_out : ltac:(let T:=type of mixed_cardinal in exact T).
Proof.
 let t := B31.UnifiedReceipt.UnifiedReceipt.generate B31.UnifiedReceipt.UnifiedReceipt.Auto constr:(mixed_cardinal) 22000 in exact $t.
Qed.
Ltac2 rec begins a b := match a with []=>true | x::xs=>match b with
 []=>false | y::ys=>if Int.equal x y then begins xs ys else false end end.
Ltac2 inside p q := begins (List.rev p) (List.rev q).
Ltac2 inspect_step raw limit :=
 let found := Ref.ref [] in
 walk (Ref.ref limit) (fun p _ t=>match t with IRApp h a=>
   if is_head h constr:(cardinal_ind) then
     (need (Int.le 4 (Array.length a)) "CARDINAL_STEP_ARITY"; Ref.set found ((4::p)::Ref.get found))
   else () | _=>() end) [] [] (nt raw);
 match Ref.get found with [p]=>p | _=>reject "CARDINAL_STEP_UNIQUE" end.
Ltac2 count_ih raw p limit :=
 let ih := 1::1::1::p in let n := Ref.ref 0 in
 walk (Ref.ref limit) (fun q ctx t=>
  if inside p q then match t with IRApp _ a=>
   Array.iter (fun v=>match v with IRRel i=>
     (match origin ctx i with Some o=>if same_path o ih then Ref.set n (Int.add 1 (Ref.get n)) else ()|None=>()end)
    | _=>() end) a
  | _=>() end else ()) [] [] (nt raw);Ref.get n.
Goal True.
 B31.UnifiedReceipt.UnifiedReceipt.audit B31.UnifiedReceipt.UnifiedReceipt.Auto constr:(mixed_cardinal) constr:(cardinal_out) 22000;
 let s:=checked_body constr:(mixed_cardinal) 22000 in let d:=checked_body constr:(cardinal_out) 22000 in
 let p:=inspect_step s 22000 in let q:=inspect_step d 22000 in
 let rows:=source_sites s 22000 in
 need (Int.equal 3 (List.length rows)) "CARDINAL_SOURCE_COUNT";
 List.iter (fun (x,_)=>need (inside p x) "CARDINAL_SOURCE_SITE_OUTSIDE") rows;
 let out:=Ref.ref 0 in
 walk (Ref.ref 22000) (fun x _ t=>match t with IRApp h _ =>
  if is_head h constr:(@open_nn) then
   (need (inside q x) "CARDINAL_OUTPUT_SITE_OUTSIDE"; Ref.set out (Int.add 1 (Ref.get out)))
  else () | _=>() end) [] [] (nt d);
 need (Int.equal 2 (Ref.get out)) "CARDINAL_TARGET_COUNT";
 let si:=count_ih s p 22000 in let di:=count_ih d q 22000 in
 need (Int.lt 0 si) "CARDINAL_IH_UNUSED"; need (Int.equal si di) "CARDINAL_IH_COUNT_DRIFT";
 log_path "CARDINAL_SOURCE_STEP " p; log_path "CARDINAL_TARGET_STEP " q;
 log_num "CARDINAL_IH_SOURCE_ARGUMENTS " si; log_num "CARDINAL_IH_TARGET_ARGUMENTS " di;
 log "CARDINAL_TWO_NEG_ONE_EQ_DEPENDENT_PREDICATE_STEP_PASS"; exact I.
Qed.
Print Assumptions cardinal_out.
