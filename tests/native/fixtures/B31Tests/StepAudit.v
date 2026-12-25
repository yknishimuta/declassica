(* Actual source and target induction-step inventory, independent of naming
   the induction hypothesis or counting source-code occurrences. *)
From Ltac2 Require Import Ltac2 Constr Array List Ref Int.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B31 Require Import MixedRegions.
From B31Tests Require Import MixedSources MixedProbe.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex
 NativeExact.NativeExact MixedRegions.MixedRegions.
Ltac2 rec starts a b := match a with []=>true | x::xs=>match b with
 []=>false | y::ys=>if Int.equal x y then starts xs ys else false end end.
Ltac2 under base p := starts (List.rev base) (List.rev p).
Ltac2 step raw limit :=
 let found := Ref.ref [] in
 walk (Ref.ref limit) (fun p _ t=>match t with IRApp h a=>
   if is_head h constr:(nat_ind) then
      (need (Int.le 3 (Array.length a)) "STEP_INDUCTION_ARITY"; Ref.set found ((3::p)::Ref.get found))
   else () | _=>() end) [] [] (nt raw);
 match Ref.get found with [p]=>p | _=>reject "STEP_UNIQUE_NAT_IND" end.
Ltac2 ih_uses raw p limit :=
 let k := 1::p in let count := Ref.ref 0 in
 walk (Ref.ref limit) (fun q ctx t=>
  if under p q then
   match t with IRApp _ a=>
     Array.iter (fun x=>match x with IRRel i=>
       (match origin ctx i with Some o=>if same_path o k then Ref.set count (Int.add 1 (Ref.get count)) else () | None=>() end)
       | _=>() end) a
   | _=>() end else ()) [] [] (nt raw);
 Ref.get count.
Ltac2 inspect_case src dst limit :=
 let s := checked_body src limit in let d := checked_body dst limit in
 let sp := step s limit in let dp := step d limit in
 let sites := source_sites s limit in
 need (Int.equal 3 (List.length sites)) "STEP_SOURCE_COUNT";
 List.iter (fun (p,_)=>need (under sp p) "STEP_SOURCE_SITE_OUTSIDE") sites;
 let ex := Ref.ref 0 in
 walk (Ref.ref limit) (fun q _ t=>match t with IRApp h _ =>
   if Bool.or (is_head h constr:(@ex_ind)) (is_head h constr:(@open_nn)) then
    (need (under dp q) "STEP_TARGET_EXISTENTIAL_OUTSIDE"; Ref.set ex (Int.add 1 (Ref.get ex)))
   else () | _=>() end) [] [] (nt d);
 need (Int.equal 2 (Ref.get ex)) "STEP_TARGET_COUNT";
 let si := ih_uses s sp limit in let di := ih_uses d dp limit in
 need (Int.lt 0 si) "STEP_SOURCE_IH_UNUSED"; need (Int.equal si di) "STEP_IH_ARGUMENT_COUNT_DRIFT";
 log_path "STEP_SOURCE_NAT_IND_STEP " sp; log_path "STEP_TARGET_NAT_IND_STEP " dp;
 log_num "STEP_IH_SOURCE_ARGUMENTS " si; log_num "STEP_IH_TARGET_ARGUMENTS " di;
 log "STEP_TWO_EX_ONE_EQ_SAME_SOURCE_STEP_PASS".
Goal True.
 inspect_case constr:(mixed_forward) constr:(forward_out) 18000;
 inspect_case constr:(mixed_reverse) constr:(reverse_out) 18000;
 inspect_case constr:(mixed_swap_source) constr:(swap_out) 18000;
 exact I.
Qed.
