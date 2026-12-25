(* Bounded head-and-telescope contract; no statement-specific dispatch.
   Root-local predicate/producer applications share one argument vector,
   and exactly one top-level old Copy evidence (preceded by its index). *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr Array Int List Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeExact.NativeExact NativeRegions.NativeRegions.
Module DependentContract.
Ltac2 indices n := let rec go i := if Int.lt i n then i::go (Int.add i 1) else [] in go 0.
Ltac2 root_local sd h why :=
 match Constr.Unsafe.kind h with
 | Constr.Unsafe.Rel i=>need (Int.lt sd i) why
 | _=>reject why end.
Ltac2 view sd pred ev sk sc :=
 let (ph,pa) := split_app pred "TYPED_PREDICATE_APP" in
 let (eh,ea) := split_app ev "TYPED_PRODUCER_APP" in
 root_local sd ph "TYPED_PREDICATE_NOT_ROOT_LOCAL";
 root_local sd eh "TYPED_PRODUCER_NOT_ROOT_LOCAL";
 let n := Array.length pa in
 need (Bool.and (Int.le 2 n) (Int.le n 12)) "TYPED_ARGUMENT_ARITY";
 need (Int.equal n (Array.length ea)) "TYPED_PRODUCER_ARITY";
 List.iter (fun i=>same (get pa i) (get ea i) "TYPED_PRODUCER_PREDICATE_ARGUMENT") (indices n);
 let pos := match List.filter (fun i=>Constr.equal (get pa i) (level sd sc)) (indices n) with
 | [i]=>i | _=>reject "TYPED_PROOF_ORIGIN_UNIQUE" end in
 need (Int.lt 0 pos) "TYPED_INDEX_POSITION";
 same (get pa (Int.sub pos 1)) (level sd sk) "TYPED_INDEX_ORIGIN";
 (pa,pos).
(* Optional evidence-consuming wrapper: a local function taking exactly the
   shared predicate args, then its witness/evidence, m, and the original
   equality proof. The equality leaf is itself transformed; the wrapper's
   final application is checked by the native kernel. *)
Ltac2 wrapper sd pa body :=
 let (h,a) := split_app body "TYPED_CONSUMER_APP" in
 root_local sd h "TYPED_CONSUMER_NOT_ROOT_LOCAL";
 let n := Array.length pa in
 need (Int.equal (Array.length a) (Int.add n 4)) "TYPED_CONSUMER_ARITY";
 List.iter (fun i=>same (get a i) (lift 2 (get pa i)) "TYPED_CONSUMER_PREFIX") (indices n);
 same (get a n) (rel 2) "TYPED_CONSUMER_WITNESS";
 same (get a (Int.add n 1)) (rel 1) "TYPED_CONSUMER_EVIDENCE";
 same (get a (Int.add n 2)) (level sd 7) "TYPED_CONSUMER_COUNT";
 (h,a).
End DependentContract.
