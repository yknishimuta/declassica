(* Shared closed registry: selected by native head identity, never theorem
   names of input or output. Failure in a selected contract is terminal. *)
From Coq Require Import Sets.Image Bool.Bool.
From Ltac2 Require Import Ltac2 Constr List Array Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact NativeParts RegionIndex.
From B24 Require Import NativeRegions RegionParts.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions.
Lemma stable_bool_eq (a b:bool) : Stable (a=b).
Proof. ltac1:(intro nn; destruct (Bool.bool_dec a b) as [e|ne]; [exact e|exfalso; exact (nn ne)]). Qed.
Print Assumptions stable_bool_eq.
Module TypedContracts.
Ltac2 Type domain := [ ImageRegion | LiteralRegion ].
Ltac2 Type root_rule := [ Cardinal | Literal ].
Ltac2 Type producer_contract := [ ProducerContract (route, constr, int) ].
Ltac2 Type stability_contract := [ Structural | ContextWitness (path) ].
Ltac2 Type transport_slot := [ Preserve (int) | Changed (string) ].
Ltac2 Type typed_producer := [ Producer (route, constr, constr, constr, constr, constr, path list, path list) ].
(* Producer(route, domain, predicate, result, full producer, payload,
   producer term free origins, producer inferred-type free origins). *)
Ltac2 head t := match Constr.Unsafe.kind t with Constr.Unsafe.App h a => (h,a) | _ => (t,Array.of_list []) end.
Ltac2 key t := NativeRewrite.NativeRewrite.constant_of (NativeRewrite.NativeRewrite.native t).
Ltac2 head_is k t := NativeRewrite.NativeRewrite.is_const k (NativeRewrite.NativeRewrite.native t).
Ltac2 producers () :=
  [ProducerContract Copy constr:(cardinal_Im_intro) 6;
   ProducerContract Negative constr:(@NNPP) 2].
Ltac2 classify domain ev :=
  let (h,a) := head ev in
  let matches := List.filter (fun e => match e with ProducerContract _ c _ =>
    head_is (key c) h end) (producers ()) in
  match matches with
  | [] => Direct
  | [ProducerContract r _ n] =>
    need (Int.equal (Array.length a) n) "REGISTERED_PRODUCER_ARITY";
    (match r with Copy =>
      (match domain with ImageRegion=>() | _=>reject "COPY_REQUIRES_IMAGE_CONTRACT" end)
      | _=>() end); r
  | _ => reject "AMBIGUOUS_PRODUCER_CONTRACT"
  end.
Ltac2 select_root raw limit :=
  let (_,tail) := outer (Ref.ref limit) raw in
  let (h,_) := head tail in
  let k := key constr:(cardinal_ind) in
  if head_is k h then Cardinal
  else (need (Bool.neg (NativeRewrite.NativeRewrite.contains_constant k (NativeRewrite.NativeRewrite.native raw) limit))
    "REGISTRY_CARDINAL_OUTSIDE_ROOT"; Literal).
Ltac2 free ctx t lim := RegionIndex.RegionIndex.free_origins ctx t lim.
Ltac2 producer ctx domain a limit :=
  need (Int.equal (Array.length a) 5) "REGISTERED_EXISTENTIAL_ARITY";
  let arg := fun i=>encode (Ref.ref limit) (get a i) in
  let dom := arg 0 in let pred := arg 1 in let goal := arg 2 in let ev := arg 4 in
  let rt := classify domain ev in
  let actual := checked_type ctx (get a 4) limit in
  let expected := app constr:(@ex) [|dom;pred|] in
  need (NativeBridge.NativeBridge.context_conv (kernel_context ctx limit) actual expected limit)
    "REGISTERED_PRODUCER_TYPE";
  let payload := match rt with Negative =>
    let (_,es) := head ev in
    need (NativeBridge.NativeBridge.context_term_conv (kernel_context ctx limit) (get es 0) expected limit)
      "REGISTERED_NEGATIVE_PREDICATE";
    get es 1
  | _=>ev end in
  Producer rt dom pred goal ev payload (free ctx ev limit) (free ctx actual limit).
Ltac2 rec structural g :=
  let (h,a) := head g in
  if Constr.equal h constr:(@eq) then
    (need (Int.equal (Array.length a) 3) "REGISTERED_EQ_ARITY";
     if Constr.equal (get a 0) constr:(nat) then Some (app constr:(stable_nat_eq) [|get a 1;get a 2|])
     else if Constr.equal (get a 0) constr:(bool) then Some (app constr:(stable_bool_eq) [|get a 1;get a 2|])
     else None)
  else if Constr.equal h constr:(and) then
    (need (Int.equal (Array.length a) 2) "REGISTERED_AND_ARITY";
     match (structural (get a 0),structural (get a 1)) with
     | (Some x,Some y)=>Some (app constr:(stable_and) [|get a 0;get a 1;x;y|])
     | _=>None end)
  else None.
Ltac2 structural_required g :=
  match structural g with Some s=>s | None=>reject "REGISTERED_STABILITY_UNSUPPORTED" end.
Ltac2 stability ctx goal limit :=
  match structural goal with
  | Some s => (s,Structural)
  | None =>
    let (s,p) := NativeRewrite.NativeRewrite.required_stability ctx
      (NativeRewrite.NativeRewrite.native constr:(@Stable)) (NativeRewrite.NativeRewrite.native goal) limit in
    (encode (Ref.ref limit) s,ContextWitness p)
  end.
Ltac2 require_slot t :=
  match t with Preserve p=>p | Changed r=>reject r end.
End TypedContracts.
