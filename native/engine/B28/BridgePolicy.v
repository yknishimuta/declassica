(* Explicit native equality contracts, now in either direction. The original
   public type must supply exactly one matching binder. No implicit axiom. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr List Int.
From B21 Require Import NativeIR.
From B22 Require Import NativeBridge.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions.
From B26 Require Import CopyTransport.
Import NativeIR.NativeIR NativeBridge.NativeBridge NativeExact.NativeExact NativeRegions.NativeRegions.
Module BridgePolicy.
Ltac2 Type orientation := [ ToLiteral | FromLiteral ].
Ltac2 Type bridge := [ Bridge (constr,orientation) ].
Ltac2 inverse_type u v f :=
 let y := image (lift 2 u) (lift 2 v) (rel 2) (lift 2 f) in
 prod (ens u) (prod (ens (lift 1 v))
   (prod (subseteq (lift 2 v) (rel 1) y)
     (app constr:(@eq) [|ens (lift 3 v);lift 1 y;rel 2|]))).
Ltac2 candidates ctx u v f limit :=
 let forward := CopyTransport.CopyTransport.bridge_type u v f in
 let reverse := inverse_type u v f in
 let rec scan i xs := match xs with
 | []=>[]
 | _::tl=>
   let c := rel i in let ty := context_type ctx c limit in
   let tail := scan (Int.add i 1) tl in
   let tail := if context_conv ctx ty reverse limit then Bridge c FromLiteral::tail else tail in
   if context_conv ctx ty forward limit then Bridge c ToLiteral::tail else tail
 end in scan 1 ctx.
Ltac2 lookup ctx u v f limit :=
 match candidates ctx u v f limit with
 | [Bridge c d]=>log (match d with ToLiteral=>"BRIDGE_DIRECTION_FORWARD" | FromLiteral=>"BRIDGE_DIRECTION_REVERSE" end);Bridge c d
 | []=>reject "COPY_TRANSPORT_CONTRACT_MISSING"
 | _=>reject "COPY_TRANSPORT_CONTRACT_AMBIGUOUS"
 end.
Ltac2 restore policy u v f td w :=
 match policy with Bridge b d=>
 match d with
 | ToLiteral=>CopyTransport.CopyTransport.restored b u v f td w
 | FromLiteral=>
   match w with Witness _ _ _ _ car k cardpf samepf=>
    need (Int.lt 0 car) "COPY_TRANSPORT_NOT_COPY";
    let vd := lift td v in let y := level td car in let idx := level td k in
    let im := image (lift td u) vd (level td 1) (lift td f) in
    let e := app (lift td b) [|level td 1;y;level td samepf|] in
    let flip := app constr:(@eq_sym) [|ens vd;im;y;e|] in
    app constr:(@eq_ind) [|ens vd;y;lam (ens vd) (card (lift 1 vd) (rel 1) (lift 1 idx));level td cardpf;im;flip|]
   end
 end end.
End BridgePolicy.
