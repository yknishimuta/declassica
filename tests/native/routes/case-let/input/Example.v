(* SPDX-License-Identifier: MIT *)
(* Artificial dependent-case and proof-let regression. *)
From Coq Require Import Sets.Ensembles.
Definition mixed_forward : forall
 (P:nat -> Ensemble nat -> Prop) (X Y:Ensemble nat) (R S0:nat -> Prop)
 (base:P 0 Y) (stable:forall k, (~~(P (S k) Y) -> P (S k) Y))
 (move:forall k E F, Same_set nat E F -> P (S k) E -> P (S k) F)
 (d1:forall k, P k Y -> ~~(exists a, R a))
 (d2:forall k, P k Y -> ~~(exists b, S0 b))
 (consume:forall k, P k Y -> forall a, R a -> forall b, S0 b -> P (S k) X)
 (h h2:Same_set nat X Y), forall n (e : n = n), P n Y.
Proof.
 intros P X Y R S0 base stable move d1 d2 consume h h2.
 intros n e.
 exact (match e in (_ = j) return P j Y with
 | eq_refl => nat_ind (fun n=>P n Y) base (fun k ih =>
 let st := stable k in let mv := move k in
 let obtained : P (S k) Y :=
 @ex_ind nat R (P (S k) Y) (fun a pa=>
   @ex_ind nat S0 (P (S k) Y) (fun b pb=>
    @eq_ind (Ensemble nat) X (P (S k)) (consume k ih a pa b pb) Y
      (Extensionality_Ensembles nat X Y h)) (NNPP _ (d2 k ih)))
 (NNPP _ (d1 k ih)) in obtained) n
 end).
Qed.
