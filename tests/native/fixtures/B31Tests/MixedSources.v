(* Artificial development fixtures. Native nat_ind with actual IH use. *)
From Coq Require Import Sets.Ensembles Logic.Classical_Prop.
From B22 Require Import NativeRewrite.
Definition mixed_forward
 (P:nat -> Ensemble nat -> Prop) (X Y:Ensemble nat) (R S0:nat -> Prop)
 (base:P 0 Y) (stable:forall k, Stable (P (S k) Y))
 (move:forall k E F, Same_set nat E F -> P (S k) E -> P (S k) F)
 (d1:forall k, P k Y -> ~~(exists a, R a))
 (d2:forall k, P k Y -> ~~(exists b, S0 b))
 (consume:forall k, P k Y -> forall a, R a -> forall b, S0 b -> P (S k) X)
 (h h2:Same_set nat X Y) : forall n, P n Y.
Proof.
 exact (nat_ind (fun n=>P n Y) base (fun k ih =>
 let st := stable k in let mv := move k in
 @ex_ind nat R (P (S k) Y) (fun a pa=>
   @ex_ind nat S0 (P (S k) Y) (fun b pb=>
    @eq_ind (Ensemble nat) X (P (S k)) (consume k ih a pa b pb) Y
      (Extensionality_Ensembles nat X Y h)) (NNPP _ (d2 k ih)))
 (NNPP _ (d1 k ih)))).
Qed.
(* Same public type, different same-type local evidence origin. *)
Definition mixed_swap_source
 (P:nat -> Ensemble nat -> Prop) (X Y:Ensemble nat) (R S0:nat -> Prop)
 (base:P 0 Y) (stable:forall k, Stable (P (S k) Y))
 (move:forall k E F, Same_set nat E F -> P (S k) E -> P (S k) F)
 (d1:forall k, P k Y -> ~~(exists a, R a))
 (d2:forall k, P k Y -> ~~(exists b, S0 b))
 (consume:forall k, P k Y -> forall a, R a -> forall b, S0 b -> P (S k) X)
 (h h2:Same_set nat X Y) : forall n, P n Y.
Proof.
 exact (nat_ind (fun n=>P n Y) base (fun k ih =>
 let st := stable k in let mv := move k in
 @ex_ind nat R (P (S k) Y) (fun a pa=>
   @ex_ind nat S0 (P (S k) Y) (fun b pb=>
    @eq_ind (Ensemble nat) X (P (S k)) (consume k ih a pa b pb) Y
      (Extensionality_Ensembles nat X Y h2)) (NNPP _ (d2 k ih)))
 (NNPP _ (d1 k ih)))).
Qed.
Definition mixed_reverse
 (P:nat -> Ensemble nat -> Prop) (X Y:Ensemble nat) (R S0:nat -> Prop)
 (base:P 0 Y) (stable:forall k, Stable (P (S k) X))
 (move:forall k E F, Same_set nat E F -> P (S k) E -> P (S k) F)
 (d1:forall k, P k Y -> exists a, R a)
 (d2:forall k, P k Y -> forall a, R a -> ~~(exists b, S0 b))
 (consume:forall k, P k Y -> forall a, R a -> forall b, S0 b -> P (S k) X)
 (h:Same_set nat Y X) : forall n, P n Y.
Proof.
 exact (nat_ind (fun n=>P n Y) base (fun k ih=>
  let st := stable k in let mv := move k in
  let e := Extensionality_Ensembles nat Y X h in
  @eq_ind_r (Ensemble nat) X (P (S k))
    (@ex_ind nat R (P (S k) X) (fun a pa=>
       @ex_ind nat S0 (P (S k) X) (fun b pb=> consume k ih a pa b pb)
          (NNPP _ (d2 k ih a pa))) (d1 k ih))
    Y e)).
Qed.
Definition mixed_missing
 (P:nat -> Ensemble nat -> Prop) (X Y:Ensemble nat) (R S0:nat -> Prop)
 (base:P 0 Y) (stable:forall k, Stable (P (S k) Y))
 (move:forall k E F, Same_set nat E F -> P (S k) E -> P (S k) F)
 (d1:forall k, P k Y -> ~~(exists a, R a))
 (d2:forall k, P k Y -> ~~(exists b, S0 b))
 (consume:forall k, P k Y -> forall a, R a -> forall b, S0 b -> P (S k) X)
 (h:Same_set nat X Y) : forall n, P n Y.
Proof.
 exact (nat_ind (fun n=>P n Y) base (fun k ih =>
 let mv := move k in
 @ex_ind nat R (P (S k) Y) (fun a pa=>
   @ex_ind nat S0 (P (S k) Y) (fun b pb=>
    @eq_ind (Ensemble nat) X (P (S k)) (consume k ih a pa b pb) Y
      (Extensionality_Ensembles nat X Y h)) (NNPP _ (d2 k ih)))
 (NNPP _ (d1 k ih)))).
Qed.
Definition mixed_ambiguous
 (P:nat -> Ensemble nat -> Prop) (X Y:Ensemble nat) (R S0:nat -> Prop)
 (base:P 0 Y) (stable:forall k, Stable (P (S k) Y))
 (move:forall k E F, Same_set nat E F -> P (S k) E -> P (S k) F)
 (d1:forall k, P k Y -> ~~(exists a, R a))
 (d2:forall k, P k Y -> ~~(exists b, S0 b))
 (consume:forall k, P k Y -> forall a, R a -> forall b, S0 b -> P (S k) X)
 (h:Same_set nat X Y) : forall n, P n Y.
Proof.
 exact (nat_ind (fun n=>P n Y) base (fun k ih =>
 let st := stable k in let mv := move k in let mv2 := move k in
 @ex_ind nat R (P (S k) Y) (fun a pa=>
   @ex_ind nat S0 (P (S k) Y) (fun b pb=>
    @eq_ind (Ensemble nat) X (P (S k)) (consume k ih a pa b pb) Y
      (Extensionality_Ensembles nat X Y h)) (NNPP _ (d2 k ih)))
 (NNPP _ (d1 k ih)))).
Qed.
