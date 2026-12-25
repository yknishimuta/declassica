(* Stronger heterogeneous induction fixture: carrier, index, IH, actual
   cardinal evidence and the second existential predicate depend on the
   first existential witness and proof. *)
From Coq Require Import Sets.Ensembles Sets.Finite_sets Logic.Classical_Prop.
From B22 Require Import NativeRewrite.
Definition mixed_cardinal
 (P:Ensemble nat -> nat -> Ensemble nat -> Prop) (X Y:Ensemble nat)
 (R:Ensemble nat -> nat -> nat -> Prop)
 (T:forall B j a, R B j a -> nat -> Prop)
 (base:P (Empty_set nat) 0 Y)
 (stable:forall B j x, Stable (P (Add nat B x) (S j) Y))
 (move:forall B j x E F, Same_set nat E F ->
       P (Add nat B x) (S j) E -> P (Add nat B x) (S j) F)
 (d1:forall B j, cardinal nat B j -> P B j Y -> forall x, ~ In nat B x -> ~~(exists a,R B j a))
 (d2:forall B j, cardinal nat B j -> P B j Y -> forall x, ~ In nat B x ->
       forall a (pa:R B j a), ~~(exists b,T B j a pa b))
 (consume:forall B j, cardinal nat B j -> P B j Y -> forall x, ~ In nat B x ->
       forall a (pa:R B j a) b, T B j a pa b -> P (Add nat B x) (S j) X)
 (h:Same_set nat Y X) :
 forall A n, cardinal nat A n -> P A n Y.
Proof.
 exact (cardinal_ind nat (fun B j=>P B j Y) base
 (fun B j cj ih x fr =>
 let st:=stable B j x in let mv:=move B j x in
 @ex_ind nat (R B j) (P (Add nat B x) (S j) Y)
  (fun a pa=>
   let e:=eq_sym (Extensionality_Ensembles nat Y X h) in
   @ex_ind nat (T B j a pa) (P (Add nat B x) (S j) Y)
    (fun b pb=>
      @eq_ind (Ensemble nat) X (P (Add nat B x) (S j))
        (consume B j cj ih x fr a pa b pb) Y e)
    (NNPP _ (d2 B j cj ih x fr a pa)))
  (NNPP _ (d1 B j cj ih x fr)))).
Qed.
