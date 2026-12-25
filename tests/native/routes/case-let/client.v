From Coq Require Import Sets.Ensembles.
From B36CaseLet Require Import Consumer.
Definition client : forall
 (P:nat -> Ensemble nat -> Prop) (X Y:Ensemble nat) (R S0:nat -> Prop)
 (base:P 0 Y) (stable:forall k, (~~(P (S k) Y) -> P (S k) Y))
 (move:forall k E F, Same_set nat E F -> P (S k) E -> P (S k) F)
 (d1:forall k, P k Y -> ~~(exists a, R a))
 (d2:forall k, P k Y -> ~~(exists b, S0 b))
 (consume:forall k, P k Y -> forall a, R a -> forall b, S0 b -> P (S k) X)
 (h h2:Same_set nat X Y), forall n (e : n = n), P n Y.
Proof. exact follower. Qed.
Print Assumptions client.
