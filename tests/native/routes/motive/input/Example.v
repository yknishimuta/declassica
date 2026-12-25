(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Lists.List.
Import ListNotations.
Lemma subject : forall
 (check : list bool -> bool)
 (P : bool -> bool -> list bool -> list bool -> bool -> Prop)
 (base : check [] = true)
 (d : forall x y xs ys, x=y -> Forall2 (@eq bool) xs ys ->
  ~~(exists w, P x y xs ys w))
 (use other : forall x y xs ys, (check xs=true /\ check ys=true) ->
 forall w, P x y xs ys w -> (check (x::xs)=true /\ check (y::ys)=true)),
 forall xs ys, Forall2 (@eq bool) xs ys -> check xs=true /\ check ys=true.
Proof.
 intros check P base d use other xs ys r.
 refine (@Forall2_ind bool bool (@eq bool) (fun l l' => check l=true /\ check l'=true) (conj base base) _ xs ys r).
 intros x y l l' e h ih.
 refine (@ex_ind bool (P x y l l') (check (x::l)=true /\ check (y::l')=true) _ (@NNPP _ (d x y l l' e h))).
 intros w hp. exact (use x y l l' ih w hp).
Qed.
