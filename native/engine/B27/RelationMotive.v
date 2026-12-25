(* Constructive relation-preserving generalization of a Forall2 eq motive.
   The input base and successor proof are preserved, not synthesized by search. *)
From Coq Require Import Lists.List.
From B26 Require Import ListTransportParts.
Import ListNotations.
Section Motive.
Context (A:Type).
Lemma forall2_eq_refl (xs:list A) : Forall2 (@eq A) xs xs.
Proof. induction xs; constructor; auto. Qed.
Definition generalized_motive (M:list A->list A->Prop) (xs ys:list A) : Prop :=
 forall zs, Forall2 (@eq A) ys zs -> M xs zs.
Lemma generalized_recursor
 (M:list A->list A->Prop)
 (base:M [] [])
 (step:forall x y xs ys, x=y -> Forall2 (@eq A) xs ys -> M xs ys -> M (x::xs) (y::ys))
 (xs ys:list A) (r:Forall2 (@eq A) xs ys) : M xs ys.
Proof.
 assert (g : generalized_motive M xs ys).
 { refine (@Forall2_ind A A (@eq A) (generalized_motive M) _ _ xs ys r).
   - intros zs rz. exact (related_list_transport (M []) [] zs rz base).
   - intros x y l l' e h ih zs rz.
     exact (related_list_transport (M (x::l)) (y::l') zs rz
       (step x y l l' e h (ih l' (forall2_eq_refl l')))). }
 exact (g ys (forall2_eq_refl ys)).
Qed.
End Motive.
Print Assumptions forall2_eq_refl.
Print Assumptions generalized_recursor.
