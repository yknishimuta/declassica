(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Sets.Image.
Lemma subject : forall (f : nat -> nat) (inj : injective nat nat f)
  (bridge:forall (X:Ensemble nat) (Y:Ensemble nat), Same_set nat Y (Im nat nat X f) -> Y = Im nat nat X f)
  (dep : forall (B:Ensemble nat) j, cardinal nat B j -> forall k, cardinal nat (Im nat nat B f) k ->
     exists p, cardinal nat (Im nat nat B f) p), forall (A:Ensemble nat) (n:nat), cardinal nat A n ->
  forall m, cardinal nat (Im nat nat A f) m -> m=n.
Proof.
  intros f inj bridge dep A n c.
  refine (cardinal_ind nat (fun X j => forall m, cardinal nat (Im nat nat X f) m -> m=j) _ _ A n c).
  - exact (@eq_ind_r (Ensemble nat) (Empty_set nat)
    (fun e => forall m, cardinal nat e m -> m=O)
    (fun m cm => cardinal_unicity nat _ m cm O (card_empty nat))
    (Im nat nat (Empty_set nat) f) (image_empty nat nat f)).
  - intros B j cj ih x fr m.
    refine (@eq_ind_r (Ensemble nat) (Add nat (Im nat nat B f) (f x))
     (fun e => cardinal nat e m -> m=S j) _
     (Im nat nat (Add nat B x) f) (Im_add nat nat B x f)).
    intro cm.
    refine (@ex_ind nat (fun k=>cardinal nat (Im nat nat B f) k) (m=S j) _
      (cardinal_Im_intro nat nat B f j cj)).
    intros ignored ignored_proof.
    refine (@ex_ind nat (fun k=>cardinal nat (Im nat nat B f) k) (m=S j) _
      (dep B j cj ignored ignored_proof)).
    intros k ck.
    exact (cardinal_unicity nat _ m cm (S j)
      (card_add nat _ j (@eq_ind nat k (fun i=>cardinal nat (Im nat nat B f) i) ck j (ih k ck)) (f x)
        (fun h => fr (In_Image_elim nat nat B f inj x h)))).
Qed.
