From B23 Require Import NativeUniverse.
From Coq Require Import Sets.Ensembles Sets.Finite_sets Arith.PeanoNat.
From B23 Require Import Bounds MapBounds.
Section LocalRepair.
Variables (U V:ImageType) (f:U->V).
Definition Back (X:Ensemble U) (Y:Ensemble V) :=
  forall y, In V Y y -> exists x, In U X x /\ f x = y.
Definition Fwd (X:Ensemble U) (Y:Ensemble V) :=
  forall x, In U X x -> In V Y (f x).
Lemma zero Y (pull:Back (Empty_set U) Y) m (c:cardinal V Y m) : m=0.
Proof.
  apply Nat.le_antisymm;[|apply Nat.le_0_l].
  exact (compare V Y m 0 (sample V Y m c)
    (cover_map U V _ Y f 0 pull (cover U _ _ (card_empty U)))).
Qed.
Lemma add_iso A x Y Z B
  (p:Fwd A Y) (q:Back A Y) (r:Fwd (Add U A x) Z) (s:Back (Add U A x) Z)
  (out:Included V B Y) (into:Included V Y B) :
  Same_set V Z (Add V B (f x)).
Proof.
  split.
  - intros y hy. destruct (s y hy) as [a [h <-]].
    destruct h as [a h|a h].
    + left. apply into. exact (p a h).
    + destruct h. right. constructor.
  - intros y hy. destruct hy as [y h|y h].
    + destruct (q _ (out _ h)) as [a [ax <-]]. apply r. now left.
    + destruct h. apply r. right;constructor.
Qed.
Lemma recover A Y B n k (ca:cardinal U A n) (cb:cardinal V B k)
  (inj:forall x y, f x = f y -> x = y) (p:Fwd A Y)
  (into:Included V Y B) (le:k<=n) : k=n.
Proof.
  apply Nat.le_antisymm;[exact le|].
  apply (compare V B);[|exact (cover V _ _ cb)].
  exact (sample_map U V A B f n (fun x h => into _ (p x h)) inj (sample U _ _ ca)).
Qed.
End LocalRepair.
Lemma at_most (V:ImageType) Z B b k m (same:Same_set V Z (Add V B b))
 (cb:cardinal V B k) (cz:cardinal V Z m) : m<= S k.
Proof.
  exact (compare V Z m _ (sample V _ _ cz)
    (restrict_cover V _ _ _ (proj1 same) (grow V _ b _ (cover V _ _ cb)))).
Qed.
Lemma equal_counts (V:ImageType) Z W m n (s:Same_set V Z W)
 (cz:cardinal V Z m) (cw:cardinal V W n) : m=n.
Proof.
  apply Nat.le_antisymm.
  - exact (compare V Z m _ (sample V _ _ cz) (restrict_cover V _ _ _ (proj1 s) (cover V _ _ cw))).
  - exact (compare V W n _ (sample V _ _ cw) (restrict_cover V _ _ _ (proj2 s) (cover V _ _ cz))).
Qed.
Print Assumptions zero.
Print Assumptions add_iso.
Print Assumptions recover.
Print Assumptions at_most.
Print Assumptions equal_counts.
