(* Native port of B13/B15/B16 mathematical operations.
   No Raw.Image, no completed preservation theorem. *)
From Coq Require Import Sets.Image Arith.PeanoNat.
From B23 Require Import NativeUniverse Local.
From B22 Require Import NativeRewrite.
Lemma stable_nat_eq (m n:nat) : Stable (m=n).
Proof. intro nn. destruct (Nat.eq_dec m n) as [e|ne]; [exact e|exfalso;exact (nn ne)]. Qed.
Definition UnboundedCopy (V:ImageType) (Y:Ensemble V) :=
  ~~(exists B k, cardinal V B k /\ Same_set V B Y).

Section Image.
Variables U V : ImageType.
Variable f : U -> V.
Lemma unbounded_copy A n (ca:cardinal U A n) : UnboundedCopy V (Im U V A f).
Proof.
  induction ca as [|A n ca ih a fresh]; intro no.
  - apply no. exists (Empty_set V),0. split;[constructor|].
    split;[intros y []|intros y hy;destruct (Im_inv U V _ f _ hy) as [x [[] e]]].
  - apply ih. intros [B [k [cb [out into]]]].
    assert (inc:Included V B (Im U V (Add U A a) f)).
    { intros y by0. destruct (Im_inv U V _ f _ (out _ by0)) as [x [ax <-]].
      apply Im_def. now left. }
    assert (missing:~In V B (f a)).
    { intro dup. apply no. exists B,k. split;[exact cb|]. split;[exact inc|].
      intros y hy. destruct (Im_inv U V _ f _ hy) as [x [ax <-]].
      destruct ax as [x ax|x ax];[apply into;now apply Im_def|destruct ax;exact dup]. }
    apply no. exists (Add V B (f a)),(S k). split;[now constructor|].
    split.
    + intros y hy. destruct hy as [y hy|y hy];[now apply inc|].
      destruct hy. apply Im_def. right;constructor.
    + intros y hy. destruct (Im_inv U V _ f _ hy) as [x [ax <-]].
      destruct ax as [x ax|x ax];[left;apply into;now apply Im_def|].
      destruct ax. right;constructor.
Qed.

End Image.
Definition gen_refl (V:ImageType) (Y:Ensemble V) : Same_set V Y Y.
Proof. split;intros y h;exact h. Defined.
Definition gen_copy := @unbounded_copy.
Definition gen_open (V:ImageType) Y (C:Prop) (stable:Stable C)
    (e:UnboundedCopy V Y)
    (branch:forall B k, cardinal V B k -> Same_set V B Y -> C) : C :=
  stable (fun nc => e (fun w =>
     match w with ex_intro _ B w' =>
       match w' with ex_intro _ k h => nc (branch B k (proj1 h) (proj2 h)) end
     end)).
Definition gen_zero (U V:ImageType) (f:U->V) C m
    (cc:cardinal V C m) (s:Same_set V C (Im U V (Empty_set U) f)) : m=0.
Proof.
 apply (Local.zero U V f C);[|exact cc].
 intros y hy. exact (Im_inv U V _ f _ (proj1 s _ hy)).
Qed.
Definition gen_iso (U V:ImageType) (f:U->V) A x C B
    (sC:Same_set V C (Im U V (Add U A x) f))
    (sB:Same_set V B (Im U V A f)) : Same_set V C (Add V B (f x)).
Proof.
 apply (Local.add_iso U V f A x (Im U V A f) C B).
 - exact (Im_def U V A f).
 - exact (Im_inv U V A f).
 - intros a ha. apply (proj2 sC). now apply Im_def.
 - intros y hy. exact (Im_inv U V _ f _ (proj1 sC _ hy)).
 - exact (proj1 sB).
 - exact (proj2 sB).
Qed.
Definition gen_miss (U V:ImageType) (f:U->V) A x B
    (inj:injective U V f) (fresh:~In U A x)
    (sB:Same_set V B (Im U V A f)) : ~In V B (f x).
Proof. intro h. apply fresh. exact (In_Image_elim U V A f inj x (proj1 sB _ h)). Qed.

Print Assumptions Im_def.
Print Assumptions Im_inv.
Print Assumptions In_Image_elim.
Print Assumptions stable_nat_eq.
Print Assumptions gen_refl.
Print Assumptions gen_copy.
Print Assumptions gen_open.
Print Assumptions gen_zero.
Print Assumptions gen_iso.
Print Assumptions gen_miss.
Print Assumptions Local.equal_counts.
