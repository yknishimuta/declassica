(* SPDX-License-Identifier: MIT *)
(* Research-only constructive lemmas proved in B46-S/T.  No reference proof
   for card_Add_gen is imported or registered here. *)
From Stdlib Require Import Sets.Ensembles Sets.Finite_sets Lists.List.
Set Universe Polymorphism.

Lemma finite_members_eq_dec :
  forall (U : Type) (X : Ensemble U), Finite U X ->
    forall a b : U, Ensembles.In U X a -> Ensembles.In U X b -> a = b \/ a <> b.
Proof.
  intros U X HF.
  induction HF as [|X HX IH x Hfresh].
  - intros a b Ha. inversion Ha.
  - intros a b Ha Hb.
    destruct Ha as [a0 Ha0 | a0 Ha0]; destruct Hb as [b0 Hb0 | b0 Hb0].
    + exact (IH a0 b0 Ha0 Hb0).
    + inversion Hb0; subst b0.
      right. intro Heq. subst a0. exact (Hfresh Ha0).
    + inversion Ha0; subst a0.
      right. intro Heq. subst b0. exact (Hfresh Hb0).
    + inversion Ha0; inversion Hb0; subst. left. reflexivity.
Qed.

Lemma cardinal_implies_finite :
  forall (U : Type) (A : Ensemble U) (n : nat),
    cardinal U A n -> Finite U A.
Proof.
  intros U A n Hcard.
  induction Hcard as [|A n Hcard IH x Hfresh].
  - apply Empty_is_finite.
  - exact (Union_is_finite U A IH x Hfresh).
Qed.

Lemma relative_in_decidable :
  forall (U : Type) (A B : Ensemble U),
    Finite U A -> Finite U B -> Included U A B ->
    forall x : U, Ensembles.In U B x -> Ensembles.In U A x \/ ~ Ensembles.In U A x.
Proof.
  intros U A B HA.
  revert B.
  induction HA as [|A HA IH a Hfresh]; intros B HB Hinc x Hx.
  - right. intro Hempty. inversion Hempty.
  - assert (HincA : Included U A B).
    { intros y Hy. apply Hinc. left. exact Hy. }
    assert (HaB : Ensembles.In U B a).
    { apply Hinc. right. constructor. }
    destruct (finite_members_eq_dec U B HB x a Hx HaB) as [Heq | Hneq].
    + left. subst x. right. constructor.
    + destruct (IH B HB HincA x Hx) as [Hax | Hnax].
      * left. left. exact Hax.
      * right. intro HAdd.
        destruct HAdd as [y Hy | y Hy].
        -- exact (Hnax Hy).
        -- inversion Hy; subst. exact (Hneq eq_refl).
Qed.

Lemma cardinal_relative_in_decidable :
  forall (U : Type) (A B : Ensemble U) (n m : nat),
    cardinal U A n -> cardinal U B m -> Included U A B ->
    forall x : U, Ensembles.In U B x -> Ensembles.In U A x \/ ~ Ensembles.In U A x.
Proof.
  intros U A B n m HA HB Hinc x Hx.
  apply (relative_in_decidable U A B
    (cardinal_implies_finite U A n HA)
    (cardinal_implies_finite U B m HB) Hinc x Hx).
Qed.

Lemma cardinal_list_relation :
  forall (U : Type) (A : Ensemble U) (n : nat),
    cardinal U A n ->
    exists l : list U,
      NoDup l /\ length l = n /\
      (forall y : U, Ensembles.In U A y <-> List.In y l).
Proof.
  intros U A n HC.
  induction HC as [|A n HC [l [Hnd [Hlen Hmembers]]] x Hfresh].
  - exists nil. split.
    + constructor.
    + split.
      * reflexivity.
      * intros y; split; intro H; inversion H.
  - exists (x :: l). split.
    + constructor.
      * intro Hxl. apply Hfresh. apply (proj2 (Hmembers x)). exact Hxl.
      * exact Hnd.
    + split.
      * simpl. now rewrite Hlen.
      * intros y; split; intro Hy.
        -- destruct Hy as [z Hz | z Hz].
           ++ right. apply (proj1 (Hmembers z)). exact Hz.
           ++ left. inversion Hz. reflexivity.
        -- destruct Hy as [Hxy | Hyl].
           ++ right. subst y. constructor.
           ++ left. apply (proj2 (Hmembers y)). exact Hyl.
Qed.

Lemma cardinal_inclusion_bound :
  forall (U : Type) (A B : Ensemble U) (n m : nat),
    cardinal U A n -> cardinal U B m -> Included U A B -> n <= m.
Proof.
  intros U A B n m HA HB Hinc.
  destruct (cardinal_list_relation U A n HA) as [la [Hnda [Hla Hma]]].
  destruct (cardinal_list_relation U B m HB) as [lb [Hndb [Hlb Hmb]]].
  rewrite <- Hla, <- Hlb.
  apply NoDup_incl_length; [exact Hnda |].
  unfold List.incl. intros y Hy.
  apply (proj1 (Hmb y)). apply Hinc.
  apply (proj2 (Hma y)). exact Hy.
Qed.

Lemma cardinal_list_cover_bound :
  forall (U : Type) (B : Ensemble U) (m : nat) (cover : list U),
    cardinal U B m ->
    (forall y : U, Ensembles.In U B y -> List.In y cover) ->
    m <= length cover.
Proof.
  intros U B m cover HB Hcover.
  destruct (cardinal_list_relation U B m HB) as [lb [Hnd [Hlen Hmembers]]].
  rewrite <- Hlen.
  apply NoDup_incl_length; [exact Hnd |].
  unfold List.incl. intros y Hy.
  apply Hcover. apply (proj2 (Hmembers y)). exact Hy.
Qed.

(* Constructor-level premises; these do not encode a cardinality conclusion. *)
Lemma included_add : forall (U : Type) (A : Ensemble U) (x : U),
  Included U A (Ensembles.Add U A x).
Proof. intros U A x y Hy. left. exact Hy. Qed.

Lemma in_add_self : forall (U : Type) (A : Ensemble U) (x : U),
  Ensembles.In U (Ensembles.Add U A x) x.
Proof. intros U A x. right. constructor. Qed.

(* Membership transport for a list covering an added element.  This lemma
   carries no cardinality conclusion and does not require NoDup of the cover. *)
Lemma add_cover_from_relation :
  forall (U : Type) (A : Ensemble U) (x : U) (l : list U),
    (forall y : U, Ensembles.In U A y <-> List.In y l) ->
    forall y : U, Ensembles.In U (Ensembles.Add U A x) y ->
      List.In y (x :: l).
Proof.
  intros U A x l Hmembers y Hy.
  destruct Hy as [z Hz | z Hz].
  - right. exact (proj1 (Hmembers z) Hz).
  - left. inversion Hz. reflexivity.
Qed.

Print Assumptions finite_members_eq_dec.
Print Assumptions cardinal_implies_finite.
Print Assumptions relative_in_decidable.
Print Assumptions cardinal_relative_in_decidable.
Print Assumptions cardinal_list_relation.
Print Assumptions cardinal_inclusion_bound.
Print Assumptions cardinal_list_cover_bound.
Print Assumptions included_add.
Print Assumptions in_add_self.
Print Assumptions add_cover_from_relation.
