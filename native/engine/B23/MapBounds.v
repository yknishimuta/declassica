From B23 Require Import NativeUniverse.
From Coq Require Import Lists.List Arith.PeanoNat Sets.Ensembles Lia.
From B23 Require Import Bounds.
Import ListNotations.
Section Maps.
 Variables U V : ImageType.
 Variables (A : Ensemble U) (B : Ensemble V) (f : U -> V).

 Lemma cover_map n :
   (forall y, In V B y -> exists x, In U A x /\ f x = y) ->
   Cover U A n -> Cover V B n.
 Proof.
   intros back [l [<- h]]. exists (map f l). split; [apply length_map|].
   intros y b. refine (proj2 (in_map_iff f l y) _).
   destruct (back y b) as [x [a e]].
   exists x. split; [exact e|exact (h x a)].
 Qed.

 Lemma distinct l : (forall x y, f x = f y -> x = y) ->
    NoDup l -> NoDup (map f l).
 Proof.
   intros inj h. induction h as [|x l fresh nd ih]; simpl; constructor; [|exact ih].
   intros k. apply in_map_iff in k as [y [e hy]]. apply inj in e. now subst.
 Qed.
 Lemma sample_map n :
   (forall x, In U A x -> In V B (f x)) ->
   (forall x y, f x = f y -> x = y) -> Sample U A n -> Sample V B n.
 Proof.
   intros forward inj [l [<- [nd a]]]. exists (map f l). split; [apply length_map|].
   split; [exact (distinct l inj nd)|]. intros y k.
   apply in_map_iff in k as [x [<- h]]. exact (forward x (a x h)).
 Qed.

 (* The disjunction is supplied by membership, not equality decision. *)
 Lemma finite_cases (P Q : U -> Prop) l :
   (forall x, List.In x l -> P x \/ Q x) ->
   (exists x, List.In x l /\ P x) \/ (forall x, List.In x l -> Q x).
 Proof.
   induction l as [|x l ih]; intro h.
   - right; intros y [].
   - destruct (h x (or_introl eq_refl)) as [p|q].
     + left; exists x; split; [now left|exact p].
     + destruct (ih (fun y hy => h y (or_intror hy))) as [[y [hy py]]|allq].
       * left; exists y; split; [now right|exact py].
       * right; intros y [<-|hy]; [exact q|exact (allq y hy)].
 Qed.

 Lemma collision_list l : NoDup l -> forall r,
   (forall x, List.In x l -> List.In (f x) r) ->
   length r < length l -> exists x y, f x = f y /\ x <> y.
 Proof.
   induction 1 as [|x l fresh nd ih]; intros r sub lt.
   - simpl in lt; lia.
   - destruct (in_split _ _ (sub x (or_introl eq_refl))) as [u [v ->]].
     assert (cases : forall y, List.In y l -> f x = f y \/ List.In (f y) (u++v)).
     { intros y hy. specialize (sub y (or_intror hy)).
       apply in_app_iff in sub as [h|[e|h]].
       - right; apply in_app_iff; now left.
       - now left.
       - right; apply in_app_iff; now right. }
     destruct (finite_cases _ _ _ cases) as [[y [hy e]]|rest].
     + exists x,y. split; [exact e|intros ->; contradiction].
     + apply (ih _ rest). rewrite length_app in *. simpl in lt. lia.
 Qed.
 Lemma collision n m :
   (forall x, In U A x -> In V B (f x)) ->
   Sample U A n -> Cover V B m -> m < n ->
   exists x y, f x = f y /\ x <> y.
 Proof.
   intros forward [l [<- [nd s]]] [r [<- c]] lt.
   exact (collision_list l nd r (fun x h => c _ (forward x (s x h))) lt).
 Qed.
End Maps.
Print Assumptions cover_map.
Print Assumptions distinct.
Print Assumptions sample_map.
Print Assumptions finite_cases.
Print Assumptions collision_list.
Print Assumptions collision.
