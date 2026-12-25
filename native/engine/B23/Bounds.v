From B23 Require Import NativeUniverse.
From Coq Require Import Lists.List Arith.PeanoNat Sets.Ensembles Sets.Finite_sets.
Import ListNotations.
Section Bounds.
 Variable U : ImageType.
 Definition Sample (B : Ensemble U) (n : nat) :=
   exists l : list U, length l = n /\ NoDup l /\ (forall x, List.In x l -> In U B x).
 Definition Cover (B : Ensemble U) (n : nat) :=
   exists l : list U, length l = n /\ (forall x, In U B x -> List.In x l).

 Lemma sample (B : Ensemble U) n : cardinal U B n -> Sample B n.
 Proof.
   induction 1 as [|A n h [l [e [nd hsub]]] x fresh].
   - exists []. split; [reflexivity|]. split; [constructor|]. intros y [].
   - exists (x::l). split; [simpl; now rewrite e|]. split.
     + constructor; [intro k; exact (fresh (hsub x k))|exact nd].
     + intros y [<-|k]; [right; constructor | left; exact (hsub y k)].
 Qed.
 Lemma grow (B : Ensemble U) x n : Cover B n -> Cover (Add U B x) (S n).
 Proof.
   intros [l [e cov]]. exists (x::l). split; [simpl; now rewrite e|].
   intros y h. destruct h as [y hy|y hy].
   - right; exact (cov y hy).
   - destruct hy; left; reflexivity.
 Qed.
 Lemma cover (B : Ensemble U) n : cardinal U B n -> Cover B n.
 Proof.
   induction 1 as [|A n h c x fresh].
   - exists []. split; [reflexivity|]. intros y hy; destruct hy.
   - apply grow; exact c.
 Qed.
 Lemma restrict_cover (A B : Ensemble U) m :
   Included U A B -> Cover B m -> Cover A m.
 Proof. intros sub [l [e f]]. exists l. split; [exact e|]. intros x h; exact (f x (sub x h)). Qed.
 Lemma compare (B : Ensemble U) n m : Sample B n -> Cover B m -> n <= m.
 Proof.
   intros [l [<- [nd a]]] [r [<- b]]. apply NoDup_incl_length; [exact nd|].
   intros x h. exact (b x (a x h)).
 Qed.
End Bounds.
Print Assumptions sample.
Print Assumptions grow.
Print Assumptions cover.
Print Assumptions restrict_cover.
Print Assumptions compare.
Print Assumptions Nat.le_antisymm.
