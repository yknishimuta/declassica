(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Sets.Ensembles Sets.Finite_sets Lists.List.
From B31 Require Import ConstructiveLemmaSearch.

Goal True.
  ltac2:(ConstructiveLemmaSearch.ConstructiveLemmaSearch.check_registry 4096).
  exact I.
Qed.

(* The tactic receives only the statement and the stated local hypotheses. *)
Lemma generated_relative_membership :
  forall (U : Type) (A : Ensemble U) (x : U) (n m : nat),
    cardinal U A n -> cardinal U (Ensembles.Add U A x) m ->
    Ensembles.In U A x \/ ~ Ensembles.In U A x.
Proof.
  intros U A x n m HA HB.
  declassica_constructive_premises.
Qed.

Lemma generated_inclusion_bound :
  forall (U : Type) (A B : Ensemble U) (n m : nat),
    cardinal U A n -> cardinal U B m -> Included U A B -> n <= m.
Proof.
  intros U A B n m HA HB Hinc.
  declassica_constructive_premises.
Qed.

Lemma generated_finiteness :
  forall (U : Type) (A : Ensemble U) (n : nat),
    cardinal U A n -> Finite U A.
Proof.
  intros U A n HA.
  declassica_constructive_premises.
Qed.

Lemma generated_cover_bound :
  forall (U : Type) (B : Ensemble U) (m : nat) (cover : list U),
    cardinal U B m ->
    (forall y : U, Ensembles.In U B y -> List.In y cover) ->
    m <= List.length cover.
Proof.
  intros U B m cover HB Hcover.
  declassica_constructive_premises.
Qed.

Print Assumptions generated_relative_membership.
Print Assumptions generated_inclusion_bound.
Print Assumptions generated_finiteness.
Print Assumptions generated_cover_bound.
Print generated_relative_membership.
Print generated_inclusion_bound.
Print generated_finiteness.
Print generated_cover_bound.

(* The search must not fabricate membership in a finite super-set. *)
Goal forall (U : Type) (A : Ensemble U) (x : U) (n : nat),
  cardinal U A n -> Ensembles.In U A x \/ ~ Ensembles.In U A x.
  intros U A x n HA.
  Fail declassica_constructive_premises.
Abort.
