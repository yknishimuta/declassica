(* SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
   SPDX-License-Identifier: MIT *)

(** Downstream-use experiment for Declassicalizer's generated Topology library.
    Compile this identical file in two isolated load-path environments:
    (A) original pinned Topology, (B) generated Topology.
    This client does not invoke Declassicalizer or any classical principle. *)
From Stdlib Require Import Arith.PeanoNat.
From ZornsLemma Require Import
  EnsemblesImplicit
  FunctionPropertiesEns
  Cardinals.CardinalsEns
  Cardinals.Diagonalization.

Definition positive_nats : Ensemble nat :=
  fun n => exists k : nat, n = S k.

Definition positive_subsets : Ensemble (Ensemble nat) :=
  fun V => @Included nat V positive_nats.

(** 1. Reindex an alleged enumeration by the positive natural numbers. *)
Theorem positive_subsets_not_enumerable (f : nat -> Ensemble nat) :
  ~ (forall V : Ensemble nat,
       @Included nat V positive_nats -> exists n : nat, f n = V).
Proof.
  intro H.
  apply (@Diagonalization.cantor_diag2_ens nat positive_nats
           (fun k : nat => f (Nat.pred k))).
  intros V HV.
  change (@Included nat V positive_nats) in HV.
  destruct (H V HV) as [n Hn].
  exists (S n).
  split.
  - change (exists k : nat, S n = S k).
    exists n. reflexivity.
  - change (V = f n).
    symmetry. exact Hn.
Qed.

(** 2. The new theorem itself is a reusable downstream lemma. *)
Theorem no_lossless_powerset_codec
    (encode : Ensemble nat -> nat)
    (decode : nat -> Ensemble nat) :
  ~ (forall V : Ensemble nat,
       @Included nat V positive_nats -> decode (encode V) = V).
Proof.
  intro H.
  apply (positive_subsets_not_enumerable decode).
  intros V HV.
  exists (encode V).
  exact (H V HV).
Qed.

(** 3. Use the other transformed theorem, with the original direction
    of eq_cardinal_ens in the definition of lt_cardinal_ens. *)
Theorem no_bijection_from_positive_subsets :
  ~ (exists f : Ensemble nat -> nat,
       @FunctionPropertiesEns.range (Ensemble nat) nat
         f positive_subsets positive_nats /\
       @FunctionPropertiesEns.bijective_ens (Ensemble nat) nat
         f positive_subsets positive_nats).
Proof.
  intros [f [Hr Hb]].
  pose proof (@Diagonalization.cardinals_unbounded_ens nat positive_nats)
    as Hcard.
  destruct Hcard as [_ Hneq].
  apply Hneq.
  right.
  exists f.
  split; assumption.
Qed.

(** The following audits must be compared across the two environments. *)
Print Assumptions positive_subsets_not_enumerable.
Print Assumptions no_lossless_powerset_codec.
Print Assumptions no_bijection_from_positive_subsets.
