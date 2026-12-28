(* SPDX-License-Identifier: MIT *)
(* Compare two finite representations without inspecting their carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
Set Universe Polymorphism.

Lemma membership_equivalence_length :
  forall (U : Type) (left right : list U),
    NoDup left -> NoDup right ->
    (forall y : U, List.In y left <-> List.In y right) ->
    length left = length right.
Proof.
  intros U left right no_left no_right members.
  apply Nat.le_antisymm.
  - apply NoDup_incl_length; [exact no_left |].
    unfold List.incl. intros y member.
    apply (proj1 (members y)). exact member.
  - apply NoDup_incl_length; [exact no_right |].
    unfold List.incl. intros y member.
    apply (proj2 (members y)). exact member.
Qed.
Print Assumptions membership_equivalence_length.
