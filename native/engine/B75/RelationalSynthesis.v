(* SPDX-License-Identifier: MIT *)
(* Research generator: compose typed cardinal representations, not a target proof. *)
From Stdlib Require Import Sets.Ensembles Sets.Finite_sets Lists.List.
From B31 Require Import ConstructiveLemmas.
From B75 Require Import ListComparison.

Ltac b75_cardinal_representation evidence :=
  let evidence_type := type of evidence in
  lazymatch evidence_type with
  | cardinal ?carrier ?set ?index =>
      constr:(@cardinal_list_relation carrier set index evidence)
  end.

Ltac b75_relational_synthesize :=
  lazymatch goal with
  | [ first : cardinal ?carrier ?left ?left_index,
      second : cardinal ?carrier ?right ?right_index,
      equal_sets : ?left = ?right |- ?left_index = ?right_index ] =>
      let first_representation := b75_cardinal_representation first in
      let second_representation := b75_cardinal_representation second in
      let left_list := fresh "b75_left_list" in
      let right_list := fresh "b75_right_list" in
      let left_nodup := fresh "b75_left_nodup" in
      let right_nodup := fresh "b75_right_nodup" in
      let left_length := fresh "b75_left_length" in
      let right_length := fresh "b75_right_length" in
      let left_members := fresh "b75_left_members" in
      let right_members := fresh "b75_right_members" in
      let member := fresh "b75_member" in
      let membership := fresh "b75_membership" in
      destruct first_representation as
        [left_list [left_nodup [left_length left_members]]];
      destruct second_representation as
        [right_list [right_nodup [right_length right_members]]];
      rewrite <- left_length;
      rewrite <- right_length;
      apply (membership_equivalence_length carrier left_list right_list
        left_nodup right_nodup);
      intro member;
      split; intro membership;
      [ apply (proj1 (right_members member));
        rewrite <- equal_sets;
        apply (proj2 (left_members member)); exact membership
      | apply (proj1 (left_members member));
        rewrite equal_sets;
        apply (proj2 (right_members member)); exact membership ]
  end.
