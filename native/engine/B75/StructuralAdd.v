(* SPDX-License-Identifier: MIT *)
(* Retain the outer induction and reconstruct only a matched add/add branch. *)
From Stdlib Require Import Sets.Ensembles Sets.Finite_sets.
From B75 Require Import RelationalSynthesis.

Ltac b75_structural_add_branch first unused_left second unused_right :=
  let left_type := type of first in
  let right_type := type of second in
  lazymatch left_type with
  | cardinal ?carrier ?left ?left_index =>
      lazymatch right_type with
      | cardinal carrier ?right ?right_index =>
          lazymatch type of unused_left with
          | ~ Ensembles.In carrier left ?left_element =>
              lazymatch type of unused_right with
              | ~ Ensembles.In carrier right ?right_element =>
                  let left_full := fresh "b75_left_full" in
                  let right_full := fresh "b75_right_full" in
                  pose proof (@card_add carrier left left_index first
                    left_element unused_left) as left_full;
                  pose proof (@card_add carrier right right_index second
                    right_element unused_right) as right_full;
                  b75_relational_synthesize
              end
          end
      end
  end.
