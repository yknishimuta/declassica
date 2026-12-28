(* SPDX-License-Identifier: MIT *)
(* A type-directed local branch solver with no declaration-name dispatch. *)
From Stdlib Require Import Sets.Ensembles Sets.Finite_sets.
From B75 Require Import StructuralAdd.

Ltac b75_local_branch_synthesize :=
  lazymatch goal with
  | [ equal_sets : Add ?carrier ?left ?left_element =
                   Add ?carrier ?right ?right_element
      |- S ?left_index = S ?right_index ] =>
      match goal with
      | [ first : cardinal carrier left left_index,
          unused_left : ~ Ensembles.In carrier left left_element,
          second : cardinal carrier right right_index,
          unused_right : ~ Ensembles.In carrier right right_element |- _ ] =>
          b75_structural_add_branch first unused_left second unused_right
      end
  end.
