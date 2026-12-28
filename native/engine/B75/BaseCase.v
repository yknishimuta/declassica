(* SPDX-License-Identifier: MIT *)
(* B75 research route: local constructor evidence, never theorem-name dispatch. *)
From Stdlib.Sets Require Import Constructive_sets.

Ltac b75_predicate_equality_conflict :=
  lazymatch goal with
  | [ equality : ?empty_side = ?inhabited_side |- _ ] =>
      idtac "B75_MATCH_EQUALITY";
      let raw_carrier := type of empty_side in
      let carrier := eval unfold Ensemble in raw_carrier in
      lazymatch carrier with
      | ?element_type -> Prop =>
          idtac "B75_MATCH_CARRIER";
          match goal with
          | [ element : element_type |- _ ] =>
              idtac "B75_MATCH_ELEMENT";
              let member := fresh "b75_member" in
              assert (member : inhabited_side element)
                by (apply Add_intro2);
              idtac "B75_MEMBER_TYPED";
              rewrite <- equality in member;
              simpl in member;
              contradiction
          end
      end
  end.

Ltac b75_base_from_evidence evidence :=
  destruct evidence;
  first [ reflexivity | b75_predicate_equality_conflict ].

Ltac b75_predicate_equality_conflict_either :=
  first [ b75_predicate_equality_conflict
        | match goal with
          | [ equality : ?left = ?right |- _ ] =>
              symmetry in equality;
              b75_predicate_equality_conflict
          end ].
