(* SPDX-License-Identifier: MIT *)
(* Bounded, type-directed combination of two Prop witnesses. *)
From Corelib Require Import Init.Prelude.

Ltac b76_composite_local :=
  lazymatch goal with
  | [ first : exists x : nat, x = ?index /\ ?left x,
      second : exists y : nat, y = ?index /\ ?right y
      |- ?left ?index /\ ?right ?index ] =>
      let left_witness := fresh "left_witness" in
      let left_equal := fresh "left_equal" in
      let left_proof := fresh "left_proof" in
      let right_witness := fresh "right_witness" in
      let right_equal := fresh "right_equal" in
      let right_proof := fresh "right_proof" in
      destruct first as [left_witness [left_equal left_proof]];
      idtac "B76_LEFT_WITNESS_BOUND";
      destruct second as [right_witness [right_equal right_proof]];
      idtac "B76_RIGHT_WITNESS_BOUND";
      subst left_witness;
      idtac "B76_LEFT_EQUALITY_TRANSPORT";
      subst right_witness;
      idtac "B76_RIGHT_EQUALITY_TRANSPORT";
      split; assumption
  end.
