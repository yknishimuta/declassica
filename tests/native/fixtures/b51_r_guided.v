(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Logic.Classical_Prop Arith.PeanoNat.
From Ltac2 Require Import Ltac2.
From B31 Require Import UnifiedReceipt.

Definition classical_choice (P : Prop) : P \/ ~ P := classic P.
Section Demo.
Variable n : nat.
Let offset := n + 0.
Lemma guided_demo : offset = offset.
Proof.
  destruct (classical_choice (offset = offset)) as [h|h].
  - exact h.
  - reflexivity.
Qed.
End Demo.

Definition first_stage : ltac:(let T := type of guided_demo in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_r_first
    constr:(guided_demo) [constr:(classical_choice)] 18000 in exact $term.
Qed.
Lemma proposed : ltac:(let T := type of guided_demo in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_r_final
    constr:(guided_demo) constr:(first_stage)
    [constr:(classical_choice)] 18000 in exact $term.
Qed.
Goal True.
  UnifiedReceipt.UnifiedReceipt.project_r_audit
    constr:(guided_demo) constr:(first_stage) constr:(proposed)
    [constr:(classical_choice)] 18000;
  exact I.
Qed.
