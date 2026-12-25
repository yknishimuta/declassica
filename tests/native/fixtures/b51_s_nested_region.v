(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Logic.Classical_Prop Arith.PeanoNat.
From Ltac2 Require Import Ltac2.
From B31 Require Import UnifiedReceipt.

Definition classical_choice (P : Prop) : P \/ ~ P := classic P.
Section Demo.
Variable n : nat.
Lemma source_nested : n = n.
Proof.
  exact
    (match classical_choice (n = n) with
     | or_introl _ =>
       match classical_choice (n = n) with
       | or_introl h => h
       | or_intror _ => eq_refl
       end
     | or_intror _ => eq_refl
     end).
Qed.
End Demo.

Definition first_stage : ltac:(let T := type of source_nested in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_r_first
    constr:(source_nested) [constr:(classical_choice)] 18000 in exact $term.
Qed.
Lemma proposed : ltac:(let T := type of source_nested in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_r_final
    constr:(source_nested) constr:(first_stage)
    [constr:(classical_choice)] 18000 in exact $term.
Qed.
Goal True.
  UnifiedReceipt.UnifiedReceipt.project_r_audit
    constr:(source_nested) constr:(first_stage) constr:(proposed)
    [constr:(classical_choice)] 18000;
  exact I.
Qed.
