(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Logic.Classical_Prop.
From Ltac2 Require Import Ltac2 Ref.
From B31 Require Import Discovery UnifiedReceipt.

Lemma product_generated : forall P : Prop, P -> P.
Proof.
  let fuel := Ref.ref 1024 in
  let result := Discovery.Discovery.generated_prove []
    constr:(forall P : Prop, P -> P) fuel 8 [] 18000 in
  match result with Some proof => exact $proof | None => fail end.
Qed.

Lemma implication_generated : forall P Q : Prop, P -> (P -> Q) -> Q.
Proof.
  let fuel := Ref.ref 1024 in
  let result := Discovery.Discovery.generated_prove []
    constr:(forall P Q : Prop, P -> (P -> Q) -> Q) fuel 8 [] 18000 in
  match result with Some proof => exact $proof | None => fail end.
Qed.

Definition classical_choice (P : Prop) : P \/ ~ P := classic P.
Section Demo.
Variable A B : Prop.
Variable a : A.
Variable b : B.
Lemma source_pair : A /\ B.
Proof.
  destruct (classical_choice A) as [yes|no].
  - exact (conj yes b).
  - exact (conj a b).
Qed.
End Demo.

Definition first_stage : ltac:(let T := type of source_pair in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_r_first
    constr:(source_pair) [constr:(classical_choice)] 18000 in exact $term.
Qed.
Lemma proposed : ltac:(let T := type of source_pair in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_r_final
    constr:(source_pair) constr:(first_stage)
    [constr:(classical_choice)] 18000 in exact $term.
Qed.
Goal True.
  UnifiedReceipt.UnifiedReceipt.project_r_audit
    constr:(source_pair) constr:(first_stage) constr:(proposed)
    [constr:(classical_choice)] 18000;
  exact I.
Qed.
