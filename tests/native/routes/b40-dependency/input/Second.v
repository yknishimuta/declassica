(* SPDX-License-Identifier: MIT *)
From B40Dependency Require Import Base First.

Lemma second : forall P : Prop, ~ ~ (P \/ ~ P).
Proof. intro P. exact (first P). Qed.

Lemma sibling : forall P : Prop, ~ ~ (P \/ ~ P).
Proof. intro P. exact (subject P). Qed.
