(* SPDX-License-Identifier: MIT *)
From B46ZCase Require Import Producer.

Lemma first : forall (P G : Prop) (stable : ~~G -> G)
  (yes : P -> G) (no : ~P -> G), G.
Proof. intros P G stable yes no. exact (subject P G stable yes no). Qed.

Lemma second : forall (P G : Prop) (stable : ~~G -> G)
  (yes : P -> G) (no : ~P -> G), G /\ G.
Proof. intros P G stable yes no. exact (conj (first P G stable yes no) (subject P G stable yes no)). Qed.
