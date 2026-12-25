(* SPDX-License-Identifier: MIT *)
From B37StableCase Require Import Consumers.

Lemma use_both (P G : Prop) (stable : ~~G -> G)
  (yes : P -> G) (no : ~P -> G) : G /\ G.
Proof. exact (second P G stable yes no). Qed.

Print Assumptions use_both.
