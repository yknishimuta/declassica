(* SPDX-License-Identifier: MIT *)
From B40Dependency Require Import First Second.

Lemma fixed_first (P : Prop) : ~ ~ (P \/ ~ P).
Proof. exact (first P). Qed.

Lemma fixed_second (P : Prop) : ~ ~ (P \/ ~ P).
Proof. exact (second P). Qed.

Lemma fixed_sibling (P : Prop) : ~ ~ (P \/ ~ P).
Proof. exact (sibling P). Qed.

Print Assumptions fixed_first.
Print Assumptions fixed_second.
Print Assumptions fixed_sibling.
