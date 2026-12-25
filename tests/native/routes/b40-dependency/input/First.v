(* SPDX-License-Identifier: MIT *)
From B40Dependency Require Import Base.

Lemma first : forall P : Prop, ~ ~ (P \/ ~ P).
Proof. intro P. exact (subject P). Qed.
