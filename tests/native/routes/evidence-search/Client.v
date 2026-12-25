(* SPDX-License-Identifier: MIT *)
From B37Evidence Require Import Producer.

Lemma fixed_client (P G Q : Prop) (decision : {G} + {~G})
  (yes : P -> G /\ ~Q) (no : ~P -> G /\ ~Q) : G /\ ~Q.
Proof. exact (subject P G Q decision yes no). Qed.

Print Assumptions fixed_client.
