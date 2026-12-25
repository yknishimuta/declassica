(* SPDX-License-Identifier: MIT *)
From Corelib Require Import Init.Prelude.
From B36CaseLet Require Import Example.

Definition follower : ltac:(let T := type of mixed_forward in exact T).
Proof. exact mixed_forward. Qed.

Definition preserved_truth : True.
Proof. exact I. Qed.
