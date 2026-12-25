(* SPDX-License-Identifier: MIT *)
From Corelib Require Import Init.Prelude.
From B34Bridge Require Import Downstream.
Definition client : ltac:(let T := type of follower in exact T).
Proof. exact follower. Qed.
