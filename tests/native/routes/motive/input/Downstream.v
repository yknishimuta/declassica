(* SPDX-License-Identifier: MIT *)
From Corelib Require Import Init.Prelude.
From B34Motive Require Import Example.
Definition follower : ltac:(let T := type of subject in exact T).
Proof. exact subject. Qed.
