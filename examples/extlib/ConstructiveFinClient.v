(* SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
   SPDX-License-Identifier: MIT *)

From ExtLib Require Import Core.RelDec Data.Fin.

Theorem successor_comparisons_chain (n : nat) (x y z : fin n) :
  fin_eq_dec (FS x) (FS y) = true ->
  fin_eq_dec (FS y) (FS z) = true ->
  FS x = FS z.
Proof.
  intros Hxy Hyz.
  pose proof (@rel_dec_correct _ _ _ (RelDec_Correct_fin_eq (S n))
    (FS x) (FS y)) as Cxy.
  pose proof (@rel_dec_correct _ _ _ (RelDec_Correct_fin_eq (S n))
    (FS y) (FS z)) as Cyz.
  change (fin_eq_dec (FS x) (FS y) = true <-> FS x = FS y) in Cxy.
  change (fin_eq_dec (FS y) (FS z) = true <-> FS y = FS z) in Cyz.
  exact (eq_trans (proj1 Cxy Hxy) (proj1 Cyz Hyz)).
Qed.
