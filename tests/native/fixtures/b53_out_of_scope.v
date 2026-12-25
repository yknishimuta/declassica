(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From B53 Require Import ProofSynthesis.

Goal True.
  let escaped := Constr.Unsafe.make (Constr.Unsafe.Rel 1) in
  let _ := ProofSynthesis.ProofSynthesis.checked [] constr:(True)
    escaped 18000 in
  exact I.
Qed.
