(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B53 Require Import ProofSynthesis.

Goal True.
  let _ := ProofSynthesis.ProofSynthesis.checked [] constr:(False)
    constr:(I) 18000 in
  exact I.
Qed.
