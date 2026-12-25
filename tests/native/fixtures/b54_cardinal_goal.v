(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From B54 Require Import ProofGeneration.
Require Stdlib.Sets.Finite_sets_facts.

Definition candidate : ltac:(let T := type of Stdlib.Sets.Finite_sets_facts.cardinal_is_functional in exact T).
Proof.
  let goal := Constr.type constr:(Stdlib.Sets.Finite_sets_facts.cardinal_is_functional) in
  let proof := ProofGeneration.ProofGeneration.synthesize goal 18000 in
  exact $proof.
Qed.
