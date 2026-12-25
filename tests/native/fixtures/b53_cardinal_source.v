(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr.
From B53 Require Import ProofSynthesis.
Require Stdlib.Sets.Finite_sets_facts.

Definition candidate : ltac:(let T := type of Stdlib.Sets.Finite_sets_facts.cardinal_is_functional in exact T).
Proof.
  let source := constr:(Stdlib.Sets.Finite_sets_facts.cardinal_is_functional) in
  let goal := Constr.type source in
  let proof := ProofSynthesis.ProofSynthesis.synthesize_from_source source goal 18000 in
  exact $proof.
Qed.
