(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2.
From B53 Require Import ProofSynthesis.
Require Stdlib.Sets.Powerset_Classical_facts.

Definition candidate :
  forall (U : Type) (A B : Ensembles.Ensemble U) (x : U),
    ~ Ensembles.In U A x ->
    Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
    Ensembles.Included U (Ensembles.Add U A x) (Ensembles.Add U B x) /\
    Ensembles.Inhabited U (Ensembles.Setminus U
      (Ensembles.Add U B x) (Ensembles.Add U A x)).
Proof.
  let goal := constr:(forall (U : Type) (A B : Ensembles.Ensemble U) (x : U),
    ~ Ensembles.In U A x ->
    Ensembles.Strict_Included U (Ensembles.Add U A x) (Ensembles.Add U B x) ->
    Ensembles.Included U (Ensembles.Add U A x) (Ensembles.Add U B x) /\
    Ensembles.Inhabited U (Ensembles.Setminus U
      (Ensembles.Add U B x) (Ensembles.Add U A x))) in
  let source := constr:(Stdlib.Sets.Powerset_Classical_facts.sincl_add_x) in
  let proof := ProofSynthesis.ProofSynthesis.synthesize_from_source source goal 18000 in
  exact $proof.
Qed.
