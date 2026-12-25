From Corelib Require Import Init.Prelude.
From Stdlib Require Import Sets.Ensembles Logic.EqdepFacts.
From Ltac2 Require Import Ltac2.

Declare ML Module "declassica_b38_basis.plugin".
Ltac2 @ external capture : constr -> unit :=
  "declassica_b38_basis.plugin" "capture".

Goal True.
Proof.
  capture constr:(@Corelib.Init.Logic.eq).
  capture constr:(Corelib.Init.Datatypes.eq_true).
  capture constr:(@Stdlib.Sets.Ensembles.Empty_set).
  capture constr:(@Stdlib.Sets.Ensembles.Singleton).
  capture constr:(@Stdlib.Logic.EqdepFacts.eq_dep).
  exact I.
Qed.
