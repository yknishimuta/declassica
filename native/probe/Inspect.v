From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2.
From Probe Require Import Source.

Declare ML Module "declassica_probe.plugin".
Ltac2 @ external inspect : constr -> constr -> constr -> constr -> unit :=
  "declassica_probe.plugin" "inspect".
Goal True.
Proof. inspect constr:(closed_identity) constr:(assumed) constr:(probe_axiom) constr:(@poly). exact I. Qed.
