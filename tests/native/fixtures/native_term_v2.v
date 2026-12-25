From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2 List String.
Declare ML Module "declassica_b22.transport".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit :=
  "declassica_b22.transport" "emit".

Theorem vm_cast_fixture : True.
Proof. exact (I <: True). Qed.

Universe u v.
Constraint u < v.
Theorem type_binder_fixture : forall (A : Type@{u}) (B : Type@{v}), True.
Proof. intros A B. exact I. Qed.

Polymorphic Definition poly_true (A : Type) : True := I.
Theorem instance_fixture : True.
Proof. exact (@poly_true@{u} nat). Qed.

Goal True.
  emit "vm" constr:(vm_cast_fixture) constr:(vm_cast_fixture) false;
  emit "type" constr:(type_binder_fixture) constr:(type_binder_fixture) false;
  emit "instance" constr:(instance_fixture) constr:(instance_fixture) false;
  exact I.
Qed.
