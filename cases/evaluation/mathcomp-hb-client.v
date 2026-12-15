From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.

Definition checked_bool_equality : eqType :=
  (fun (T : eqType) (_ : T) => T) _ true.

Example checked_bool_sort : (checked_bool_equality : Type) = bool.
Proof. reflexivity. Qed.

Lemma checked_bool_reflect (left right : bool) :
  reflect (left = right) (left == right).
Proof. exact: eqP. Qed.

Example checked_bool_compute : (true == false) = false.
Proof. by []. Qed.

Print Assumptions checked_bool_reflect.
Print Assumptions checked_bool_compute.
