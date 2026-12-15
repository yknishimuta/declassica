From mathcomp Require Import ssreflect ssrfun ssrbool.

Local Open Scope bool_scope.

Lemma reflected_conjunction (a b : bool) : reflect (a /\ b) (a && b).
Proof. exact: andP. Qed.

Definition fixed_bool_computation := true && false.

Example fixed_bool_computation_false : fixed_bool_computation = false.
Proof. by []. Qed.

Print Assumptions reflected_conjunction.
Print Assumptions fixed_bool_computation_false.
