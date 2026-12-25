From Stdlib.Sets Require Import Ensembles Finite_sets.
Require B48.Selected.
Goal forall (U : Type) (A : Ensemble U) (x : U) (n n' : nat),
  cardinal U A n -> cardinal U (Add U A x) n' -> n' <= S n.
  exact B48.Selected.card_Add_gen.
Qed.
Print Assumptions B48.Selected.card_Add_gen.
