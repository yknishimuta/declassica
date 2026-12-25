From Stdlib.Sets Require Import Ensembles Finite_sets.
Require B60.SelectedSincl B48.Selected.

Goal forall (U : Type) (A B : Ensemble U) (x : U),
  ~ In U A x ->
  Strict_Included U (Add U A x) (Add U B x) -> Strict_Included U A B.
  exact B60.SelectedSincl.sincl_add_x.
Qed.

Goal forall (U : Type) (A : Ensemble U) (x : U) (n n' : nat),
  cardinal U A n -> cardinal U (Add U A x) n' -> n' <= S n.
  exact B48.Selected.card_Add_gen.
Qed.

Print Assumptions B60.SelectedSincl.sincl_add_x.
Print Assumptions B48.Selected.card_Add_gen.
