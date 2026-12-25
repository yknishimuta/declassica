From Stdlib.Sets Require Import Ensembles.
Require B60.SelectedSincl.
Goal forall (U : Type) (A B : Ensemble U) (x : U), ~ In U A x -> Strict_Included U (Add U A x) (Add U B x) -> Strict_Included U A B.
 exact B60.SelectedSincl.sincl_add_x.
Qed.
