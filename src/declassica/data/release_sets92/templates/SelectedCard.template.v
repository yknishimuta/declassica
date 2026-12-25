From Stdlib.Sets Require Import Ensembles Finite_sets.
Require Stdlib.Lists.List.

Section Selected.
  Variable U : Type.

  Lemma card_Add_gen :
    forall (A:Ensemble U) (x:U) (n n':nat),
      cardinal U A n -> cardinal U (Add U A x) n' -> n' <= S n.
  Proof.
    exact ({{BODY}}).
  Qed.
End Selected.
