(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Finite_sets Ensembles List.

Section Composite.
  Variable U : Type.
  Let carrier := U.

  Lemma subject : forall (A : Ensemble carrier) (x : carrier) (n m : nat),
    Finite_sets.cardinal carrier A n ->
    Finite_sets.cardinal carrier (Ensembles.Add carrier A x) m ->
    ~~ (m <= S n) -> m <= S n.
  Proof.
    intros A x n m hA hAdd nn.
    exact (match classic (m <= S n) with
           | or_introl yes => yes
           | or_intror no => False_rect _ (nn no)
           end).
  Qed.
End Composite.
