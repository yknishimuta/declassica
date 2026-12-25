From Stdlib.Sets Require Import Ensembles.

Section Sets_as_an_algebra.
  Variable U : Type.

  Lemma incl_add_x :
    forall (A B : Ensemble U) (x : U),
      ~ In U A x -> Included U (Add U A x) (Add U B x) -> Included U A B.
  Proof.
    intros A B x Hnot Hinc y Hy.
    pose proof (Hinc y (Union_introl U A (Singleton U x) y Hy)) as H.
    inversion H as [z Hz | z Hz].
    - exact Hz.
    - inversion Hz; subst.
      exfalso; apply Hnot; exact Hy.
  Qed.
End Sets_as_an_algebra.
