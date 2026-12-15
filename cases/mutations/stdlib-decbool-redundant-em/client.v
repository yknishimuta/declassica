From Stdlib Require Import Bool.DecBool.

Example client_ifdec_left_computes :
  ifdec (left I : {True} + {False}) true false = true.
Proof. reflexivity. Qed.

Example client_ifdec_right_computes :
  ifdec (right I : {False} + {True}) true false = false.
Proof. reflexivity. Qed.

Example client_uses_ifdec_left :
  forall x y : bool, ifdec (left I : {True} + {False}) x y = x.
Proof. intros; apply ifdec_left; exact (fun H => H). Qed.

