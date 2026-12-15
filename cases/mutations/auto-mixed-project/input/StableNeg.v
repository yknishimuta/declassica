Require Import Stdlib.Logic.Classical_Prop.

Theorem mixed_stable_negation (P : Prop) : ~~ ~P -> ~P.
Proof.
  intro double_negated.
  exact (NNPP (~ P) double_negated).
Qed.
