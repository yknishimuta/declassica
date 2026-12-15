Require Import Stdlib.Logic.Classical_Prop.

Theorem mixed_swap (A B : Prop) : A /\ B -> B /\ A.
Proof.
  intro premise.
  apply NNPP.
  intro not_swapped.
  apply not_swapped.
  destruct premise as [a b].
  split; assumption.
Qed.
