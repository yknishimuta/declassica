From MixedAuto Require Import DecidableEq StableNeg Specialize Reproof.

Theorem mixed_aggregate (x y : nat) (P A B : Prop) :
  (x = y \/ x <> y) /\
  (~~ ~P -> ~P) /\
  (x = y \/ x <> y) /\
  (A /\ B -> B /\ A).
Proof.
  split.
  - exact (mixed_decide_nat x y).
  - split.
    + exact (mixed_stable_negation P).
    + split.
      * exact (mixed_specialized_nat x y).
      * exact (mixed_swap A B).
Qed.
