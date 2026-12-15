From MixedAuto Require Import DecidableEq StableNeg Specialize Reproof Aggregate.

Example client_mixed (x y : nat) (P A B : Prop) :
  (x = y \/ x <> y) /\
  (~~ ~P -> ~P) /\
  (x = y \/ x <> y) /\
  (A /\ B -> B /\ A).
Proof. exact (mixed_aggregate x y P A B). Qed.

Example client_decider_computes : mixed_nat_eq_dec 2 2 = left eq_refl.
Proof. reflexivity. Qed.
