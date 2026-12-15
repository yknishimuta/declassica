Require Import Stdlib.Logic.Classical_Prop.

Fixpoint mixed_nat_eq_dec (x y : nat) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Theorem mixed_decide_nat (x y : nat) : x = y \/ x <> y.
Proof.
  destruct (classic (x = y)) as [same | different].
  - left; exact same.
  - right; exact different.
Qed.
