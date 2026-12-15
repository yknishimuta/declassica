Require Import Stdlib.Logic.Classical_Prop.

Fixpoint specialized_nat_eq_dec (before after : nat) :
  {before = after} + {before <> after}.
Proof. decide equality. Defined.

Lemma private_general_em (P : Prop) : P \/ ~P.
Proof. apply classic. Qed.

Theorem mixed_specialized_nat (before after : nat) :
  before = after \/ before <> after.
Proof. exact (private_general_em (before = after)). Qed.
