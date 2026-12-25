(* SPDX-License-Identifier: MIT *)
From Corelib Require Import Init.Prelude.

Lemma subject : forall P : Prop, ~ ~ (P \/ ~ P).
Proof.
  intro P.
  intro reject.
  destruct (classic P) as [p | np].
  - apply reject. left. exact p.
  - apply reject. right. exact np.
Qed.
