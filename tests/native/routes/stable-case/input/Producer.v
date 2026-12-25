(* SPDX-License-Identifier: MIT *)
From Corelib Require Import Init.Prelude.

Lemma subject : forall (P G : Prop) (stable : ~~G -> G)
  (yes : P -> G) (no : ~P -> G), G.
Proof. intros P G stable yes no.
  exact (let decision := classic P in
         match decision with
         | or_introl p => yes p
         | or_intror np => no np
         end).
Qed.
