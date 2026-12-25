(* SPDX-License-Identifier: MIT *)
From Corelib Require Import Init.Prelude.

Lemma subject : forall (P G Q : Prop) (decision : {G} + {~G})
  (yes : P -> G /\ ~Q) (no : ~P -> G /\ ~Q), G /\ ~Q.
Proof.
  intros P G Q decision yes no.
  exact (let split := classic P in
         match split with
         | or_introl p => yes p
         | or_intror np => no np
         end).
Qed.
