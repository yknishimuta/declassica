(* SPDX-License-Identifier: MIT *)
From Corelib Require Import Init.Prelude.
Section S.
  Variables P G : Prop.
  Let Q := P.
  Lemma subject : (~~G -> G) -> (Q -> G) -> (~Q -> G) -> G.
  Proof.
    intros stable yes no.
    exact (let decision := classic Q in
           match decision with
           | or_introl p => yes p
           | or_intror np => no np
           end).
  Qed.
End S.
