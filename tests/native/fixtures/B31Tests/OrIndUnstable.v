From Stdlib Require Import Logic.Classical_Prop.
From Ltac2 Require Import Ltac2.
From B31 Require Import UnifiedReceipt.

Lemma source : forall P : Prop, P \/ ~P.
Proof.
  intro P.
  exact (@or_ind P (~P) (P \/ ~P)
    (fun p => or_introl p)
    (fun np => or_intror np)
    (classic P)).
Qed.

Definition rejected : forall P : Prop, P \/ ~P.
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_first constr:(source) 18000 in
  exact $term.
Qed.
