From B31 Require Import ConstructiveLemmaSearch.
From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2 List String.
Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit :=
  "declassica_b22.transport" "emit".
Require Stdlib.Sets.Finite_sets_facts.
From B31 Require Import UnifiedReceipt.
Goal True.
  emit "original" constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen)
    constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen) false;
  exact I.
Qed.
Definition first_stage : ltac:(let T := type of Stdlib.Sets.Finite_sets_facts.card_Add_gen in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_first
    constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen) 18000 in exact $term.
Qed.
Definition proposed_proof : ltac:(let T := type of Stdlib.Sets.Finite_sets_facts.card_Add_gen in exact T).
Proof.
  let term := UnifiedReceipt.UnifiedReceipt.project_final
    constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen) constr:(first_stage) 18000 in exact $term.
Qed.
Goal True.
  UnifiedReceipt.UnifiedReceipt.project_audit
    constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen)
    constr:(first_stage) constr:(proposed_proof) 18000;
  emit "card-source-probe" constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen)
    constr:(proposed_proof) true;
  exact I.
Qed.
