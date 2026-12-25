From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2 List String.
Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".
Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".
Require Stdlib.Sets.Finite_sets_facts.
Print Assumptions Stdlib.Sets.Finite_sets_facts.card_Add_gen.
Goal True. emit "original" constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen) constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen) false; exact I. Qed.
Goal True. dependency_graph constr:(Stdlib.Sets.Finite_sets_facts.card_Add_gen); exact I. Qed.
