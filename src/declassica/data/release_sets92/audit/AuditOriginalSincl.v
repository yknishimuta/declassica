From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2 List String.
Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".
Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".
Require Stdlib.Sets.Powerset_Classical_facts.
Print Assumptions Stdlib.Sets.Powerset_Classical_facts.sincl_add_x.
Goal True. emit "actual" constr:(Stdlib.Sets.Powerset_Classical_facts.sincl_add_x) constr:(Stdlib.Sets.Powerset_Classical_facts.sincl_add_x) false; exact I. Qed.
Goal True. dependency_graph constr:(Stdlib.Sets.Powerset_Classical_facts.sincl_add_x); exact I. Qed.
