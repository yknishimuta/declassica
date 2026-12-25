From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2.
Require B31Tests.CardinalProbe B29Tests.TypedProbe B31Tests.OpaqueClient.
Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".
Ltac2 @ external dependency_graph : constr -> unit := "declassica_b22.transport" "dependency_graph".
Goal True.
  emit "cardinal_out" constr:(B31Tests.CardinalProbe.cardinal_out) constr:(B31Tests.CardinalProbe.cardinal_out) false.
  dependency_graph constr:(B31Tests.CardinalProbe.cardinal_out).
  emit "typed" constr:(B29Tests.TypedProbe.typed) constr:(B29Tests.TypedProbe.typed) false.
  dependency_graph constr:(B29Tests.TypedProbe.typed).
  emit "client_out" constr:(B31Tests.OpaqueClient.client_out) constr:(B31Tests.OpaqueClient.client_out) false.
  dependency_graph constr:(B31Tests.OpaqueClient.client_out).
  exact I.
Qed.
Print Assumptions B31Tests.CardinalProbe.cardinal_out.
Print Assumptions B29Tests.TypedProbe.typed.
Print Assumptions B31Tests.OpaqueClient.client_out.
