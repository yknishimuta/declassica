From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2.
Require B31Tests.CardinalSources B31Tests.CardinalProbe.
Require B26Tests.BridgeSources B29Tests.TypedProbe.
Require B31Tests.OpaqueClient.
Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".
Goal True.
  emit "cardinal_source" constr:(B31Tests.CardinalSources.mixed_cardinal) constr:(B31Tests.CardinalSources.mixed_cardinal) false;
  emit "typed_source" constr:(@B26Tests.BridgeSources.bridge_typed_unsupported) constr:(@B26Tests.BridgeSources.bridge_typed_unsupported) false;
  emit "client_source" constr:(B31Tests.OpaqueClient.mixed_client) constr:(B31Tests.OpaqueClient.mixed_client) false;
  exact I.
Qed.
