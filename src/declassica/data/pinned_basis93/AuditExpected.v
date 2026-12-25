From Corelib Require Import Init.Prelude.
From Ltac2 Require Import Ltac2.
Require B31Tests.CardinalSources B31Tests.CardinalProbe.
Require B26Tests.BridgeSources B29Tests.TypedProbe.
Require B31Tests.MixedSources B31Tests.MixedProbe B31Tests.OpaqueClient.
Require B31.UnifiedReceipt B29.UnifiedReceipt.
Declare ML Module "declassica_b22.transport" "declassica_b22.assumptions".
Ltac2 @ external emit : string -> constr -> constr -> bool -> unit := "declassica_b22.transport" "emit".
Goal True.
  let t := B31.UnifiedReceipt.UnifiedReceipt.generate
    B31.UnifiedReceipt.UnifiedReceipt.Auto
    constr:(B31Tests.CardinalSources.mixed_cardinal) 22000 in
  emit "cardinal_expected" constr:(B31Tests.CardinalProbe.cardinal_out) t false;
  let u := B29.UnifiedReceipt.UnifiedReceipt.generate
    B29.UnifiedReceipt.UnifiedReceipt.Bridge
    constr:(@B26Tests.BridgeSources.bridge_typed_unsupported) 18000 in
  emit "typed_expected" constr:(B29Tests.TypedProbe.typed) u false;
  let a := B31.UnifiedReceipt.UnifiedReceipt.root
    B31.UnifiedReceipt.UnifiedReceipt.Auto
    constr:(B31Tests.MixedSources.mixed_forward)
    constr:(B31Tests.MixedProbe.forward_out) 18000 in
  let b := B31.UnifiedReceipt.UnifiedReceipt.root
    B31.UnifiedReceipt.UnifiedReceipt.Bridge
    constr:(B26Tests.BridgeSources.bridge_typed_unsupported)
    constr:(B29Tests.TypedProbe.typed) 18000 in
  let v := B31.UnifiedReceipt.UnifiedReceipt.compose
    constr:(B31Tests.OpaqueClient.mixed_client) [a;b] 18000 in
  emit "client_expected" constr:(B31Tests.OpaqueClient.client_out) v false;
  exact I.
Qed.
