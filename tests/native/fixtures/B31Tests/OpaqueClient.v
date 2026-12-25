From Ltac2 Require Import Ltac2.
From B31 Require Import UnifiedReceipt.
From B31Tests Require Import MixedSources MixedProbe.
Require B26Tests.BridgeSources B29Tests.TypedProbe.
Import B31.UnifiedReceipt.UnifiedReceipt.
Definition mixed_client : ltac:(let A:=type of mixed_forward in
 let B:=type of B26Tests.BridgeSources.bridge_typed_unsupported in exact (A /\ B)).
Proof. exact (conj mixed_forward B26Tests.BridgeSources.bridge_typed_unsupported). Qed.
Definition client_out : ltac:(let T:=type of mixed_client in exact T).
Proof.
 let a := root Auto constr:(mixed_forward) constr:(forward_out) 18000 in
 let b := root Bridge constr:(B26Tests.BridgeSources.bridge_typed_unsupported) constr:(B29Tests.TypedProbe.typed) 18000 in
 let t := compose constr:(mixed_client) [a;b] 18000 in exact $t.
Qed.
Goal True.
 let a := root Auto constr:(mixed_forward) constr:(forward_out) 18000 in
 let b := root Bridge constr:(B26Tests.BridgeSources.bridge_typed_unsupported) constr:(B29Tests.TypedProbe.typed) 18000 in
 accept (link constr:(mixed_client) constr:(client_out) [a;b] 18000) 18000;
 exact I.
Qed.
Print Assumptions client_out.
