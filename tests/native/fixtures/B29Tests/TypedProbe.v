From Ltac2 Require Import Ltac2.
From B26Tests Require Import BridgeSources.
From B28Tests Require Import TypedSources.
From B29Tests Require Import TypedSources.
From B29 Require Import UnifiedReceipt.
Definition typed : ltac:(let T:=type of @bridge_typed_unsupported in exact T).
Proof. let t := UnifiedReceipt.UnifiedReceipt.generate UnifiedReceipt.UnifiedReceipt.Bridge constr:(@bridge_typed_unsupported) 18000 in exact $t. Qed.
Definition typed_neg : ltac:(let T:=type of @typed_negative_source in exact T).
Proof. let t := UnifiedReceipt.UnifiedReceipt.generate UnifiedReceipt.UnifiedReceipt.Bridge constr:(@typed_negative_source) 18000 in exact $t. Qed.
Definition reverse_use : ltac:(let T:=type of @reverse_typed_consumer_source in exact T).
Proof. let t := UnifiedReceipt.UnifiedReceipt.generate UnifiedReceipt.UnifiedReceipt.Bridge constr:(@reverse_typed_consumer_source) 18000 in exact $t. Qed.
Definition forward_use : ltac:(let T:=type of @forward_typed_consumer_source in exact T).
Proof. let t := UnifiedReceipt.UnifiedReceipt.generate UnifiedReceipt.UnifiedReceipt.Bridge constr:(@forward_typed_consumer_source) 18000 in exact $t. Qed.
Goal True.
 let b := UnifiedReceipt.UnifiedReceipt.Bridge in
 UnifiedReceipt.UnifiedReceipt.audit b constr:(@bridge_typed_unsupported) constr:(@typed) 18000;
 UnifiedReceipt.UnifiedReceipt.audit b constr:(@typed_negative_source) constr:(@typed_neg) 18000;
 UnifiedReceipt.UnifiedReceipt.audit b constr:(@reverse_typed_consumer_source) constr:(@reverse_use) 18000;
 UnifiedReceipt.UnifiedReceipt.audit b constr:(@forward_typed_consumer_source) constr:(@forward_use) 18000;
 exact I.
Qed.
Print Assumptions typed.
Print Assumptions typed_neg.
Print Assumptions reverse_use.
Print Assumptions forward_use.
