From Ltac2 Require Import Ltac2.
From B31 Require Import MixedRegions.
From B31Tests Require Import BoundarySources.
Import MixedRegions.MixedRegions.
Definition invalid_candidate : ltac:(let T:=type of transitive_retained in exact T).
Proof. let (t,_) := candidate constr:(transitive_retained) 18000 in exact $t. Qed.
Goal True.
 audit constr:(transitive_retained) constr:(invalid_candidate) 18000;
 exact I.
Qed.
