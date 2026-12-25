From Ltac2 Require Import Ltac2.
From B31 Require Import MixedRegions.
From B31Tests Require Import BoundarySources.
Goal True.
 let _ := MixedRegions.MixedRegions.candidate constr:(dependent_annotation) 18000 in exact I.
Qed.
