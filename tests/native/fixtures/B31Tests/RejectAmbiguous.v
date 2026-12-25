From Ltac2 Require Import Ltac2.
From B31 Require Import MixedRegions.
From B31Tests Require Import MixedSources.
Goal True.
 let _ := MixedRegions.MixedRegions.candidate constr:(mixed_ambiguous) 18000 in exact I.
Qed.
