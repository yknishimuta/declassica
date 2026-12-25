From Ltac2 Require Import Ltac2.
From B31 Require Import MixedRegions.
From B31Tests Require Import MixedSources MixedProbe.
Goal True.
 MixedRegions.MixedRegions.audit constr:(mixed_forward) constr:(swap_out) 18000;
 exact I.
Qed.
