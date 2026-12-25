From Ltac2 Require Import Ltac2.
From B23 Require Import NativeExact.
From B31 Require Import MixedRegions.
From B31Tests Require Import MixedSources MixedProbe.
Import NativeExact.NativeExact MixedRegions.MixedRegions.
Goal True.
 let s := checked_body constr:(mixed_forward) 18000 in
 let d := checked_body constr:(forward_out) 18000 in
 audit_trace s d 18000 (Trace [999] [] ExNegative [] None); exact I.
Qed.
