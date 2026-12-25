From Ltac2 Require Import Ltac2.
From B31 Require Import MixedRegions.
From B31Tests Require Import MixedSources.
Import MixedRegions.MixedRegions.
Definition forward_out : ltac:(let T := type of mixed_forward in exact T).
Proof. let (t,_) := candidate constr:(mixed_forward) 18000 in exact $t. Qed.
Definition reverse_out : ltac:(let T := type of mixed_reverse in exact T).
Proof. let (t,_) := candidate constr:(mixed_reverse) 18000 in exact $t. Qed.
Definition swap_out : ltac:(let T := type of mixed_swap_source in exact T).
Proof. let (t,_) := candidate constr:(mixed_swap_source) 18000 in exact $t. Qed.
Goal True.
 audit constr:(mixed_forward) constr:(forward_out) 18000;
 audit constr:(mixed_reverse) constr:(reverse_out) 18000;
 audit constr:(mixed_swap_source) constr:(swap_out) 18000;
 exact I.
Qed.
Print Assumptions forward_out.
Print Assumptions reverse_out.
Print Assumptions swap_out.
