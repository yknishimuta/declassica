From B22 Require Import NativeRewrite.
Lemma stable_and (P Q:Prop) (sp:Stable P) (sq:Stable Q) : Stable (P /\ Q).
Proof.
 intros h. split.
 - apply sp. intro np. apply h. intro pq. exact (np (proj1 pq)).
 - apply sq. intro nq. apply h. intro pq. exact (nq (proj2 pq)).
Qed.
Print Assumptions stable_and.
