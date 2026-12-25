From Stdlib.Sets Require Import Ensembles Powerset_facts.
Universe u.
Lemma sincl_add_x : forall (U : Type@{u}) (A B : Ensemble U) (x : U), ~ In U A x -> Strict_Included U (Add U A x) (Add U B x) -> Strict_Included U A B.
Proof.
 exact ({{BODY}}).
Qed.
Print Assumptions sincl_add_x.
