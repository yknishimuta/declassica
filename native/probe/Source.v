From Corelib Require Import Init.Prelude.

Lemma closed_identity : True -> True.
Proof. exact (fun proof => proof). Qed.

Axiom probe_axiom : True.
Lemma assumed : True.
Proof. exact probe_axiom. Qed.

Polymorphic Definition poly@{u} (A : Type@{u}) (a : A) := a.
