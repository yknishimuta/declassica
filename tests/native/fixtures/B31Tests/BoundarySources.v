From Coq Require Import Sets.Ensembles Logic.Classical_Prop.
From B22 Require Import NativeRewrite.
(* Definitional equality of endpoints does not establish the required exact
   source identity; conservative refusal is intentional. *)
Definition endpoint_convertible
 (P:Ensemble nat -> Prop) (X Y:Ensemble nat)
 (R:nat -> Prop) (st:Stable (P Y))
 (mv:forall E F, Same_set nat E F -> P E -> P F)
 (d:~~(exists a, R a)) (use:forall a,R a->P X) (h:Same_set nat X Y) : P Y.
Proof.
 exact (@ex_ind nat R (P Y) (fun a pa=>
  @eq_ind (Ensemble nat) (@id (Ensemble nat) X) P (use a pa) Y
    (Extensionality_Ensembles nat X Y h)) (NNPP _ d)).
Qed.
(* Let-bound equality is used in a retained proof argument. *)
Definition retained_let
 (P:Ensemble nat -> Prop) (X Y:Ensemble nat)
 (R:nat -> Prop) (st:Stable (P X))
 (mv:forall E F, Same_set nat E F -> P E -> P F)
 (d:~~(exists a,R a)) (use:forall a,R a->Y=X->P X) (h:Same_set nat Y X) : P Y.
Proof.
 exact (let e:=Extensionality_Ensembles nat Y X h in
  @eq_ind_r (Ensemble nat) X P
    (@ex_ind nat R (P X) (fun a pa=>use a pa e) (NNPP _ d)) Y e).
Qed.
(* An annotation dependent on the erased equality cannot be copied. *)
Definition dependent_annotation
 (P:Ensemble nat -> Prop) (X Y:Ensemble nat)
 (R:nat -> Prop) (st:Stable (P X))
 (mv:forall E F, Same_set nat E F -> P E -> P F)
 (d:~~(exists a,R a)) (K:Y=X->Prop) (make:forall e,K e)
 (use:forall a,R a->forall e,K e->P X) (h:Same_set nat Y X) : P Y.
Proof.
 exact (let e:=Extensionality_Ensembles nat Y X h in
  let v:K e:=make e in
  @eq_ind_r (Ensemble nat) X P
    (@ex_ind nat R (P X) (fun a pa=>use a pa e v) (NNPP _ d)) Y e).
Qed.
(* Data-valued equality transport appears inside a Prop region. *)
Definition data_region
 (X Y:Ensemble nat) (C:Prop) (R:nat -> Prop) (st:Stable C)
 (d:~~(exists a,R a)) (use:forall a,R a->bool->C) (h:Same_set nat X Y) : C.
Proof.
 exact (@ex_ind nat R C (fun a pa=>use a pa
   (@eq_rec (Ensemble nat) X (fun _=>bool) true Y (Extensionality_Ensembles nat X Y h))) (NNPP _ d)).
Qed.
(* No new Axiom: reuse an existing classical theorem through an opaque
   wrapper to test transitive assumption audit rather than a literal scan. *)
Definition old_classical_tail : True \/ ~True.
Proof. exact (classic True). Qed.
Definition transitive_retained
 (P:Ensemble nat -> Prop) (X Y:Ensemble nat)
 (R:nat -> Prop) (st:Stable (P Y))
 (mv:forall E F, Same_set nat E F -> P E -> P F)
 (d:~~(exists a,R a)) (use:forall a,R a->(True \/ ~True)->P X) (h:Same_set nat X Y) : P Y.
Proof.
 exact (@ex_ind nat R (P Y) (fun a pa=>
  @eq_ind (Ensemble nat) X P (use a pa old_classical_tail) Y
    (Extensionality_Ensembles nat X Y h)) (NNPP _ d)).
Qed.
