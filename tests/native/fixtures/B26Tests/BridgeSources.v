(* Explicit hypothesis in the original public type; no new global axiom. *)
From Coq Require Import Sets.Image.
From B23 Require Import NativeUniverse.
Section SourceConstruction.
Variables (V U : ImageType) (f:U->V) (inj:injective U V f).
Lemma bridged_direct
  (bridge:forall (X:Ensemble U) (Y:Ensemble V), Same_set V Y (Im U V X f) -> Y = Im U V X f)
  (dep : forall (B:Ensemble U) j, cardinal U B j -> forall k, cardinal V (Im U V B f) k ->
     exists p, cardinal V (Im U V B f) p) : forall (A:Ensemble U) (n:nat), cardinal U A n ->
  forall m, cardinal V (Im U V A f) m -> m=n.
Proof.
  intros A n c.
  refine (cardinal_ind U (fun X j => forall m, cardinal V (Im U V X f) m -> m=j) _ _ A n c).
  - exact (@eq_ind_r (Ensemble V) (Empty_set V)
    (fun e => forall m, cardinal V e m -> m=O)
    (fun m cm => cardinal_unicity V _ m cm O (card_empty V))
    (Im U V (Empty_set U) f) (image_empty U V f)).
  - intros B j cj ih x fr m.
    refine (@eq_ind_r (Ensemble V) (Add V (Im U V B f) (f x))
     (fun e => cardinal V e m -> m=S j) _
     (Im U V (Add U B x) f) (Im_add U V B x f)).
    intro cm.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (cardinal_Im_intro U V B f j cj)).
    intros ignored ignored_proof.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (dep B j cj ignored ignored_proof)).
    intros k ck.
    exact (cardinal_unicity V _ m cm (S j)
      (card_add V _ j (@eq_ind nat k (fun i=>cardinal V (Im U V B f) i) ck j (ih k ck)) (f x)
        (fun h => fr (In_Image_elim U V B f inj x h)))).
Qed.
Lemma bridged_negative
  (bridge:forall (X:Ensemble U) (Y:Ensemble V), Same_set V Y (Im U V X f) -> Y = Im U V X f)
  (dep : forall (B:Ensemble U) j, cardinal U B j -> forall k, cardinal V (Im U V B f) k ->
     ~~(exists p, cardinal V (Im U V B f) p)) : forall (A:Ensemble U) (n:nat), cardinal U A n ->
  forall m, cardinal V (Im U V A f) m -> m=n.
Proof.
  intros A n c.
  refine (cardinal_ind U (fun X j => forall m, cardinal V (Im U V X f) m -> m=j) _ _ A n c).
  - exact (@eq_ind_r (Ensemble V) (Empty_set V)
    (fun e => forall m, cardinal V e m -> m=O)
    (fun m cm => cardinal_unicity V _ m cm O (card_empty V))
    (Im U V (Empty_set U) f) (image_empty U V f)).
  - intros B j cj ih x fr m.
    refine (@eq_ind_r (Ensemble V) (Add V (Im U V B f) (f x))
     (fun e => cardinal V e m -> m=S j) _
     (Im U V (Add U B x) f) (Im_add U V B x f)).
    intro cm.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (cardinal_Im_intro U V B f j cj)).
    intros ignored ignored_proof.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (@NNPP _ (dep B j cj ignored ignored_proof))).
    intros k ck.
    exact (cardinal_unicity V _ m cm (S j)
      (card_add V _ j (@eq_ind nat k (fun i=>cardinal V (Im U V B f) i) ck j (ih k ck)) (f x)
        (fun h => fr (In_Image_elim U V B f inj x h)))).
Qed.
Lemma bridge_ambiguous
  (bridge:forall (X:Ensemble U) (Y:Ensemble V), Same_set V Y (Im U V X f) -> Y = Im U V X f)
  (other:forall (X:Ensemble U) (Y:Ensemble V), Same_set V Y (Im U V X f) -> Y = Im U V X f)
  (dep : forall (B:Ensemble U) j, cardinal U B j -> forall k, cardinal V (Im U V B f) k ->
     exists p, cardinal V (Im U V B f) p) : forall (A:Ensemble U) (n:nat), cardinal U A n ->
  forall m, cardinal V (Im U V A f) m -> m=n.
Proof.
  intros A n c.
  refine (cardinal_ind U (fun X j => forall m, cardinal V (Im U V X f) m -> m=j) _ _ A n c).
  - exact (@eq_ind_r (Ensemble V) (Empty_set V)
    (fun e => forall m, cardinal V e m -> m=O)
    (fun m cm => cardinal_unicity V _ m cm O (card_empty V))
    (Im U V (Empty_set U) f) (image_empty U V f)).
  - intros B j cj ih x fr m.
    refine (@eq_ind_r (Ensemble V) (Add V (Im U V B f) (f x))
     (fun e => cardinal V e m -> m=S j) _
     (Im U V (Add U B x) f) (Im_add U V B x f)).
    intro cm.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (cardinal_Im_intro U V B f j cj)).
    intros ignored ignored_proof.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (dep B j cj ignored ignored_proof)).
    intros k ck.
    exact (cardinal_unicity V _ m cm (S j)
      (card_add V _ j (@eq_ind nat k (fun i=>cardinal V (Im U V B f) i) ck j (ih k ck)) (f x)
        (fun h => fr (In_Image_elim U V B f inj x h)))).
Qed.
Lemma bridge_reverse
  (bridge:forall (X:Ensemble U) (Y:Ensemble V), Same_set V Y (Im U V X f) -> Im U V X f = Y)
  (dep : forall (B:Ensemble U) j, cardinal U B j -> forall k, cardinal V (Im U V B f) k ->
     exists p, cardinal V (Im U V B f) p) : forall (A:Ensemble U) (n:nat), cardinal U A n ->
  forall m, cardinal V (Im U V A f) m -> m=n.
Proof.
  intros A n c.
  refine (cardinal_ind U (fun X j => forall m, cardinal V (Im U V X f) m -> m=j) _ _ A n c).
  - exact (@eq_ind_r (Ensemble V) (Empty_set V)
    (fun e => forall m, cardinal V e m -> m=O)
    (fun m cm => cardinal_unicity V _ m cm O (card_empty V))
    (Im U V (Empty_set U) f) (image_empty U V f)).
  - intros B j cj ih x fr m.
    refine (@eq_ind_r (Ensemble V) (Add V (Im U V B f) (f x))
     (fun e => cardinal V e m -> m=S j) _
     (Im U V (Add U B x) f) (Im_add U V B x f)).
    intro cm.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (cardinal_Im_intro U V B f j cj)).
    intros ignored ignored_proof.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (dep B j cj ignored ignored_proof)).
    intros k ck.
    exact (cardinal_unicity V _ m cm (S j)
      (card_add V _ j (@eq_ind nat k (fun i=>cardinal V (Im U V B f) i) ck j (ih k ck)) (f x)
        (fun h => fr (In_Image_elim U V B f inj x h)))).
Qed.
Lemma bridge_typed_unsupported
  (bridge:forall (X:Ensemble U) (Y:Ensemble V), Same_set V Y (Im U V X f) -> Y = Im U V X f)
  (R : forall (B:Ensemble U) j, cardinal U B j -> forall k, cardinal V (Im U V B f) k -> nat -> Prop)
  (dep : forall (B:Ensemble U) j (cj:cardinal U B j), forall k (ck:cardinal V (Im U V B f) k),
     exists p, R B j cj k ck p) : forall (A:Ensemble U) (n:nat), cardinal U A n ->
  forall m, cardinal V (Im U V A f) m -> m=n.
Proof.
  intros A n c.
  refine (cardinal_ind U (fun X j => forall m, cardinal V (Im U V X f) m -> m=j) _ _ A n c).
  - exact (@eq_ind_r (Ensemble V) (Empty_set V)
    (fun e => forall m, cardinal V e m -> m=O)
    (fun m cm => cardinal_unicity V _ m cm O (card_empty V))
    (Im U V (Empty_set U) f) (image_empty U V f)).
  - intros B j cj ih x fr m.
    refine (@eq_ind_r (Ensemble V) (Add V (Im U V B f) (f x))
     (fun e => cardinal V e m -> m=S j) _
     (Im U V (Add U B x) f) (Im_add U V B x f)).
    intro cm.
    refine (@ex_ind nat (fun k=>cardinal V (Im U V B f) k) (m=S j) _
      (cardinal_Im_intro U V B f j cj)).
    intros ignored ignored_proof.
    refine (@ex_ind nat (R B j cj ignored ignored_proof) (m=S j) _
      (dep B j cj ignored ignored_proof)).
    intros unused unused_proof.
    exact (cardinal_unicity V _ m cm (S j)
      (card_add V _ j (@eq_ind nat ignored (fun i=>cardinal V (Im U V B f) i) ignored_proof j (ih ignored ignored_proof)) (f x)
        (fun h => fr (In_Image_elim U V B f inj x h)))).
Qed.
End SourceConstruction.
Print Assumptions bridged_direct.
Print Assumptions bridged_negative.
