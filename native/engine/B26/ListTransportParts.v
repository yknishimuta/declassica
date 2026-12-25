(* Mathematical groundwork for a non-Image relation-generalized motive.
   Unlike literal set extensional identity, Forall2 eq on finite lists
   admits an explicit constructive equality proof. No new transformer
   for Forall2_ind is claimed here. *)
From Coq Require Import Lists.List.
From B22 Require Import NativeRewrite.
Section ListTransport.
Context {A:Type}.
Lemma forall2_eq_path (xs ys:list A) : Forall2 (@eq A) xs ys -> xs=ys.
Proof.
 refine (@Forall2_ind A A (@eq A) (fun l r => l = r) eq_refl _ xs ys).
 intros x y l r e _ ih. exact (f_equal2 (@cons A) e ih).
Qed.
Lemma related_list_transport (P:list A->Prop) xs ys :
 Forall2 (@eq A) xs ys -> P xs -> P ys.
Proof. intros h p. exact (eq_ind xs P p ys (forall2_eq_path xs ys h)). Qed.
Lemma related_list_open (P:list A->Prop) (C:Prop) (xs:list A) :
 Stable C ->
 ~~(exists ys, Forall2 (@eq A) ys xs /\ P ys) ->
 (P xs->C) -> C.
Proof.
 intros st nne k. apply st. intro nc. apply nne.
 intros [ys [r py]]. apply nc. apply k.
 exact (related_list_transport P ys xs r py).
Qed.
End ListTransport.
Print Assumptions forall2_eq_path.
Print Assumptions related_list_transport.
Print Assumptions related_list_open.
