(* B22: first native port of B18's negative-existence continuation route.
   Generic over actual source term, exact ex_ind/NNPP heads, explicit stable
   continuation. No theorem-name dispatch or replacement of complete proofs. *)
From Coq Require Import Logic.Classical_Prop.
From Ltac2 Require Import Ltac2 Constr List Array Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeBridge.NativeBridge ContextIndex.ContextIndex.

Definition Stable (C : Prop) : Prop := ~~C -> C.
Definition open_nn (A : Type) (P : A -> Prop) (C : Prop)
  (s : Stable C) (e : ~~(exists a, P a)) (branch : forall a, P a -> C) : C.
Proof.
  apply s. intro nc. apply e. intros [a pa]. exact (nc (branch a pa)).
Qed.
Print Assumptions open_nn.

Module NativeRewrite.
Ltac2 Type trace := [ Transport (path, path, path) ].
Ltac2 constant_of t := match t with IRConst c _ => c | _ => reject "EXPECTED_NATIVE_CONSTANT" end.
Ltac2 native t := decode (Ref.ref 12000) t.
Ltac2 is_const k t :=
  match t with IRConst c _ => Constant.equal c k | _ => false end.
Ltac2 equal_ir ctx a b limit := context_term_conv (kernel_context ctx limit) (encode (Ref.ref limit) a) (encode (Ref.ref limit) b) limit.
Ltac2 required_stability ctx stable c limit :=
  let wanted := IRApp stable [|c|] in
  let rec loop ctx' i acc :=
    match ctx' with
    | [] => acc
    | fr::rest =>
      let ty := native (ty_at ctx (IRRel i) limit) in
      let acc := if types_conv ctx ty wanted limit then (i,frame_id fr)::acc else acc in
      loop rest (Int.add i 1) acc
    end in
  match loop ctx 1 [] with
  | [(i,p)] => (IRRel i,p)
  | [] => reject "STABILITY_EVIDENCE_MISSING"
  | _ => reject "STABILITY_EVIDENCE_AMBIGUOUS"
  end.
Ltac2 rec rewrite_ir limit fuel nnpp ei exi stable opener traces p q ctx t :=
  tick fuel;
  let same_child := fun i x => rewrite_ir limit fuel nnpp ei exi stable opener traces (i::p) (i::q) ctx x in
  let down := fun i f x => rewrite_ir limit fuel nnpp ei exi stable opener traces (i::p) (i::q) (f::ctx) x in
  let arr := fun k a => Array.mapi (fun i x => rewrite_ir limit fuel nnpp ei exi stable opener traces (i::k::p) (i::k::q) ctx x) a in
  let general_app := fun h a =>
    IRApp (same_child 0 h) (Array.mapi (fun i x => same_child (Int.add 1 i) x) a) in
  match t with
  | IRLam n r ty b => IRLam n r ty (down 1 (BindFrame p n r ty) b)
  | IRLet n r ty v b => IRLet n r ty v (down 2 (LetFrame p n r ty v) b)
  | IRProd _ _ _ _ => t (* types preserved, no rewriting under type binders *)
  | IRCast a k ty => IRCast (same_child 0 a) k ty
  | IRApp h a =>
    if is_const ei h then
      (if Int.equal (Array.length a) 5 then
        let a0 := Array.get a 0 in let pred := Array.get a 1 in let goal := Array.get a 2 in
        let handler := Array.get a 3 in let producer := Array.get a 4 in
        match producer with
        | IRApp neg na =>
          if is_const nnpp neg then
            (if Int.equal (Array.length na) 2 then
              let target := Array.get na 0 in let evidence := Array.get na 1 in
              (* Match actual existence predicate and domain, not the spelling. *)
              (match target with
                | IRApp eh ea =>
                  (match eh with IRInd i _ =>
                      if Ind.equal i exi then () else reject "NEGATIVE_PRODUCER_NOT_EX"
                    | _ => reject "NEGATIVE_PRODUCER_NOT_EX" end);
                  if Int.equal (Array.length ea) 2 then () else reject "EX_PREDICATE_ARITY";
                  if equal_ir ctx a0 (Array.get ea 0) limit then () else reject "EX_CARRIER_DRIFT";
                  if equal_ir ctx pred (Array.get ea 1) limit then () else reject "EX_PREDICATE_DRIFT"
                | _ => reject "NEGATIVE_PRODUCER_NOT_EX" end);
              let prod_ty := native (checked_type ctx producer limit) in
              if types_conv ctx prod_ty target limit then () else reject "NEGATIVE_PRODUCER_TYPE_DRIFT";
              let (s,origin) := required_stability ctx stable goal limit in
              (* New app children: handler old /4 -> new /6;
                 original negative evidence old /5/2 -> new /5. *)
              let b := rewrite_ir limit fuel nnpp ei exi stable opener traces (4::p) (6::q) ctx handler in
              let e := rewrite_ir limit fuel nnpp ei exi stable opener traces (2::5::p) (5::q) ctx evidence in
              let out := IRApp opener [|a0;pred;goal;s;e;b|] in
              let old_ty := native (checked_type ctx t limit) in
              let new_ty := native (checked_type ctx out limit) in
              if types_conv ctx old_ty new_ty limit then () else reject "REGION_RESULT_TYPE_DRIFT";
              Ref.set traces (Transport p q origin :: Ref.get traces);
              out
             else reject "NNPP_ARITY")
          else general_app h a
        | _ => general_app h a
        end
       else reject "REWRITE_EX_IND_ARITY")
    else general_app h a
  | IRCase ci pred rel inv scr arms =>
    (* No change to predicate or scrutinee: only proof branch rewriting. *)
    IRCase ci pred rel inv scr (arr 3 arms)
  | IRFix _ _ _ _ => reject "REWRITE_RECURSIVE_UNSUPPORTED"
  | IRCoFix _ _ _ => reject "REWRITE_RECURSIVE_UNSUPPORTED"
  | IRProj _ _ _ => t
  | IRArray _ _ _ _ => t
  | _ => t
  end.
Ltac2 contains_constant k t limit :=
  let r := Ref.ref false in
  walk (Ref.ref limit) (fun _ _ t => if is_const k t then Ref.set r true else ()) [] [] t;
  Ref.get r.
Ltac2 check_readback t traces opener limit :=
  let actual := Ref.ref [] in
  let k := constant_of opener in
  walk (Ref.ref limit) (fun p ctx t =>
    match t with
      | IRApp h a =>
        if is_const k h then
          (if Int.equal (Array.length a) 6 then () else reject "READBACK_OPEN_ARITY";
           match Array.get a 3 with
           | IRRel i =>
             (match origin ctx i with Some o => Ref.set actual ((p,o)::Ref.get actual)
                | None => reject "READBACK_STABILITY_ORIGIN" end)
           | _ => reject "READBACK_STABILITY_NOT_REL" end)
        else ()
      | _ => () end) [] [] t;
  if Int.equal (List.length traces) (List.length (Ref.get actual)) then () else reject "READBACK_SITE_COUNT";
  (* Source origin may be an ancestor root path. For nested rewrites the
     selected stability variable must be from the common outer context.
     Reject if path has moved, rather than infer aliasing. *)
  List.iter (fun tr => match tr with Transport p q o =>
    if List.exist (fun pair => let (q',o') := pair in
      if same_path q q' then same_path o o' else false) (Ref.get actual) then
      Message.print (Message.concat (Message.of_string "TRANSPORT ")
        (Message.concat (path_message p) (Message.concat (Message.of_string " -> ")
          (Message.concat (path_message q) (Message.concat (Message.of_string " stability=") (path_message o))))))
    else reject "READBACK_SITE_ORIGIN_DRIFT" end) traces.
Ltac2 transform root limit :=
  let t := native root in
  let _ := rebuild_checked t limit in
  let nnpp := constant_of (native constr:(@NNPP)) in
  let ei := ex_ind_const () in
  let exi := match native constr:(@ex) with IRInd i _ => i | _ => reject "EX_REF_DRIFT" end in
  let stable := native constr:(@Stable) in let opener := native constr:(@open_nn) in
  let tr := Ref.ref [] in
  let out := rewrite_ir limit (Ref.ref limit) nnpp ei exi stable opener tr [] [] [] t in
  let traces := Ref.get tr in
  if Int.equal (List.length traces) 0 then reject "NO_SUPPORTED_REWRITE" else ();
  if contains_constant nnpp out limit then reject "NNPP_REMAINS" else ();
  if contains_constant (constant_of (native constr:(@classic))) out limit then reject "CLASSIC_REMAINS" else ();
  let c := rebuild_checked out limit in
  if context_conv [] (Constr.type root) (Constr.type c) limit then () else reject "ROOT_TYPE_DRIFT";
  let actual := native c in
  check_readback actual traces opener limit;
  Message.print (Message.concat (Message.of_string "NATIVE_REWRITE_SITES ") (Message.of_int (List.length traces)));
  c.
End NativeRewrite.
