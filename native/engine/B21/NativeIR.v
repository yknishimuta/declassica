(* B21 native structural carrier; Coq 8.20.1 Ltac2 prototype.
   Native handles are process-local: do NOT serialize them as names or strip
   universe instances/relevance. No logical declarations or axioms. *)
From Ltac2 Require Import Ltac2 Constr Control Array Int Ref.
Module NativeIR.
Ltac2 Type rec term := [
| IRRel (int)
| IRSort (sort)
| IRConst (constant, instance)
| IRInd (inductive, instance)
| IRCtor (constructor, instance)
| IRCast (term, cast, term)
| IRProd (ident option, Constr.Binder.relevance, term, term)
| IRLam (ident option, Constr.Binder.relevance, term, term)
| IRLet (ident option, Constr.Binder.relevance, term, term, term)
| IRApp (term, term array)
| IRCase (Constr.Unsafe.case, term, Constr.Binder.relevance, term array option, term, term array)
| IRFix (int array, int, (ident option * Constr.Binder.relevance * term) array, term array)
| IRCoFix (int, (ident option * Constr.Binder.relevance * term) array, term array)
| IRProj (projection, Constr.Binder.relevance, term)
| IRUint (uint63)
| IRFloat (float)
| IRString (pstring)
| IRArray (instance, term array, term, term)
].
Ltac2 reject (s : string) := Control.throw (Invalid_argument (Some (Message.of_string s))).
Ltac2 tick (fuel : int ref) :=
  let n := Ref.get fuel in
  if Int.le n 0 then reject "BUDGET_NATIVE_NODES" else Ref.set fuel (Int.sub n 1).
Ltac2 rec decode (fuel : int ref) (c : constr) : term :=
  tick fuel;
  let d := decode fuel in
  let db := fun b => (Constr.Binder.name b, Constr.Binder.relevance b, d (Constr.Binder.type b)) in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Rel i => IRRel i
  | Constr.Unsafe.Sort s => IRSort s
  | Constr.Unsafe.Constant c u => IRConst c u
  | Constr.Unsafe.Ind c u => IRInd c u
  | Constr.Unsafe.Constructor c u => IRCtor c u
  | Constr.Unsafe.Cast t k ty => IRCast (d t) k (d ty)
  | Constr.Unsafe.Prod b t => IRProd (Constr.Binder.name b) (Constr.Binder.relevance b) (d (Constr.Binder.type b)) (d t)
  | Constr.Unsafe.Lambda b t => IRLam (Constr.Binder.name b) (Constr.Binder.relevance b) (d (Constr.Binder.type b)) (d t)
  | Constr.Unsafe.LetIn b v t => IRLet (Constr.Binder.name b) (Constr.Binder.relevance b) (d (Constr.Binder.type b)) (d v) (d t)
  | Constr.Unsafe.App f a => IRApp (d f) (Array.map d a)
  | Constr.Unsafe.Case ci pr inv scr arms =>
    let (p,r) := pr in
    let ix := match inv with
      | Constr.Unsafe.NoInvert => None
      | Constr.Unsafe.CaseInvert a => Some (Array.map d a)
      end in
    IRCase ci (d p) r ix (d scr) (Array.map d arms)
  | Constr.Unsafe.Fix recargs selected bs body => IRFix (Array.copy recargs) selected (Array.map db bs) (Array.map d body)
  | Constr.Unsafe.CoFix selected bs body => IRCoFix selected (Array.map db bs) (Array.map d body)
  | Constr.Unsafe.Proj p r c => IRProj p r (d c)
  | Constr.Unsafe.Uint63 u => IRUint u
  | Constr.Unsafe.Float u => IRFloat u
  | Constr.Unsafe.String u => IRString u
  | Constr.Unsafe.Array u a def ty => IRArray u (Array.map d a) (d def) (d ty)
  | Constr.Unsafe.Var _ => reject "UNSUPPORTED_NAMED_LOCAL_OR_SECTION_VARIABLE"
  | Constr.Unsafe.Meta _ => reject "UNSUPPORTED_META"
  | Constr.Unsafe.Evar _ _ => reject "UNSUPPORTED_EVAR"
  end.

(* Validate lexical depth from decoded binders. The Ltac2 Case interface gives
   predicate/arms as native terms, retaining their expanded binder structure.
   Scope traversal treats them as such, not as a guessed count of pattern vars.
   Native closedn and Unsafe.check are independent final gates. *)
Ltac2 rec validate_scope (depth : int) (fuel : int ref) (t : term) :=
  tick fuel;
  let v := validate_scope depth fuel in
  let under := validate_scope (Int.add depth 1) fuel in
  let vb := fun bs => Array.iter (fun b => let (_,_,ty) := b in v ty) bs in
  match t with
  | IRRel i => if Int.le 1 i then (if Int.le i depth then () else reject "DANGLING_REL") else reject "INVALID_REL"
  | IRProd _ _ ty b => v ty; under b
  | IRLam _ _ ty b => v ty; under b
  | IRLet _ _ ty a b => v ty; v a; under b
  | IRCast a _ ty => v a; v ty
  | IRApp f a => v f; Array.iter v a
  | IRCase _ p _ ix s a =>
      v p; (match ix with None => () | Some xs => Array.iter v xs end); v s; Array.iter v a
  | IRFix _ _ bs a => vb bs; Array.iter (validate_scope (Int.add depth (Array.length bs)) fuel) a
  | IRCoFix _ bs a => vb bs; Array.iter (validate_scope (Int.add depth (Array.length bs)) fuel) a
  | IRProj _ _ a => v a
  | IRArray _ a def ty => Array.iter v a; v def; v ty
  | _ => ()
  end.

Ltac2 rec encode (fuel : int ref) (t : term) : constr :=
  tick fuel;
  let e := encode fuel in
  let binder := fun n r ty => Constr.Binder.unsafe_make n r (e ty) in
  let eb := fun b => let (n,r,ty) := b in binder n r ty in
  let k := match t with
  | IRRel i => Constr.Unsafe.Rel i
  | IRSort s => Constr.Unsafe.Sort s
  | IRConst c u => Constr.Unsafe.Constant c u
  | IRInd c u => Constr.Unsafe.Ind c u
  | IRCtor c u => Constr.Unsafe.Constructor c u
  | IRCast a k ty => Constr.Unsafe.Cast (e a) k (e ty)
  | IRProd n r ty b => Constr.Unsafe.Prod (binder n r ty) (e b)
  | IRLam n r ty b => Constr.Unsafe.Lambda (binder n r ty) (e b)
  | IRLet n r ty a b => Constr.Unsafe.LetIn (binder n r ty) (e a) (e b)
  | IRApp f a => Constr.Unsafe.App (e f) (Array.map e a)
  | IRCase ci p r inv scr a =>
      let inv := match inv with
        | None => Constr.Unsafe.NoInvert
        | Some a => Constr.Unsafe.CaseInvert (Array.map e a)
        end in
      Constr.Unsafe.Case ci (e p,r) inv (e scr) (Array.map e a)
  | IRFix recargs selected bs a => Constr.Unsafe.Fix (Array.copy recargs) selected (Array.map eb bs) (Array.map e a)
  | IRCoFix selected bs a => Constr.Unsafe.CoFix selected (Array.map eb bs) (Array.map e a)
  | IRProj p r a => Constr.Unsafe.Proj p r (e a)
  | IRUint u => Constr.Unsafe.Uint63 u
  | IRFloat u => Constr.Unsafe.Float u
  | IRString u => Constr.Unsafe.String u
  | IRArray u a def ty => Constr.Unsafe.Array u (Array.map e a) (e def) (e ty)
  end in
  Constr.Unsafe.make k.

(* Root types are independently decoded and round-tripped. This is NOT a
   checked type annotation for each subterm in its context. *)
Ltac2 rebuild_checked (t : term) (limit : int) : constr :=
  validate_scope 0 (Ref.ref limit) t;
  let out := encode (Ref.ref limit) t in
  if Constr.Unsafe.is_closed out then () else reject "NATIVE_DANGLING_REL";
  if Constr.has_evar out then reject "NATIVE_EVAR_REMAINS" else ();
  match Constr.Unsafe.check out with
  | Val checked => checked
  | Err _ => reject "NATIVE_TYPE_REJECTED"
  end.
Ltac2 roundtrip (c : constr) (limit : int) : constr :=
  if Constr.Unsafe.is_closed c then () else reject "OPEN_ROOT";
  if Constr.has_evar c then reject "NATIVE_EVAR_REMAINS" else ();
  let ty := Constr.type c in
  let f := Ref.ref limit in
  let t := decode f c in
  let typed := decode (Ref.ref limit) ty in
  let ty' := rebuild_checked typed limit in
  if Constr.equal ty ty' then () else reject "TYPE_ROUNDTRIP_DRIFT";
  let out := rebuild_checked t limit in
  if Constr.equal c out then () else reject "TERM_ROUNDTRIP_DRIFT";
  if Constr.equal ty (Constr.type out) then () else reject "NATIVE_TYPE_DRIFT";
  Message.print (Message.concat (Message.of_string "ROUNDTRIP_NODES ") (Message.of_int (Int.sub limit (Ref.get f))));
  out.
End NativeIR.
