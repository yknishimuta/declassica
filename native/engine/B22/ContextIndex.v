(* B22: direct kernel typing of open subterms in the real rel telescope.
   Reuse B21's native carrier and path/binder model; not a general CIC theorem. *)
From Ltac2 Require Import Ltac2 Constr List Array Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge.
Import NativeIR.NativeIR ScopedSites.ScopedSites NativeBridge.NativeBridge.
Module ContextIndex.
Ltac2 kernel_context ctx limit :=
  List.map (fun f =>
    match f with
    | BindFrame _ n r ty =>
        (Constr.Binder.unsafe_make n r (encode (Ref.ref limit) ty), None)
    | LetFrame _ n r ty value =>
        (Constr.Binder.unsafe_make n r (encode (Ref.ref limit) ty), Some (encode (Ref.ref limit) value))
    end) ctx.
Ltac2 ty_at ctx t limit :=
  context_type (kernel_context ctx limit) (encode (Ref.ref limit) t) limit.
Ltac2 types_conv ctx a b limit :=
  context_conv (kernel_context ctx limit) (encode (Ref.ref limit) a) (encode (Ref.ref limit) b) limit.
Ltac2 close_type ctx ty :=
  List.fold_left (fun ty f =>
    match f with
    | BindFrame _ n r t => IRProd n r t ty
    | LetFrame _ n r t v => IRLet n r t v ty
    end) ty ctx.
Ltac2 checked_type ctx t limit :=
  let native_ty := ty_at ctx t limit in
  let ir_ty := decode (Ref.ref limit) native_ty in
  validate_scope (List.length ctx) (Ref.ref limit) ir_ty;
  let closed_ty := rebuild_checked (close_type ctx ir_ty) limit in
  let envelope_ty := checked_envelope ctx t limit in
  if context_conv [] closed_ty envelope_ty limit then native_ty
  else reject "CONTEXT_ENVELOPE_MISMATCH".

(* NativeIR exposes the case telescopes as ordinary lambdas and lets.
   Branch paths match the independent inventory and readback visitor. *)
Ltac2 map_case_arms p q arms f :=
  Array.mapi (fun i arm => f (i::3::p) (i::3::q) arm) arms.

(* Structural visitor processes actual B21 IR using identical path scheme.
   Recursive contexts are deliberately excluded until a separate contract. *)
Ltac2 rec walk (fuel : int ref) (f : path -> frame list -> term -> unit)
    (p : path) (ctx : frame list) (t : term) :=
  tick fuel; f p ctx t;
  let w := fun i x => walk fuel f (i::p) ctx x in
  let d := fun i fr x => walk fuel f (i::p) (fr::ctx) x in
  let arr := fun k a => Array.iteri (fun i x => walk fuel f (i::k::p) ctx x) a in
  match t with
  | IRProd n r ty b => w 0 ty; d 1 (BindFrame p n r ty) b
  | IRLam n r ty b => w 0 ty; d 1 (BindFrame p n r ty) b
  | IRLet n r ty v b => w 0 ty; w 1 v; d 2 (LetFrame p n r ty v) b
  | IRCast a _ ty => w 0 a; w 1 ty
  | IRApp h a => w 0 h; Array.iteri (fun i x => w (Int.add 1 i) x) a
  | IRCase _ pred _ inv scr arms =>
      w 0 pred; w 1 scr; (match inv with None => () | Some a => arr 2 a end); arr 3 arms
  | IRProj _ _ a => w 0 a
  | IRArray _ a def ty => w 0 def; w 1 ty; arr 2 a
  | IRFix _ _ _ _ => reject "CONTEXT_INDEX_RECURSIVE_UNSUPPORTED"
  | IRCoFix _ _ _ => reject "CONTEXT_INDEX_RECURSIVE_UNSUPPORTED"
  | _ => ()
  end.
Ltac2 Type typed_site := [ TypedSite (path, path list, path option, path option list, constr, constr) ].
Ltac2 collect_types root limit site_limit :=
  let t := decode (Ref.ref limit) root in
  let validated := rebuild_checked t limit in
  if Constr.equal root validated then () else reject "CONTEXT_ROOT_DRIFT";
  let ci := ex_case_info () in let ei := ex_ind_const () in
  let res := Ref.ref [] in let count := Ref.ref site_limit in
  let add := fun p ctx t producer =>
    let n := Ref.get count in
    if Int.le n 0 then reject "BUDGET_CONTEXT_SITES" else Ref.set count (Int.sub n 1);
    let ty := checked_type ctx t limit in
    let pty := checked_type ctx producer limit in
    Ref.set res (TypedSite p (List.map frame_id ctx) (head_origin ctx producer)
        (argument_origins ctx producer) ty pty :: Ref.get res);
    Message.print (Message.concat (Message.of_string "CONTEXT_SITE ")
      (Message.concat (path_message p) (Message.concat (Message.of_string " depth=") (Message.of_int (List.length ctx))))) in
  walk (Ref.ref limit) (fun p ctx t =>
    match t with
    | IRCase info _ _ _ scr _ => if Constr.Unsafe.Case.equal info ci then add p ctx t scr else ()
    | IRApp h a =>
        (match h with IRConst c _ =>
           if Constant.equal c ei then
             (if Int.equal (Array.length a) 5 then add p ctx t (Array.get a 4)
              else reject "CONTEXT_EX_IND_ARITY")
           else ()
         | _ => () end)
    | _ => () end) [] [] t;
  List.rev (Ref.get res).
End ContextIndex.
