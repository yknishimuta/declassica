(* B21 typed envelope prototype for actual existential elimination sites.
   It does not transform a proof, prove stability, or infer every subterm type. *)
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR.
Import NativeIR.NativeIR.
Module ScopedSites.
Ltac2 Type path := int list.
(* Paths stored in reverse internally. IDs are local to a root and its exact
   structural snapshot. Never use binder names or object hashes as site IDs. *)
Ltac2 Type frame := [
| BindFrame (path, ident option, Constr.Binder.relevance, term)
| LetFrame (path, ident option, Constr.Binder.relevance, term, term)
].
Ltac2 Type site := [
| Site (path, string, path list, path option, path option list, constr, constr)
].
Ltac2 frame_id f :=
  match f with BindFrame p _ _ _ => p | LetFrame p _ _ _ _ => p end.
Ltac2 origin ctx i :=
  if Int.le 1 i then
    match List.nth_opt ctx (Int.sub i 1) with
    | Some f => Some (frame_id f)
    | None => reject "SITE_DANGLING_REL"
    end
  else reject "SITE_INVALID_REL".
Ltac2 rec head_origin ctx t :=
  match t with
  | IRRel i => origin ctx i
  | IRApp h _ => head_origin ctx h
  | IRCast h _ _ => head_origin ctx h
  | _ => None
  end.
Ltac2 argument_origins ctx p :=
  match p with
  | IRApp _ a => Array.to_list (Array.map (fun t =>
      match t with IRRel i => origin ctx i | _ => None end) a)
  | _ => []
  end.
Ltac2 close ctx t :=
  List.fold_left (fun t f =>
    match f with
    | BindFrame _ n r ty => IRLam n r ty t
    | LetFrame _ n r ty a => IRLet n r ty a t
    end) t ctx.
Ltac2 checked_envelope ctx t maxnodes :=
  let closed := rebuild_checked (close ctx t) maxnodes in
  let ty := Constr.type closed in
  let ty' := rebuild_checked (decode (Ref.ref maxnodes) ty) maxnodes in
  if Constr.equal ty ty' then ty' else reject "SITE_ENVELOPE_TYPE_DRIFT".
Ltac2 ex_case_info () :=
  match Constr.Unsafe.kind constr:(@ex) with
  | Constr.Unsafe.Ind ind _ => Constr.Unsafe.case ind
  | _ => reject "EX_KERNEL_REFERENCE_DRIFT"
  end.
Ltac2 ex_ind_const () :=
  match Constr.Unsafe.kind constr:(@ex_ind) with
  | Constr.Unsafe.Constant k _ => k
  | _ => reject "EX_IND_KERNEL_REFERENCE_DRIFT"
  end.
Ltac2 rec visit (limit : int) (fuel : int ref) (remaining_sites : int ref)
    (ci : Constr.Unsafe.case) (ei : constant) (result : site list ref)
    (p : path) (ctx : frame list) (t : term) :=
  tick fuel;
  let record := fun kind producer =>
    let n := Ref.get remaining_sites in
    if Int.le n 0 then reject "BUDGET_SITE_COUNT" else Ref.set remaining_sites (Int.sub n 1);
    let ty := checked_envelope ctx t limit in
    let producer_ty := checked_envelope ctx producer limit in
    let s := Site p kind (List.map frame_id ctx)
                 (head_origin ctx producer) (argument_origins ctx producer) ty producer_ty in
    Ref.set result (s :: Ref.get result) in
  let w := fun i child => visit limit fuel remaining_sites ci ei result (i::p) ctx child in
  let down := fun i f child => visit limit fuel remaining_sites ci ei result (i::p) (f::ctx) child in
  let arr := fun tag a =>
    Array.iteri (fun i child => visit limit fuel remaining_sites ci ei result (i::tag::p) ctx child) a in
  match t with
  | IRProd n r ty b => w 0 ty; down 1 (BindFrame p n r ty) b
  | IRLam n r ty b => w 0 ty; down 1 (BindFrame p n r ty) b
  | IRLet n r ty a b => w 0 ty; w 1 a; down 2 (LetFrame p n r ty a) b
  | IRCast a _ ty => w 0 a; w 1 ty
  | IRApp f a =>
      (match f with
       | IRConst c _ =>
           if Constant.equal c ei then
             (* ex_ind A P Q handler evidence *)
             (if Int.equal (Array.length a) 5 then record "ex_ind" (Array.get a 4)
              else reject "UNSUPPORTED_EX_IND_ARITY")
           else ()
       | _ => ()
       end);
      w 0 f; Array.iteri (fun i child => w (Int.add 1 i) child) a
  | IRCase info pred _ inv scr arms =>
      (if Constr.Unsafe.Case.equal info ci then record "ex_case" scr else ());
      w 0 pred; w 1 scr;
      (match inv with None => () | Some a => arr 2 a end);
      arr 3 arms
  | IRProj _ _ a => w 0 a
  | IRArray _ a def ty => w 0 def; w 1 ty; arr 2 a
  (* recursive mutual binder telescope typing requires a separate contract;
     don't silently skip potentially relevant sites in recursive bodies. *)
  | IRFix _ _ _ _ => reject "SITE_RECURSIVE_CONTEXT_UNSUPPORTED"
  | IRCoFix _ _ _ => reject "SITE_RECURSIVE_CONTEXT_UNSUPPORTED"
  | _ => ()
  end.
Ltac2 collect (root : constr) (limit : int) (site_limit : int) :=
  let t := decode (Ref.ref limit) root in
  let checked := rebuild_checked t limit in
  if Constr.equal root checked then () else reject "SITE_ROOT_DRIFT";
  let r := Ref.ref [] in
  visit limit (Ref.ref limit) (Ref.ref site_limit) (ex_case_info ()) (ex_ind_const ()) r [] [] t;
  List.rev (Ref.get r).
Ltac2 same_path a b := List.equal Int.equal a b.
Ltac2 rec prefix a b :=
  match a with
  | [] => true
  | h::t => match b with [] => false | h'::t' =>
      if Int.equal h h' then prefix t t' else false end
  end.
Ltac2 ancestor a b := prefix (List.rev a) (List.rev b).
Ltac2 path_message p :=
  List.fold_left (fun acc n => Message.concat acc (Message.concat (Message.of_string "/") (Message.of_int n)))
     (Message.of_string "root") (List.rev p).
Ltac2 opt_message p :=
  match p with Some p => path_message p | None => Message.of_string "non-direct" end.
Ltac2 print_site s :=
  match s with Site p k ctx producer args ty producer_ty =>
  let m := Message.concat (Message.of_string k) (Message.concat (Message.of_string " ") (path_message p)) in
  let m := Message.concat m (Message.concat (Message.of_string " producer=") (opt_message producer)) in
  let m := List.fold_left (fun a x => Message.concat a (Message.concat (Message.of_string " arg=") (opt_message x))) m args in
  let m := Message.concat m (Message.concat (Message.of_string " depth=") (Message.of_int (List.length ctx))) in
  Message.print m;
  Message.print (Message.concat (Message.of_string "ENVELOPE_TYPE ") (Message.of_constr ty));
  Message.print (Message.concat (Message.of_string "PRODUCER_TYPE ") (Message.of_constr producer_ty)) end.
End ScopedSites.
