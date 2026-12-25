(* Declassica B22: narrow Coq 8.20.1 adapter. Process-local native handles.
   No declaration mutation, no transparency change, no proof search. *)
open Names
open Declarations
open Ltac2_plugin
open Tac2ffi
open Tac2externals
let name s = Tac2expr.{ mltac_plugin = "declassica_b22.plugin"; mltac_tactic = s }
let error s = CErrors.user_err Pp.(str s)

let kernel_env g =
  let sigma = Proofview.Goal.sigma g in
  let env = Environ.set_universes (Evd.universes sigma) (Proofview.Goal.env g) in
  let f = Environ.typing_flags env in
  if not (f.check_guarded && f.check_positive && f.check_universes) then error "UNSAFE_KERNEL_FLAGS";
  env,sigma

(* The visitor's budget applies to materialized native trees, not to the
   lazy opaque loader or kernel type checker. Outer runner bounds wall time. *)
let scan_closed_names limit c =
  let left = ref limit in
  let rec scan t =
    decr left;
    if !left < 0 then error "BUDGET_NATIVE_TREE";
    (match Constr.kind t with
     | Constr.Var _ -> error "UNSUPPORTED_NAMED_CONTEXT"
     | Constr.Evar _ | Constr.Meta _ -> error "UNSUPPORTED_META_EVAR"
     | _ -> ());
    Constr.iter scan t
  in scan c

let to_kernel sigma x = EConstr.to_constr ~abort_on_undefined_evars:true sigma x

let same_native_decl_type env body typ =
  let j = Typeops.infer env body in
  (* Do not silently use a relevance-adjusted body as a raw getter result. *)
  if not (Constr.equal body j.Environ.uj_val) then error "BODY_KERNEL_ADJUSTMENT";
  match Conversion.conv_leq env j.Environ.uj_type typ with
  | Ok () -> ()
  | Error () -> error "BODY_TYPE_REJECTED"

let inspect root limit g =
  let env, sigma = kernel_env g in
  let r = to_kernel sigma root in
  match Constr.kind r with
  | Constr.Const (k, inst) ->
      let cb = Environ.lookup_constant k env in
      let typ = (Typeops.infer env r).Environ.uj_type in
      let user = KerName.to_string (Constant.user k) in
      let canonical = KerName.to_string (Constant.canonical k) in
      let q,u = UVars.Instance.length inst in
      let metadata = (user,canonical,Printf.sprintf "%d,%d" q u) in
      let ret status body = (status, metadata, (EConstr.of_constr typ, Option.map EConstr.of_constr body)) in
      let body_or_status raw delayed abstract_ctx base =
        if UVars.AbstractContext.size abstract_ctx <> (q,u) then ret "BODY_INSTANCE_MISMATCH" None
        else match delayed with
        | Opaqueproof.PrivatePolymorphic ctx when not (Univ.ContextSet.is_empty ctx) ->
            ret "BODY_PRIVATE_UNIVERSES_UNSUPPORTED" None
        | _ ->
            let b = Vars.subst_instance_constr inst raw in
            if not (Vars.closed0 b) then ret "BODY_OPEN_REL" None
            else (
              scan_closed_names limit b;
              same_native_decl_type env b typ;
              ret base (Some b))
      in
      if not (cb.const_typing_flags.check_guarded && cb.const_typing_flags.check_positive && cb.const_typing_flags.check_universes) then ret "BODY_UNSAFE_DECLARATION_FLAGS" None
      else if cb.const_hyps <> [] then ret "BODY_SECTION_CONTEXT_UNSUPPORTED" None
      else (match cb.const_body with
      | Undef _ -> ret "BODY_AXIOM_OR_PARAMETER" None
      | Primitive _ -> ret "BODY_PRIMITIVE_UNSUPPORTED" None
      | Symbol _ -> ret "BODY_SYMBOL_UNSUPPORTED" None
      | Def raw ->
          let ctx = Declareops.constant_polymorphic_context cb in
          body_or_status raw (Opaqueproof.PrivateMonomorphic ()) ctx "BODY_TRANSPARENT"
      | OpaqueDef o ->
          (* Official lazy opaque table accessor, including module substitution
             and discharge; no delta unfolding. A missing segment is not a theorem. *)
          let fetched =
            try Ok ((Library.indirect_accessor [@alert "-deprecated"]).Global.access_proof o)
            with e when CErrors.noncritical e -> Error ()
          in
          (match fetched with
          | Error () -> ret "BODY_OPAQUE_ACCESS_ERROR" None
          | Ok None -> ret "BODY_OPAQUE_UNAVAILABLE" None
          | Ok (Some (raw, delayed)) ->
              let ctx = Declareops.constant_polymorphic_context cb in
              body_or_status raw delayed ctx "BODY_OPAQUE"))
  | _ -> error "BODY_EXPECTED_GLOBAL_CONSTANT"

let checked_context ctx limit g =
  let env,sigma = kernel_env g in
  if Environ.rel_context env <> [] then error "CONTEXT_NONEMPTY_REL_BASE";
  (* ctx is youngest first, same order as kernel rel_context. *)
  let decl ((annot, ty), value) =
    let a = EConstr.to_binder_annot sigma annot in
    let ty = to_kernel sigma ty in
    scan_closed_names limit ty;
    match value with
    | None -> Context.Rel.Declaration.LocalAssum (a,ty)
    | Some v ->
        let v = to_kernel sigma v in
        scan_closed_names limit v;
        Context.Rel.Declaration.LocalDef (a,v,ty)
  in
  let rels = List.map decl ctx in
  let env', checked = Typeops.check_context env rels in
  (* The context supplied by a validated source should not require correction.
     Use the checked declarations only; reject native adjustment. *)
  let eq_decl a b =
    let open Context.Rel.Declaration in
    match a,b with
    | LocalAssum (a,t), LocalAssum (b,u) ->
        a = b && Constr.equal t u
    | LocalDef (a,v,t), LocalDef (b,w,u) ->
        a = b && Constr.equal v w && Constr.equal t u
    | _ -> false
  in
  if not (List.for_all2 eq_decl rels checked) then error "CONTEXT_KERNEL_ADJUSTMENT";
  env',sigma

let context_type ctx term limit g =
  let env',sigma = checked_context ctx limit g in
  let t = to_kernel sigma term in
  scan_closed_names limit t;
  if not (Vars.closedn (List.length ctx) t) then error "CONTEXT_DANGLING_REL";
  let j = Typeops.infer env' t in
  if not (Constr.equal t j.Environ.uj_val) then error "CONTEXT_TERM_ADJUSTMENT";
  EConstr.of_constr j.Environ.uj_type

let context_conv ctx a b limit g =
  let env,sigma = checked_context ctx limit g in
  let a,b = to_kernel sigma a,to_kernel sigma b in
  List.iter (scan_closed_names limit) [a;b];
  ignore (Typeops.infer_type env a);
  ignore (Typeops.infer_type env b);
  match Conversion.conv env a b with Ok () -> true | Error () -> false

let context_term_conv ctx a b limit g =
  let env,sigma = checked_context ctx limit g in
  let a,b = to_kernel sigma a,to_kernel sigma b in
  List.iter (scan_closed_names limit) [a;b];
  let ja,jb = Typeops.infer env a, Typeops.infer env b in
  if not (Constr.equal ja.Environ.uj_val a && Constr.equal jb.Environ.uj_val b) then
    error "CONTEXT_CONVERSION_ADJUSTMENT";
  match Conversion.conv env ja.Environ.uj_type jb.Environ.uj_type with
  | Error () -> false
  | Ok () -> (match Conversion.conv env a b with Ok () -> true | Error () -> false)

let () =
  let rr = triple string (triple string string string) (pair constr (option constr)) in
  define (name "inspect") (constr @-> int @-> gret rr) inspect;
  let br = binder in
  define (name "context_type")
    (list (pair br (option constr)) @-> constr @-> int @-> gret constr)
    context_type;
  define (name "context_conv")
    (list (pair br (option constr)) @-> constr @-> constr @-> int @-> gret bool) context_conv
  ;
  define (name "context_term_conv")
    (list (pair br (option constr)) @-> constr @-> constr @-> int @-> gret bool)
    context_term_conv
