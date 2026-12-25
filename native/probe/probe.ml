open Ltac2_plugin

let verify predicate label =
  if not predicate then CErrors.user_err Pp.(str ("NATIVE_PROBE_" ^ label))

let inspect closed assumed axiom poly goal =
  let sigma = Proofview.Goal.sigma goal in
  let env = Environ.set_universes (Evd.universes sigma) (Proofview.Goal.env goal) in
  let flags = Environ.typing_flags env in
  verify (flags.check_guarded && flags.check_positive && flags.check_universes) "FLAGS";
  let constant term =
    match Constr.kind (EConstr.to_constr ~abort_on_undefined_evars:true sigma term) with
    | Constr.Const (name, instance) -> name, instance
    | _ -> CErrors.user_err Pp.(str "NATIVE_PROBE_CONSTANT")
  in
  let closed, instance = constant closed in
  let assume_name, _ = constant assumed in
  let axiom_name, _ = constant axiom in
  let poly, poly_instance = constant poly in
  let decl = Environ.lookup_constant closed env in
  let name = Names.KerName.to_string (Names.Constant.canonical closed) in
  verify (String.equal name "Probe.Source.closed_identity") "CANONICAL";
  verify (UVars.Instance.is_empty instance) "MONOMORPHIC_INSTANCE";
  verify (not (UVars.Instance.is_empty poly_instance)) "POLYMORPHIC_INSTANCE";
  verify (not (UVars.AbstractContext.is_empty
    (Environ.universes_of_global env (Names.GlobRef.ConstRef poly)))) "POLYMORPHIC_CONTEXT";
  let body =
    match decl.Declarations.const_body with
    | Declarations.OpaqueDef opaque -> fst (Global.force_proof (Library.indirect_accessor [@alert "-deprecated"]) opaque)
    | _ -> CErrors.user_err Pp.(str "NATIVE_PROBE_OPACITY")
  in
  verify (Vars.closed0 body) "CLOSED";
  verify (Conversion.conv env (Typeops.infer env body).Environ.uj_type decl.const_type = Ok ()) "TYPE";
  (match Constr.kind body with
   | Constr.Lambda (annot, typ, term) ->
     verify (Sorts.relevance_equal Sorts.Relevant annot.Context.binder_relevance) "RELEVANCE";
     let context = Environ.push_rel (Context.Rel.Declaration.LocalAssum (annot, typ)) env in
     verify (Conversion.conv context (Typeops.infer context term).Environ.uj_type typ = Ok ()) "CONTEXT"
   | _ -> CErrors.user_err Pp.(str "NATIVE_PROBE_LAMBDA"));
  let globals name = Assumptions_api.objects env (Names.GlobRef.ConstRef name) in
  verify (Printer.ContextObjectMap.is_empty (globals closed)) "CLOSED_ASSUMPTIONS";
  (match Printer.ContextObjectMap.bindings (globals assume_name) with
   | [Printer.Axiom (Printer.Constant observed, _), _] ->
     verify (Names.KerName.equal (Names.Constant.canonical observed)
               (Names.Constant.canonical axiom_name)) "AXIOM_IDENTITY"
   | _ -> CErrors.user_err Pp.(str "NATIVE_PROBE_AXIOM_TRANSITIVE"));
  Feedback.msg_notice Pp.(str "DECLASSICA_NATIVE_PROBE_PASS")

let () =
  let open Tac2ffi in
  let open Tac2externals in
  define Tac2expr.{ mltac_plugin = "declassica_probe.plugin"; mltac_tactic = "inspect" }
    (constr @-> constr @-> constr @-> constr @-> gret unit) inspect
