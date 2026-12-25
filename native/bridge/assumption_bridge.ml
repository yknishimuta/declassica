(* Separate narrow plugin: don't invalidate B22 term adapter dependents. *)
open Names
open Ltac2_plugin
open Tac2ffi
open Tac2externals
let name s = Tac2expr.{mltac_plugin="declassica_b22.assumptions";mltac_tactic=s}
let closed_references env r =
  if not (Vars.closed0 r) then CErrors.user_err Pp.(str "ASSUMPTIONS_OPEN_EVIDENCE");
  let refs = ref GlobRef.Set_env.empty in
  let remaining = ref 36000 in
  let rec visit t =
    decr remaining;
    if !remaining < 0 then CErrors.user_err Pp.(str "ASSUMPTIONS_EVIDENCE_BUDGET");
    let add r = refs := GlobRef.Set_env.add r !refs in
    (match Constr.kind t with
     | Constr.Const (k,_) -> add (GlobRef.ConstRef k)
     | Constr.Ind (i,_) -> add (GlobRef.IndRef i)
     | Constr.Construct (c,_) -> add (GlobRef.ConstructRef c)
     | Constr.Case (ci,_,_,_,_,_,_) -> add (GlobRef.IndRef ci.ci_ind)
     | Constr.Proj (p,_,_) -> add (GlobRef.IndRef (Projection.inductive p))
     | Constr.Var v -> add (GlobRef.VarRef v)
     | _ -> ());
    Constr.iter visit t
  in
  visit r;
  visit (Typeops.infer env r).Environ.uj_type;
  GlobRef.Set_env.elements !refs

let native_assumptions evidence root g =
  let env = Proofview.Goal.env g in
  let sigma = Proofview.Goal.sigma g in
  let r = EConstr.to_constr ~abort_on_undefined_evars:true sigma root in
  let refs = if evidence then
    closed_references (Environ.set_universes (Evd.universes sigma) env) r
  else match Constr.kind r with
    | Constr.Const (k,_) -> [GlobRef.ConstRef k]
    | _ -> CErrors.user_err Pp.(str "ASSUMPTIONS_EXPECTED_CONSTANT")
  in
  let st = Conv_oracle.get_transp_state (Environ.oracle env) in
  let theory, rows = Assumptions.assumptions (Library.indirect_accessor [@alert "-deprecated"]) st refs in
  if theory.Printer.has_impredicative_set || theory.has_rewrite_rules || theory.has_type_in_type then
    CErrors.user_err Pp.(str "UNSAFE_ASSUMPTION_THEORY");
  Printer.ContextObjectMap.fold (fun obj _ acc ->
    let row = match obj with
      | Printer.Axiom (Printer.Constant k,_) ->
          ("AXIOM_CONSTANT",KerName.to_string (Constant.canonical k),Some k)
      | Printer.Axiom (Printer.Positive m,_) ->
          ("UNSAFE_POSITIVITY",KerName.to_string (MutInd.canonical m),None)
      | Printer.Axiom (Printer.IndicesNotMattering m,_) ->
          let key = KerName.to_string (MutInd.canonical m) in
          if not (Environ.indices_matter env) && String.equal key "Corelib.Init.Logic.eq" then
            ("SOURCE_CORELIB_EQ_INDEX_POLICY",key,None)
          else CErrors.user_err Pp.(str "UNSAFE_DEPENDENT_INDICES")
      | Printer.Axiom (Printer.UIP m,_) ->
          ("UIP",KerName.to_string (MutInd.canonical m),None)
      | Printer.Axiom (Printer.Guarded _,_) -> ("UNSAFE_GUARD","",None)
      | Printer.Axiom (Printer.TypeInType _,_) -> ("UNSAFE_UNIVERSE","",None)
      | Printer.Variable id -> ("SECTION_VARIABLE",Id.to_string id,None)
      | Printer.Opaque k -> ("OPAQUE_DEPENDENCY",KerName.to_string (Constant.canonical k),Some k)
      | Printer.Transparent k -> ("TRANSPARENT_DEPENDENCY",KerName.to_string (Constant.canonical k),Some k)
    in row::acc) rows []
let () =
  define (name "assumptions") (constr @-> gret (list (triple string string (option constant)))) (native_assumptions false);
  define (name "evidence_assumptions")
    (constr @-> gret (list (triple string string (option constant)))) (native_assumptions true)
