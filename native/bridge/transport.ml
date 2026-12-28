(* SPDX-License-Identifier: MIT *)
open Names
open Constr
open Ltac2_plugin

let fail code = CErrors.user_err Pp.(str ("NATIVE_" ^ code))
let hex text =
  let out = Buffer.create (String.length text * 2) in
  String.iter (fun ch -> Buffer.add_string out (Printf.sprintf "%02x" (Char.code ch))) text;
  Buffer.contents out

(* JSON text fields use hex UTF-8 so a non-ASCII Rocq identifier never
   becomes an OCaml string escape or executable vernacular. *)
let text s = "\"" ^ hex s ^ "\""
let array values = "[" ^ String.concat "," values ^ "]"
let fields tag children = array (("\"" ^ tag ^ "\"") :: children)
let numbers a = array (Array.to_list (Array.map string_of_int a))
let path global = Libnames.string_of_path (Nametab.path_of_global global)
let identity constant = KerName.to_string (Constant.canonical constant)
let qualified_constant c = text (path (GlobRef.ConstRef c))
let qualified_ind i = text (path (GlobRef.IndRef i))
let qualified_ctor c = text (path (GlobRef.ConstructRef c))
let require condition code = if not condition then fail code
let mono u = require (UVars.Instance.is_empty u) "UNIVERSE_INSTANCE"
let pp value = Pp.string_of_ppcmds value
let level levels value =
  levels := Univ.Level.Set.add value !levels;
  if Univ.Level.is_set value then fields "set" []
  else match Univ.Level.name value with
  | Some global ->
      let library, process, uid = Univ.UGlobal.repr global in
      fields "global" [text (DirPath.to_string library); text process; string_of_int uid]
  | None -> fail "UNIVERSE_LEVEL"
let universe levels value =
  array (List.map (fun (lev, offset) -> array [level levels lev; string_of_int offset])
    (Univ.Universe.repr value))
let quality = function
  | Sorts.Quality.QConstant Sorts.Quality.QProp -> "\"prop\""
  | Sorts.Quality.QConstant Sorts.Quality.QSProp -> "\"sprop\""
  | Sorts.Quality.QConstant Sorts.Quality.QType -> "\"type\""
  | _ -> fail "UNIVERSE_QUALITY"
let instance sigma levels value =
  let qualities, universes = UVars.Instance.to_array value in
  let shown = if UVars.Instance.is_empty value then "" else pp (Printer.pr_universe_instance sigma value) in
  array [array (Array.to_list (Array.map quality qualities));
         array (Array.to_list (Array.map (level levels) universes)); text shown]
let relevance = function
  | Sorts.Relevant -> "1"
  | Sorts.Irrelevant -> fail "BINDER_RELEVANCE"
  | Sorts.RelevanceVar _ -> fail "BINDER_QUALITY"

let quote ?(allow_vars=false) env sigma levels term =
  let fuel = ref 120000 in
  let rec node depth t =
    decr fuel;
    require (!fuel >= 0) "TERM_BUDGET";
    require (depth <= 256) "TERM_DEPTH";
    let go = node (depth + 1) in
    let terms xs = array (Array.to_list (Array.map go xs)) in
    let rel a = relevance a.Context.binder_relevance in
    let annots xs = array (Array.to_list (Array.map rel xs)) in
    match kind t with
    | Rel i -> fields "rel" [string_of_int i]
    | Var id when allow_vars -> fields "var" [text (Id.to_string id)]
    | Sort s when Sorts.is_prop s -> fields "prop" []
    | Sort s when Sorts.is_set s -> fields "set" []
    | Sort (Sorts.Type u as s) ->
        fields "type" [universe levels u; text (pp (Printer.pr_sort ~universes:true sigma s))]
    | Sort _ -> fail "SORT"
    | Const (c,u) -> fields "const" [qualified_constant c; text (identity c); instance sigma levels u]
    | Ind ((m,index as i),u) ->
        fields "ind" [qualified_ind i; text (KerName.to_string (MutInd.canonical m));
                      string_of_int index; instance sigma levels u]
    | Construct (((m,index),ctor as c),u) ->
        fields "ctor" [qualified_ctor c; text (KerName.to_string (MutInd.canonical m));
                       string_of_int index; string_of_int ctor; instance sigma levels u]
    | Prod (a,t,b) -> fields "prod" [rel a; go t; go b]
    | Lambda (a,t,b) -> fields "lambda" [rel a; go t; go b]
    | LetIn (a,v,t,b) -> fields "let" [rel a; go v; go t; go b]
    | App (h,args) -> fields "app" [go h; terms args]
    | Cast (c,kind,t) ->
        let name = match kind with
          | DEFAULTcast -> "default" | VMcast -> "vm" | NATIVEcast -> "native" in
        fields "cast" ["\"" ^ name ^ "\""; go c; go t]
    | Fix (([|argument|],0), ([|binder|],[|typ|],[|body|])) ->
        fields "fix" [string_of_int argument; rel binder; go typ; go body]
    | Fix _ -> fail "MUTUAL_FIXPOINT"
    | CoFix _ -> fail "COFIXPOINT"
    | Case (ci,u,params,((return_binders,predicate),r),NoInvert,scrutinee,branches) ->
        let (mind,ind_index) = ci.ci_ind in
        let packet = (Environ.lookup_mind mind env).Declarations.mind_packets.(ind_index) in
        require (packet.mind_nrealargs = packet.mind_nrealdecls
                 && Array.length return_binders = packet.mind_nrealargs + 1)
          "CASE_LOCAL_DEFINITIONS";
        let branches = Array.mapi (fun i (binders,body) ->
          require (Array.length binders = ci.ci_cstr_nargs.(i)) "CASE_LOCAL_DEFINITIONS";
          array [qualified_ctor (ci.ci_ind,i+1); annots binders; go body]) branches in
        fields "case" [qualified_ind ci.ci_ind; text (KerName.to_string (MutInd.canonical mind));
                       string_of_int ind_index; string_of_int ci.ci_npar; terms params;
                       annots return_binders; relevance r; go predicate; go scrutinee;
                       array (Array.to_list branches); numbers ci.ci_cstr_ndecls;
                       instance sigma levels u]
    | _ -> fail "TERM_SHAPE"
  in
  require (Vars.closed0 term) "OPEN_TERM";
  node 0 term

let kernel g =
  let sigma = Proofview.Goal.sigma g in
  let env = Environ.set_universes (Evd.universes sigma) (Proofview.Goal.env g) in
  let flags = Environ.typing_flags env in
  require (flags.check_universes && flags.check_positive && flags.check_guarded) "UNSAFE_FLAGS";
  env, EConstr.to_constr ~abort_on_undefined_evars:true sigma

(* A bounded source-side graph. Inspect each declaration once, in its own
   kernel environment. Never substitute a dependency's body into a caller. *)
let dependency_graph root g =
  let env, decode = kernel g in
  let root = match kind (decode root) with
    | Const (c,_) -> GlobRef.ConstRef c
    | _ -> fail "EXPECTED_CONSTANT" in
  let key = function
    | GlobRef.ConstRef c -> identity c
    | GlobRef.IndRef (m,i) ->
        Printf.sprintf "%s#%d" (KerName.to_string (MutInd.canonical m)) i
    | GlobRef.ConstructRef ((m,i),j) ->
        Printf.sprintf "%s#%d#%d" (KerName.to_string (MutInd.canonical m)) i j
    | GlobRef.VarRef id -> "variable:" ^ Id.to_string id in
  let seen = Hashtbl.create 257 in
  let queue = Queue.create () in
  let nodes = ref [] and edges = ref [] in
  let fuel = ref 120000 and truncated = ref false in
  let enqueue r =
    let id = key r in
    if not (Hashtbl.mem seen id) then begin
      Hashtbl.add seen id ();
      Queue.add r queue
    end in
  let scan source lane term =
    let refs = ref GlobRef.Set_env.empty in
    let rec walk t =
      if !fuel = 0 then truncated := true else begin
        decr fuel;
        let add r = refs := GlobRef.Set_env.add r !refs in
        (match kind t with
         | Const (c,_) -> add (GlobRef.ConstRef c)
         | Ind (i,_) -> add (GlobRef.IndRef i)
         | Construct (c,_) -> add (GlobRef.ConstructRef c)
         | Case (ci,_,_,_,_,_,_) -> add (GlobRef.IndRef ci.ci_ind)
         | Proj (p,_,_) -> add (GlobRef.IndRef (Projection.inductive p))
         | Var id -> add (GlobRef.VarRef id)
         | _ -> ());
        Constr.iter walk t
      end in
    walk term;
    GlobRef.Set_env.iter (fun dst ->
      edges := fields lane [text (key source); text (key dst)] :: !edges;
      enqueue dst) !refs in
  let public r t = scan r "public_type" t in
  let inspect r =
    let open Declarations in
    match r with
    | GlobRef.ConstRef c ->
        let decl = Environ.lookup_constant c env in
        public r decl.const_type;
        (match decl.const_body with
         | Undef _ -> "assumption"
         | Def body -> scan r "body_term" body; "transparent"
         | OpaqueDef opaque ->
             let body, _ = Global.force_proof (Library.indirect_accessor [@alert "-deprecated"]) opaque in
             scan r "body_term" body; "opaque"
         | _ -> "primitive")
    | GlobRef.IndRef (m,i) ->
        let packet = (Environ.lookup_mind m env).mind_packets.(i) in
        List.iter (function
          | Context.Rel.Declaration.LocalAssum (_,t) -> public r t
          | Context.Rel.Declaration.LocalDef (_,v,t) -> public r t; public r v)
          packet.mind_arity_ctxt;
        "inductive"
    | GlobRef.ConstructRef ((m,i),j) ->
        let packet = (Environ.lookup_mind m env).mind_packets.(i) in
        public r packet.mind_user_lc.(j-1);
        "constructor"
    | GlobRef.VarRef _ -> "section_variable" in
  enqueue root;
  let count = ref 0 in
  while not (Queue.is_empty queue) && !count < 512 && !fuel > 0 do
    let r = Queue.take queue in
    incr count;
    let status =
      try inspect r with
      | e when CErrors.noncritical e -> "unavailable" in
    nodes := fields status [text (key r)] :: !nodes
  done;
  let complete = not (!truncated || not (Queue.is_empty queue)) in
  let payload = fields "native-dependencies-v1"
    [text (key root); string_of_bool complete; array (List.rev !nodes); array (List.rev !edges)] in
  Feedback.msg_notice Pp.(str ("DECLASSICA_NATIVE_DEPENDENCIES " ^ payload))

let check_declaration ?(transparent=false) env root =
  match kind root with
  | Const (name, instance) ->
      mono instance;
      let decl = Environ.lookup_constant name env in
      let flags = decl.Declarations.const_typing_flags in
      require (flags.check_universes && flags.check_positive && flags.check_guarded) "UNSAFE_DECLARATION";
      require (decl.const_hyps = []) "SECTION_CONTEXT";
      require (UVars.Instance.is_empty decl.const_univ_hyps) "SECTION_UNIVERSE_CONTEXT";
      require (UVars.AbstractContext.is_empty
        (Environ.universes_of_global env (GlobRef.ConstRef name))) "UNIVERSE_CONTEXT";
      let body =
        match decl.const_body with
        | Declarations.Def body when transparent -> body
        | Declarations.OpaqueDef opaque ->
            let body, delayed =
              Global.force_proof (Library.indirect_accessor [@alert "-deprecated"]) opaque in
            (match delayed with
             | Opaqueproof.PrivateMonomorphic () -> ()
             | Opaqueproof.PrivatePolymorphic _ -> fail "PRIVATE_UNIVERSE");
            body
        | _ -> fail "NOT_OPAQUE"
      in
      let typ = (Typeops.infer env root).Environ.uj_type in
      if not transparent then
        require (Sorts.is_prop (Typeops.infer_type env typ).Environ.utj_type) "NON_PROP";
      name, typ, body
  | _ -> fail "EXPECTED_CONSTANT"

let inline_helper env body =
  (* Only named proof combinators in the engine's candidate grammar may be
     unfolded. The recursively expanded result still goes through the
     ordinary scope, type, dependency and portability checks. *)
  let portable_helper c =
    List.mem (identity c) [
      "B22.NativeRewrite.open_nn";
      "B22.NativeRewrite.Stable";
      "B23.Bounds.Sample";
      "B23.Bounds.Cover";
      "B23.Bounds.sample";
      "B23.Bounds.grow";
      "B23.Bounds.cover";
      "B23.Bounds.restrict_cover";
      "B23.Bounds.compare";
      "B23.Local.Back";
      "B23.Local.Fwd";
      "B23.Local.zero";
      "B23.Local.add_iso";
      "B23.Local.equal_counts";
      "B23.MapBounds.cover_map";
      "B23.NativeParts.UnboundedCopy";
      "B23.NativeParts.stable_nat_eq";
      "B23.NativeParts.unbounded_copy";
      "B23.NativeParts.gen_refl";
      "B23.NativeParts.gen_copy";
      "B23.NativeParts.gen_open";
      "B23.NativeParts.gen_zero";
      "B23.NativeParts.gen_iso";
      "B23.NativeParts.gen_miss";
      "B24.RegionParts.stable_and";
      "B25.TypedContracts.stable_bool_eq";
      "B26.ListTransportParts.forall2_eq_path";
      "B26.ListTransportParts.related_list_transport";
      "B27.RelationMotive.forall2_eq_refl";
      "B27.RelationMotive.generalized_motive";
      "B27.RelationMotive.generalized_recursor";
      "B31.EvidenceSearch.stable_known";
      "B31.EvidenceSearch.stable_negation";
      "B31.EvidenceSearch.stable_sum_decision";
      "B31.EvidenceSearch.stable_prop_decision";
      "B31.Discovery.stable_classical_case";
      "B31.ConstructiveLemmas.cardinal_list_relation";
      "B31.ConstructiveLemmas.add_cover_from_relation";
      "B75.ListComparison.membership_equivalence_length";
    ]
  in
  let gas = ref 18000 in
  let specialize_case_parameter t =
    match kind t with
    | App (head,args) when Array.length args > 0 ->
        (match kind head with
         | Const (c,instance) when String.equal (identity c) "Stdlib.Lists.List.In" ->
             let decl = Environ.lookup_constant c env in
             require (decl.Declarations.const_hyps = []) "SPECIALIZATION_CONTEXT";
             require (UVars.Instance.is_empty instance) "SPECIALIZATION_UNIVERSE";
             let payload = match decl.Declarations.const_body with
               | Declarations.Def payload -> payload
               | _ -> fail "SPECIALIZATION_TRANSPARENT" in
             require (Vars.closed0 payload) "SPECIALIZATION_OPEN";
             Reduction.beta_appvect payload args
         | _ -> t)
    | _ -> t in
  let rec walk t =
    decr gas;
    require (!gas >= 0) "INLINE_BUDGET";
    match kind t with
    | Case (ci,u,params,predicate,invert,scrutinee,branches) ->
        let params = Array.map (fun param -> specialize_case_parameter (walk param)) params in
        let predicate =
          let ((binders, body), relevance) = predicate in
          ((binders, walk body), relevance) in
        let branches = Array.map (fun (binders, body) -> binders, walk body) branches in
        Constr.mkCase (ci,u,params,predicate,invert,walk scrutinee,branches)
    | App (head,args) ->
        (match kind head with
         | Const (c,instance) when portable_helper c ->
             let decl = Environ.lookup_constant c env in
             require (decl.Declarations.const_hyps = []) "HELPER_CONTEXT";
             let payload =
               match Global.body_of_constant_body
                       (Library.indirect_accessor [@alert "-deprecated"]) decl with
               | Some (term, Opaqueproof.PrivateMonomorphic (), ctx) ->
                   require (UVars.AbstractContext.size ctx = UVars.Instance.length instance)
                     "HELPER_UNIVERSE";
                   Vars.subst_instance_constr instance term
               | Some (term, Opaqueproof.PrivatePolymorphic private_ctx, ctx) ->
                   require (Univ.ContextSet.is_empty private_ctx) "HELPER_PRIVATE_UNIVERSE";
                   require (UVars.AbstractContext.size ctx = UVars.Instance.length instance)
                     "HELPER_UNIVERSE";
                   Vars.subst_instance_constr instance term
               | _ -> fail "HELPER_BODY"
             in
             require (Vars.closed0 payload) "OPEN_HELPER";
             walk (Reduction.beta_appvect payload args)
         | _ -> Constr.map walk t)
    | _ -> Constr.map walk t
  in
  walk body

let emit label root term mode g =
  let env, decode = kernel g in
  let sigma = Proofview.Goal.sigma g in
  let name, typ, original = check_declaration env (decode root) in
  let body =
    if mode then let _,_,candidate = check_declaration env (decode term) in
      inline_helper env candidate
    else original
  in
  let got = Typeops.infer env body in
  require (Constr.equal body got.Environ.uj_val) "KERNEL_ADJUSTMENT";
  require (Conversion.conv_leq env got.Environ.uj_type typ = Ok ()) "TYPE_DRIFT";
  let levels = ref Univ.Level.Set.empty in
  let public = quote env sigma levels typ in
  let body_type = quote env sigma levels got.Environ.uj_type in
  let proof = quote env sigma levels body in
  let constraints = UGraph.constraints_for ~kept:!levels (Environ.universes env) in
  let constraints = array (List.map (fun (left, order, right) ->
    let relation = match order with
      | Univ.UnivConstraint.Lt -> "lt"
      | Univ.UnivConstraint.Le -> "le"
      | Univ.UnivConstraint.Eq -> "eq" in
    array [level levels left; "\"" ^ relation ^ "\""; level levels right])
    (Univ.UnivConstraints.elements constraints)) in
  let payload = fields "native-term-v2"
    [qualified_constant name; text (identity name); constraints; public; body_type; proof] in
  Feedback.msg_notice Pp.(str ("DECLASSICA_NATIVE_TERM " ^ Bytes.to_string label ^ " " ^ payload))

let emit_preserved label root g =
  let env, decode = kernel g in
  let term = decode root in
  (match kind term with
   | Const (name, _) ->
       (match (Environ.lookup_constant name env).Declarations.const_body with
        | Declarations.Def _ -> ()
        | _ -> fail "NOT_TRANSPARENT")
   | _ -> fail "EXPECTED_CONSTANT");
  let sigma = Proofview.Goal.sigma g in
  let name, typ, body = check_declaration ~transparent:true env term in
  let got = Typeops.infer env body in
  require (Constr.equal body got.Environ.uj_val) "KERNEL_ADJUSTMENT";
  require (Conversion.conv_leq env got.Environ.uj_type typ = Ok ()) "TYPE_DRIFT";
  let levels = ref Univ.Level.Set.empty in
  let public = quote env sigma levels typ in
  let body_type = quote env sigma levels got.Environ.uj_type in
  let proof = quote env sigma levels body in
  let constraints = UGraph.constraints_for ~kept:!levels (Environ.universes env) in
  let constraints = array (List.map (fun (left, order, right) ->
    let relation = match order with
      | Univ.UnivConstraint.Lt -> "lt"
      | Univ.UnivConstraint.Le -> "le"
      | Univ.UnivConstraint.Eq -> "eq" in
    array [level levels left; "\"" ^ relation ^ "\""; level levels right])
    (Univ.UnivConstraints.elements constraints)) in
  let payload = fields "native-term-v2"
    [qualified_constant name; text (identity name); constraints; public; body_type; proof] in
  Feedback.msg_notice Pp.(str ("DECLASSICA_NATIVE_TERM " ^ Bytes.to_string label ^ " " ^ payload))

(* Diagnostic capture at the actual source proof boundary. Named variables are
   retained with their checked local declarations; this does not construct a
   proof term or change the goal. *)
let capture_goal label g =
  let env, decode = kernel g in
  let sigma = Proofview.Goal.sigma g in
  let goal = decode (Proofview.Goal.concl g) in
  ignore (Typeops.infer_type env goal);
  let levels = ref Univ.Level.Set.empty in
  let quoted = quote ~allow_vars:true env sigma levels goal in
  let context = List.rev (Environ.named_context env) in
  let rows = List.map (function
    | Context.Named.Declaration.LocalAssum (annot,typ) ->
        ignore (Typeops.infer_type env typ);
        fields "assumption" [text (Id.to_string annot.Context.binder_name);
          quote ~allow_vars:true env sigma levels typ]
    | Context.Named.Declaration.LocalDef (annot,value,typ) ->
        ignore (Typeops.infer_type env typ);
        let got = Typeops.infer env value in
        require (Constr.equal got.Environ.uj_val value) "GOAL_CONTEXT_ADJUSTMENT";
        require (Conversion.conv_leq env got.Environ.uj_type typ = Ok ())
          "GOAL_CONTEXT_DEFINITION";
        fields "definition" [text (Id.to_string annot.Context.binder_name);
          quote ~allow_vars:true env sigma levels typ;
          quote ~allow_vars:true env sigma levels value]) context in
  let constraints = UGraph.constraints_for ~kept:!levels (Environ.universes env) in
  let constraints = array (List.map (fun (left, order, right) ->
    let relation = match order with
      | Univ.UnivConstraint.Lt -> "lt"
      | Univ.UnivConstraint.Le -> "le"
      | Univ.UnivConstraint.Eq -> "eq" in
    array [level levels left; "\"" ^ relation ^ "\""; level levels right])
    (Univ.UnivConstraints.elements constraints)) in
  let payload = fields "native-goal-v1"
    [text (Bytes.to_string label); array rows; quoted; constraints] in
  Feedback.msg_notice Pp.(str ("DECLASSICA_NATIVE_GOAL " ^ payload))

(* Inline only the existing bounded helper grammar in a proof generated for
   the current goal. The source-side caller still has to replay the emitted
   term without research modules and compare the real discharged body. *)
let inline_goal label candidate g =
  let env, decode = kernel g in
  let sigma = Proofview.Goal.sigma g in
  let goal = decode (Proofview.Goal.concl g) in
  let candidate = decode candidate in
  let check term =
    let got = Typeops.infer env term in
    require (Constr.equal got.Environ.uj_val term) "LOCAL_KERNEL_ADJUSTMENT";
    require (Conversion.conv_leq env got.Environ.uj_type goal = Ok ())
      "LOCAL_GOAL_TYPE" in
  check candidate;
  let transported = inline_helper env candidate in
  check transported;
  let rec no_research t =
    (match kind t with
     | Const (c,_) ->
         let name = identity c in
         require (not (String.starts_with ~prefix:"B31." name ||
                       String.starts_with ~prefix:"B75." name)) "LOCAL_RESEARCH_DEPENDENCY"
     | _ -> ());
    Constr.iter no_research t in
  no_research transported;
  let levels = ref Univ.Level.Set.empty in
  let quoted_goal = quote ~allow_vars:true env sigma levels goal in
  let quoted_candidate = quote ~allow_vars:true env sigma levels candidate in
  let quoted_transport = quote ~allow_vars:true env sigma levels transported in
  let constraints = UGraph.constraints_for ~kept:!levels (Environ.universes env) in
  let constraints = array (List.map (fun (left, order, right) ->
    let relation = match order with
      | Univ.UnivConstraint.Lt -> "lt"
      | Univ.UnivConstraint.Le -> "le"
      | Univ.UnivConstraint.Eq -> "eq" in
    array [level levels left; "\"" ^ relation ^ "\""; level levels right])
    (Univ.UnivConstraints.elements constraints)) in
  let payload = fields "native-local-term-v1"
    [text (Bytes.to_string label); quoted_goal; quoted_candidate;
     quoted_transport; constraints] in
  Feedback.msg_notice Pp.(str ("DECLASSICA_NATIVE_LOCAL_TERM " ^ payload));
  EConstr.of_constr transported

(* Diagnostic only. Produce a witness for one transparent delta/beta
   specialization at closed arguments. The publication verifier still
   requires exact structural readback of the submitted tree. *)
let emit_specialization term g =
  let env, decode = kernel g in
  let original = decode term in
  require (Vars.closed0 original) "SPECIALIZATION_OPEN";
  let head, args = match kind original with
    | App (head,args) -> head,args
    | _ -> fail "SPECIALIZATION_APPLICATION" in
  let body = match kind head with
    | Const (c,u) ->
        mono u;
        let decl = Environ.lookup_constant c env in
        require (decl.Declarations.const_hyps = []) "SPECIALIZATION_CONTEXT";
        require (UVars.AbstractContext.is_empty
          (Environ.universes_of_global env (GlobRef.ConstRef c))) "SPECIALIZATION_UNIVERSE";
        (match decl.const_body with
         | Declarations.Def t -> t
         | _ -> fail "SPECIALIZATION_TRANSPARENT")
    | _ -> fail "SPECIALIZATION_HEAD" in
  let specialized = Reduction.beta_appvect body args in
  let expected = (Typeops.infer env original).Environ.uj_type in
  let actual = (Typeops.infer env specialized).Environ.uj_type in
  require (Conversion.conv_leq env actual expected = Ok ()) "SPECIALIZATION_TYPE";
  let sigma = Proofview.Goal.sigma g in
  let levels = ref Univ.Level.Set.empty in
  let row = fields "native-specialization-v2"
    [quote env sigma levels original; quote env sigma levels specialized] in
  Feedback.msg_notice Pp.(str ("DECLASSICA_NATIVE_SPECIALIZATION " ^ row))

let () =
  let open Tac2ffi in
  let open Tac2externals in
  define Tac2expr.{mltac_plugin = "declassica_b22.transport"; mltac_tactic = "emit"}
    (bytes @-> constr @-> constr @-> bool @-> gret unit) emit;
  define Tac2expr.{mltac_plugin = "declassica_b22.transport"; mltac_tactic = "emit_preserved"}
    (bytes @-> constr @-> gret unit) emit_preserved;
  define Tac2expr.{mltac_plugin = "declassica_b22.transport"; mltac_tactic = "capture_goal"}
    (bytes @-> gret unit) capture_goal;
  define Tac2expr.{mltac_plugin = "declassica_b22.transport"; mltac_tactic = "inline_goal"}
    (bytes @-> constr @-> gret constr) inline_goal;
  define Tac2expr.{mltac_plugin = "declassica_b22.transport"; mltac_tactic = "dependency_graph"}
    (constr @-> gret unit) dependency_graph;
  define Tac2expr.{mltac_plugin = "declassica_b22.transport"; mltac_tactic = "specialization"}
    (constr @-> gret unit) emit_specialization

let theorem_name = function
  | Vernacexpr.VernacStartTheoremProof (_, [((id,None),_)]) -> Some id.CAst.v
  | Vernacexpr.VernacDefinition (_, ({CAst.v = Name id; _},None), Vernacexpr.ProveBody _) -> Some id
  | _ -> None

let span_output = lazy (
  let name = Sys.getenv "DECLASSICA_NATIVE_SPAN_OUTPUT" in
  require (String.equal (Filename.basename name) name) "SPAN_OUTPUT_PATH";
  open_out_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600 name)

let trace_source command _ =
  let open Vernacexpr in
  match Sys.getenv_opt "DECLASSICA_NATIVE_SPAN_SOURCE", command.CAst.loc with
  | Some requested, Some ({Loc.fname = Loc.InFile {file; _}; _} as loc)
    when String.equal requested file ->
      let node = command.CAst.v in
      let kind, name =
        if node.control <> [] then "unsupported", "-"
        else match node.expr with
        | VernacSynPure expression ->
            (match theorem_name expression with
             | Some name -> "start", hex (Id.to_string name)
             | None ->
               match expression with
               | VernacDefinition ((_, (Decls.Let | Decls.LetContext)),
                                   ({CAst.v = Name id; _},None), DefineBody _) ->
                   "local_definition", hex (Id.to_string id)
               | VernacDefinition (_, ({CAst.v = Name id; _},None), DefineBody _) ->
                   "definition", hex (Id.to_string id)
               | VernacProof (None,None) -> "proof", "-"
               | VernacEndProof (Proved (Opaque,None)) -> "qed", "-"
               | VernacAssumption (_,_,declarations) ->
                   let names = List.concat_map (fun (_,(identifiers,_)) ->
                     List.map (fun (name,_) -> hex (Id.to_string name.CAst.v)) identifiers)
                     declarations in
                   "context", (if names = [] then "-" else String.concat "," names)
               | VernacBullet _ | VernacSubproof _ | VernacEndSubproof -> "tactic", "-"
               | VernacArguments _ | VernacComments _ | VernacHints _ |
                 VernacRegister _ -> "setting", "-"
               | _ -> "unsupported", "-")
        | VernacSynterp (VernacBeginSection id) ->
            "section_start", hex (Id.to_string id.CAst.v)
        | VernacSynterp (VernacDefineModule (_, id, [], _, [])) ->
            "module_start", hex (Id.to_string id.CAst.v)
        | VernacSynterp (VernacEndSegment id) ->
            "segment_end", hex (Id.to_string id.CAst.v)
        | VernacSynterp (VernacDeclareModule _ | VernacDefineModule _ |
                        VernacDeclareModuleType _ | VernacLoad _) -> "scope", "-"
        | VernacSynterp (VernacExtend ({ext_entry = "VernacSolve"; _},_)) -> "tactic", "-"
        | VernacSynterp (VernacExtend ({ext_plugin = "rocq-runtime.plugins.ltac";
                                       ext_entry = ("VernacDeclareTacticDefinition" |
                                                    "VernacTacticNotation"); _},_)) ->
            "setting", "-"
        | VernacSynterp (VernacRequire _ | VernacImport _ | VernacSetOption _) -> "setting", "-"
        | VernacSynterp _ -> "unsupported", "-"
      in
      let out = Lazy.force span_output in
      Printf.fprintf out "DECLASSICA_NATIVE_SPAN %s %s %d %d\n%!" kind name loc.bp loc.ep
  | _ -> ()

let () = Stm.document_add_hook trace_source
