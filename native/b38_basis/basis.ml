(* B38 research-only capture from the loaded Rocq 9.3 kernel environment. *)
open Ltac2_plugin

let hex value =
  let out = Buffer.create (String.length value * 2) in
  String.iter (fun char -> Buffer.add_string out (Printf.sprintf "%02x" (Char.code char))) value;
  Buffer.contents out

let fail code = CErrors.user_err Pp.(str ("B38_CAPTURE_" ^ code))
let marshaled value = hex (Marshal.to_string value [])
let arr values = "[" ^ String.concat "," values ^ "]"
let tag name values = arr (("\"" ^ name ^ "\"") :: values)
let str value = "\"" ^ hex value ^ "\""
let bool value = string_of_bool value
let rel = function
  | Sorts.Relevant -> "\"relevant\""
  | Sorts.Irrelevant -> "\"irrelevant\""
  | Sorts.RelevanceVar _ -> fail "RELEVANCE_VARIABLE"

let level value =
  if Univ.Level.is_set value then tag "set" []
  else match Univ.Level.var_index value with
    | Some i -> tag "var" [string_of_int i]
    | None ->
  match Univ.Level.name value with
    | Some global ->
        let library, process, uid = Univ.UGlobal.repr global in
        tag "global" [str (Names.DirPath.to_string library); str process; string_of_int uid]
    | None -> fail "UNIVERSE_LEVEL"

let universe value = arr (List.map (fun (lev, offset) ->
  arr [level lev; string_of_int offset]) (Univ.Universe.repr value))

let quality = function
  | Sorts.Quality.QConstant Sorts.Quality.QProp -> "\"prop\""
  | Sorts.Quality.QConstant Sorts.Quality.QSProp -> "\"sprop\""
  | Sorts.Quality.QConstant Sorts.Quality.QType -> "\"type\""
  | Sorts.Quality.QVar value ->
      (match Sorts.QVar.repr value with
       | Sorts.QVar.Var i -> tag "var" [string_of_int i]
       | Sorts.QVar.Secvar i -> tag "secvar" [string_of_int i]
       | Sorts.QVar.Unif (name, i) -> tag "unif" [str name; string_of_int i])
  | Sorts.Quality.QGlobal value ->
      let path, i = Sorts.QGlobal.repr value in
      tag "global" [str (Names.DirPath.to_string path); string_of_int i]

let structural name packet_index block =
  let open Declarations in
  let u value = universe value in
  let sort = function
    | Sorts.SProp -> tag "sprop" []
    | Sorts.Prop -> tag "prop" []
    | Sorts.Set -> tag "set" []
    | Sorts.Type value -> tag "type" [u value]
    | Sorts.GSort (q, value) ->
        let path, i = Sorts.QGlobal.repr q in
        tag "global_sort" [str (Names.DirPath.to_string path); string_of_int i; u value]
    | Sorts.VSort (q, value) ->
        tag "variable_sort" [quality (Sorts.Quality.QVar q); u value] in
  let instance value =
    if not (UVars.Instance.is_empty value) then fail "UNIVERSE_INSTANCE";
    arr [] in
  let full_instance value =
    let qualities, levels = UVars.Instance.to_array value in
    arr [arr (Array.to_list (Array.map quality qualities));
         arr (Array.to_list (Array.map level levels))] in
  let abstract_context value =
    let qcount, ucount = UVars.AbstractContext.size value in
    let qconstraints, uconstraints =
      PConstraints.elements (UVars.AbstractContext.constraints value) in
    let qs = arr (List.map (fun (left, _, right) ->
      arr [quality left; "\"elim_to\""; quality right]) qconstraints) in
    let us = arr (List.map (fun (left, relation, right) ->
      let relation = match relation with
        | Univ.UnivConstraint.Lt -> "lt" | Univ.UnivConstraint.Le -> "le"
        | Univ.UnivConstraint.Eq -> "eq" in
      arr [level left; "\"" ^ relation ^ "\""; level right]) uconstraints) in
    tag "abstract_context" [string_of_int qcount; string_of_int ucount; qs; us] in
  let fuel = ref 120000 in
  let rec term value =
    decr fuel;
    if !fuel < 0 then fail "TERM_BUDGET";
    match Constr.kind value with
    | Constr.Rel i -> tag "rel" [string_of_int i]
    | Constr.Sort value -> tag "sort" [sort value]
    | Constr.Const (c, inst) ->
        tag "const" [str (Names.KerName.to_string (Names.Constant.canonical c)); instance inst]
    | Constr.Ind ((m, i), inst) ->
        tag "ind" [str (Names.KerName.to_string (Names.MutInd.canonical m));
                   string_of_int i; instance inst]
    | Constr.Construct (((m, i), j), inst) ->
        tag "constructor" [str (Names.KerName.to_string (Names.MutInd.canonical m));
                           string_of_int i; string_of_int j; instance inst]
    | Constr.Prod (a, typ, body) -> tag "prod" [rel a.Context.binder_relevance; term typ; term body]
    | Constr.Lambda (a, typ, body) -> tag "lambda" [rel a.Context.binder_relevance; term typ; term body]
    | Constr.LetIn (a, value, typ, body) ->
        tag "let" [rel a.Context.binder_relevance; term value; term typ; term body]
    | Constr.App (head, args) ->
        tag "app" [term head; arr (Array.to_list (Array.map term args))]
    | Constr.Cast (body, kind, typ) ->
        let kind = match kind with
          | Constr.DEFAULTcast -> "default" | Constr.VMcast -> "vm"
          | Constr.NATIVEcast -> "native" in
        tag "cast" ["\"" ^ kind ^ "\""; term body; term typ]
    | _ -> fail "TERM_SHAPE" in
  let context values = arr (List.map (function
    | Context.Rel.Declaration.LocalAssum (a, typ) ->
        tag "assumption" [rel a.Context.binder_relevance; term typ]
    | Context.Rel.Declaration.LocalDef (a, value, typ) ->
        tag "definition" [rel a.Context.binder_relevance; term value; term typ]) values) in
  if block.mind_hyps <> [] then fail "SECTION_HYPOTHESES";
  if not (UVars.Instance.is_empty block.mind_univ_hyps) then fail "SECTION_UNIVERSES";
  let template = match block.mind_template with
    | None -> "null"
    | Some value ->
        tag "template" [arr (List.map (function None -> "null" | Some s -> sort s)
                            value.template_param_arguments);
                        sort value.template_concl;
                        abstract_context value.template_context;
                        full_instance value.template_defaults] in
  if block.mind_variance <> None then fail "VARIANCE";
  if block.mind_sec_variance <> None then fail "SECTION_VARIANCE";
  let finite = match block.mind_finite with
    | Finite -> "finite" | CoFinite -> "cofinite" | BiFinite -> "bifinite" in
  let universe_kind = match block.mind_universes with
    | Monomorphic -> "monomorphic"
    | Polymorphic _ -> fail "POLYMORPHIC_BLOCK" in
  let packet item =
    let record = match item.mind_record with
      | NotRecord -> "not_record" | FakeRecord -> "fake_record"
      | PrimRecord _ -> fail "PRIMITIVE_RECORD" in
    let squash = match item.mind_squashed with
      | None -> "none" | Some AlwaysSquashed -> "always"
      | Some (SometimesSquashed _) -> fail "SQUASH_QUALITY" in
    tag "packet" [str (Names.Id.to_string item.mind_typename);
      context item.mind_arity_ctxt; sort item.mind_sort; term item.mind_user_arity;
      "\"" ^ record ^ "\"";
      arr (Array.to_list (Array.map (fun id -> str (Names.Id.to_string id)) item.mind_consnames));
      arr (Array.to_list (Array.map term item.mind_user_lc));
      string_of_int item.mind_nrealargs; string_of_int item.mind_nrealdecls;
      arr (Array.to_list (Array.map string_of_int item.mind_consnrealargs));
      arr (Array.to_list (Array.map string_of_int item.mind_consnrealdecls));
      "\"" ^ squash ^ "\""; rel item.mind_relevance;
      bool item.mind_relies_on_indices_not_mattering] in
  let f = block.mind_typing_flags in
  let flags = tag "typing_flags" (List.map bool [
      f.check_guarded; f.check_positive; f.check_universes; f.check_eliminations;
      f.share_reduction; f.unfold_dep_heuristic; f.enable_VM;
      f.enable_native_compiler; f.indices_matter; f.impredicative_set;
      f.sprop_allowed; f.allow_uip]) in
  let packets = arr (Array.to_list (Array.map packet block.mind_packets)) in
  tag "b38-inductive-struct-v2" [str name; string_of_int packet_index;
      "\"" ^ finite ^ "\""; string_of_int block.mind_nparams;
      string_of_int block.mind_nparams_rec; context block.mind_params_ctxt;
      "\"" ^ universe_kind ^ "\""; template; packets; flags;
      (match block.mind_private with None -> "null" | Some value -> bool value)]

(* Inspect the selected inductive from its loaded kernel environment.  Each
   outgoing edge is a reference in a public type or an actual body, never an
   import edge.  The same bounded traversal is used for constants reached
   transitively through constructor and arity terms. *)
let dependency_graph env root =
  let key = function
    | Names.GlobRef.ConstRef c -> Names.KerName.to_string (Names.Constant.canonical c)
    | Names.GlobRef.IndRef (m, i) ->
        Printf.sprintf "%s#%d" (Names.KerName.to_string (Names.MutInd.canonical m)) i
    | Names.GlobRef.ConstructRef ((m, i), j) ->
        Printf.sprintf "%s#%d#%d" (Names.KerName.to_string (Names.MutInd.canonical m)) i j
    | Names.GlobRef.VarRef id -> "variable:" ^ Names.Id.to_string id in
  let seen = Hashtbl.create 257 in
  let queue = Queue.create () in
  let nodes = ref [] and edges = ref [] in
  let fuel = ref 120000 and truncated = ref false in
  let enqueue reference =
    let identity = key reference in
    if not (Hashtbl.mem seen identity) then begin
      Hashtbl.add seen identity ();
      Queue.add reference queue
    end in
  let scan source lane value =
    let refs = ref Names.GlobRef.Set_env.empty in
    let rec walk term =
      if !fuel = 0 then truncated := true else begin
        decr fuel;
        let add reference = refs := Names.GlobRef.Set_env.add reference !refs in
        (match Constr.kind term with
         | Constr.Const (c, _) -> add (Names.GlobRef.ConstRef c)
         | Constr.Ind (i, _) -> add (Names.GlobRef.IndRef i)
         | Constr.Construct (c, _) -> add (Names.GlobRef.ConstructRef c)
         | Constr.Case (ci, _, _, _, _, _, _) -> add (Names.GlobRef.IndRef ci.ci_ind)
         | Constr.Proj (p, _, _) -> add (Names.GlobRef.IndRef (Names.Projection.inductive p))
         | Constr.Var id -> add (Names.GlobRef.VarRef id)
         | _ -> ());
        Constr.iter walk term
      end in
    walk value;
    Names.GlobRef.Set_env.iter (fun dst ->
      edges := tag lane [str (key source); str (key dst)] :: !edges;
      enqueue dst) !refs in
  let public reference value = scan reference "public_type" value in
  let context reference values = List.iter (function
    | Context.Rel.Declaration.LocalAssum (_, typ) -> public reference typ
    | Context.Rel.Declaration.LocalDef (_, body, typ) ->
        public reference typ; public reference body) values in
  let inspect reference =
    match reference with
    | Names.GlobRef.ConstRef c ->
        let decl = Environ.lookup_constant c env in
        public reference decl.Declarations.const_type;
        (match decl.const_body with
         | Declarations.Undef _ -> "assumption"
         | Declarations.Def body -> scan reference "body_term" body; "transparent"
         | Declarations.OpaqueDef opaque ->
             let body, _ = Global.force_proof
               (Library.indirect_accessor [@alert "-deprecated"]) opaque in
             scan reference "body_term" body; "opaque"
         | _ -> "primitive")
    | Names.GlobRef.IndRef (m, i) ->
        let block = Environ.lookup_mind m env in
        context reference block.Declarations.mind_params_ctxt;
        Array.iteri (fun j packet ->
          if j <> i then enqueue (Names.GlobRef.IndRef (m, j));
          context reference packet.Declarations.mind_arity_ctxt;
          public reference packet.mind_user_arity;
          Array.iter (public reference) packet.mind_user_lc) block.mind_packets;
        "inductive"
    | Names.GlobRef.ConstructRef ((m, i), j) ->
        let packet = (Environ.lookup_mind m env).Declarations.mind_packets.(i) in
        public reference packet.mind_user_lc.(j - 1);
        "constructor"
    | Names.GlobRef.VarRef _ -> "section_variable" in
  enqueue root;
  let count = ref 0 in
  while not (Queue.is_empty queue) && !count < 512 && !fuel > 0 do
    let reference = Queue.take queue in
    incr count;
    let status = try inspect reference with
      | error when CErrors.noncritical error -> "unavailable" in
    nodes := tag status [str (key reference)] :: !nodes
  done;
  let complete = not (!truncated || not (Queue.is_empty queue)) in
  let payload = tag "native-dependencies-v1"
    [str (key root); bool complete; arr (List.rev !nodes); arr (List.rev !edges)] in
  Feedback.msg_notice Pp.(str ("DECLASSICA_NATIVE_DEPENDENCIES " ^ payload))

let capture term goal =
  let sigma = Proofview.Goal.sigma goal in
  let env = Environ.set_universes (Evd.universes sigma) (Proofview.Goal.env goal) in
  let term = EConstr.to_constr ~abort_on_undefined_evars:true sigma term in
  let mind, packet_index = match Constr.kind term with
    | Constr.Ind ((mind, packet_index), instance) when UVars.Instance.is_empty instance ->
        mind, packet_index
    | _ -> fail "NOT_MONOMORPHIC_INDUCTIVE" in
  let name = Names.KerName.to_string (Names.MutInd.canonical mind) in
  if not (List.mem name ["Corelib.Init.Logic.eq";
                         "Corelib.Init.Datatypes.eq_true";
                         "Stdlib.Sets.Ensembles.Empty_set";
                         "Stdlib.Sets.Ensembles.Singleton";
                         "Stdlib.Logic.EqdepFacts.eq_dep"]) then fail "IDENTITY";
  let block = Environ.lookup_mind mind env in
  if packet_index <> 0 || Array.length block.Declarations.mind_packets <> 1 then fail "BLOCK";
  let packet = block.mind_packets.(packet_index) in
  let flags = block.mind_typing_flags in
  if not (packet.mind_relies_on_indices_not_mattering && flags.check_guarded &&
          flags.check_positive && flags.check_universes && flags.check_eliminations &&
          not flags.indices_matter && not flags.impredicative_set && not flags.allow_uip)
  then fail "FLAGS";
  let bytes = try Marshal.to_string block [] with _ -> fail "SERIALIZE" in
  let declaration = structural name packet_index block in
  let constructors =
    "[" ^ String.concat "," (Array.to_list (Array.map (fun id ->
      "\"" ^ Names.Id.to_string id ^ "\"") packet.mind_consnames)) ^ "]" in
  let parameters = block.mind_nparams in
  let indices = List.length packet.mind_arity_ctxt - List.length block.mind_params_ctxt in
  if indices < 0 then fail "ARITY_CONTEXT";
  let universe_kind = match block.mind_universes with
    | Declarations.Monomorphic -> "monomorphic"
    | Declarations.Polymorphic _ -> "polymorphic" in
  let relevance_kind = match packet.mind_relevance with
    | Sorts.Relevant -> "relevant"
    | Sorts.Irrelevant -> "irrelevant"
    | Sorts.RelevanceVar _ -> "variable" in
  let squash_kind = match packet.mind_squashed with
    | None -> "none"
    | Some Declarations.AlwaysSquashed -> "always"
    | Some (Declarations.SometimesSquashed _) -> "sometimes" in
  let record = Printf.sprintf
    "{\"name\":\"%s\",\"packet\":%d,\"block_bytes\":\"%s\",\"index_bit\":true,\"kind\":\"inductive\",\"parameters\":%d,\"indices\":%d,\"constructors\":%s,\"universe_kind\":\"%s\",\"relevance_kind\":\"%s\",\"squash_kind\":\"%s\",\"universe_bytes\":\"%s\",\"relevance_bytes\":\"%s\",\"squash_bytes\":\"%s\",\"variance_bytes\":\"%s\",\"typing_flags_bytes\":\"%s\",\"declaration\":%s}"
    name packet_index (hex bytes) parameters indices constructors universe_kind relevance_kind squash_kind
    (marshaled block.mind_universes) (marshaled packet.mind_relevance)
    (marshaled packet.mind_squashed) (marshaled block.mind_variance)
    (marshaled flags) declaration in
  Feedback.msg_notice Pp.(str ("DECLASSICA_B38_CAPTURE " ^ record))
  ; dependency_graph env (Names.GlobRef.IndRef (mind, packet_index))

let () =
  let open Tac2ffi in
  let open Tac2externals in
  define Tac2expr.{ mltac_plugin = "declassica_b38_basis.plugin"; mltac_tactic = "capture" }
    (constr @-> gret unit) capture
