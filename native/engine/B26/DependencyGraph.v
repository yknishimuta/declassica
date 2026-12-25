(* Native bounded declaration graph, Coq 8.20.1. Vertices are process-local
   constant references, not names. Edges are direct syntactic occurrences
   in a declaration's actual public type and body; external closure is
   audited independently, not inferred from this finite induced graph. *)
From Ltac2 Require Import Ltac2 Constr Array Int List Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite NativeAssumptions.
From B23 Require Import NativeExact.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact.
Module DependencyGraph.
Ltac2 Type role := [ BodyTerm | BodyType | PublicType | Unsupported ].
Ltac2 Type edge := [ Edge (constr,path,role,int) ].
Ltac2 Type vertex := [ Vertex (constr,string,string,string,string,constr,constr option,edge list) ].
Ltac2 ref_key t := match Constr.Unsafe.kind t with
  | Constr.Unsafe.Constant k _=>k | _=>reject "DAG_EXPECTED_CONSTANT" end.
Ltac2 ref_eq a b := Constant.equal (ref_key a) (ref_key b).
Ltac2 in_refs t xs := List.exist (ref_eq t) xs.
Ltac2 role_name r := match r with BodyTerm=>"BODY_TERM" | BodyType=>"BODY_TYPE" | PublicType=>"PUBLIC_TYPE" | Unsupported=>"UNSUPPORTED" end.
Ltac2 log_ref tag t := Message.print (Message.concat (Message.of_string tag) (Message.of_constr t)).
Ltac2 scan root public limit :=
  let t := decode (Ref.ref limit) root in
  let annotations := Ref.ref [] in let blocked := Ref.ref [] in
  let rows := Ref.ref [] in
  let ann := fun p=>Ref.set annotations (p::Ref.get annotations) in
  let block := fun p=>Ref.set blocked (p::Ref.get blocked) in
  (* Independent first pass lists conservative barrier roots. *)
  walk (Ref.ref limit) (fun p _ x=>match x with
    | IRLam _ _ _ _=>ann (0::p)
    | IRProd _ _ _ _=>ann p
    | IRLet _ _ _ _ _=>ann (0::p);block (1::p)
    | IRCast _ _ _=>ann (1::p)
    | IRCase _ _ _ _ _ _=>block p
    | IRProj _ _ _=>block p
    | IRArray _ _ _ _=>block p
    | _=>() end) [] [] t;
  walk (Ref.ref limit) (fun p ctx x=>match x with
    | IRConst _ _=>
      let r := if public then PublicType
        else if List.exist (fun q=>ancestor q p) (Ref.get annotations) then BodyType
        else if List.exist (fun q=>ancestor q p) (Ref.get blocked) then Unsupported
        else BodyTerm in
      Ref.set rows (Edge (encode (Ref.ref limit) x) p r (List.length ctx)::Ref.get rows)
    | _=>() end) [] [] t;
  List.rev (Ref.get rows).
Ltac2 inspect_vertex c limit :=
  let _ := ref_key c in
  let (status,(user,canonical,inst),(ty,b)) := NativeBridge.NativeBridge.inspect c limit in
  same ty (Constr.type c) "DAG_DECLARED_TYPE_DRIFT";
  let te := scan ty true limit in
  let be := match b with Some body=>scan body false limit | None=>[] end in
  Vertex c status user canonical inst ty b (List.append te be).
Ltac2 vertex_ref v := match v with Vertex c _ _ _ _ _ _ _=>c end.
Ltac2 vertex_edges v := match v with Vertex _ _ _ _ _ _ _ e=>e end.
Ltac2 unique_refs xs :=
  List.iter (fun c=>need (Int.equal (List.length (List.filter (ref_eq c) xs)) 1) "DAG_DUPLICATE_VERTEX") xs.
Ltac2 edges_to refs v := List.filter (fun e=>match e with Edge c _ _ _=>in_refs c refs end) (vertex_edges v).
Ltac2 ready rest v :=
  match edges_to (List.map vertex_ref rest) v with []=>true | _=>false end.
Ltac2 rec topo fuel pending :=
  match pending with
  | []=>[]
  | _=>tick fuel;
    let available := List.filter (ready pending) pending in
    match available with
    | []=>reject "DAG_CYCLE_OR_UNSUPPORTED_SCC"
    | _=>let a := List.map vertex_ref available in
      List.append available (topo fuel (List.filter (fun v=>Bool.neg (in_refs (vertex_ref v) a)) pending))
    end
  end.
Ltac2 plan refs limit :=
  unique_refs refs;
  let vs := List.map (fun x=>inspect_vertex x limit) refs in
  List.iter (fun v=>match v with Vertex c status user canonical inst _ b _=>
    log_ref "DAG_VERTEX " c; log (String.concat " " ["DAG_BODY_STATUS";status;user;canonical;inst]);
    need (String.equal inst "0,0") "DAG_UNIVERSE_INSTANCE_UNSUPPORTED";
    need (match b with Some _=>true | None=>false end) "DAG_BODY_UNAVAILABLE";
    List.iter (fun e=>match e with Edge d p r depth=>
      log_ref (String.concat " " ["DAG_EDGE";role_name r;""]) d;
      log_path "DAG_EDGE_PATH " p; log_num "DAG_EDGE_DEPTH " depth end) (edges_to refs v)
  end) vs;
  let order := topo (Ref.ref limit) vs in
  List.iter (fun v=>log_ref "DAG_ORDER " (vertex_ref v)) order;
  log_num "DAG_VERTICES " (List.length order);
  log_num "DAG_INTERNAL_OCCURRENCES " (List.fold_left (fun n v=>Int.add n (List.length (edges_to refs v))) 0 vs);
  order.
End DependencyGraph.
