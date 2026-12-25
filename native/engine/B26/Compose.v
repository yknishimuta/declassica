(* Local, replayed certificates. No trusted boolean or cross-process cache:
   every reuse rechecks actual immutable declarations in the native context.
   Only monomorphic opaque declarations, with unchanged public interfaces.
   Type annotations and unsupported regions are a fail-closed boundary. *)
From Ltac2 Require Import Ltac2 Constr Array List Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeAssumptions.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions RegionAudit.
From B25 Require Import Receipt.
From B26 Require Import DependencyGraph.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions DependencyGraph.DependencyGraph.
Module Compose.
Ltac2 Type snapshot := [ Snapshot (constr,constr,constr,string,string,string) ].
Ltac2 Type rec certificate := [
 | Seed (snapshot,snapshot,int,int)
 | Derived (snapshot,snapshot,certificate list)
].
Ltac2 capture c limit :=
  let (status,(user,canonical,inst),(ty,b)) := NativeBridge.NativeBridge.inspect c limit in
  need (String.equal inst "0,0") "COMPOSE_INSTANCE_UNSUPPORTED";
  need (String.equal status "BODY_OPAQUE") "COMPOSE_OPAQUE_REQUIRED";
  same ty (Constr.type c) "COMPOSE_DECLARED_TYPE";
  match b with Some body=>Snapshot c ty body user canonical inst | None=>reject "COMPOSE_BODY_UNAVAILABLE" end.
Ltac2 snap_ref s := match s with Snapshot c _ _ _ _ _=>c end.
Ltac2 snap_type s := match s with Snapshot _ t _ _ _ _=>t end.
Ltac2 snap_body s := match s with Snapshot _ _ b _ _ _=>b end.
Ltac2 validate_snapshot s limit :=
  match (s,capture (snap_ref s) limit) with
  | (Snapshot c t b u k i,Snapshot c' t' b' u' k' i')=>
    same c c' "CERT_REF_MISMATCH";same t t' "CERT_TYPE_SNAPSHOT_MISMATCH";same b b' "CERT_BODY_SNAPSHOT_MISMATCH";
    need (Bool.and (String.equal u u') (Bool.and (String.equal k k') (String.equal i i'))) "CERT_METADATA_MISMATCH"
  end.
Ltac2 cert_pair c := match c with Seed s t _ _=> (snap_ref s,snap_ref t) | Derived s t _=> (snap_ref s,snap_ref t) end.
Ltac2 pair_type (a,b) limit :=
  need (Bool.neg (ref_eq a b)) "COMPOSE_SELF_REPLACEMENT";
  same (Constr.type a) (Constr.type b) "COMPOSE_REPLACEMENT_TYPE_DRIFT";
  need (NativeBridge.NativeBridge.context_conv [] (Constr.type a) (Constr.type b) limit) "COMPOSE_REPLACEMENT_TYPE_DRIFT".
Ltac2 validate_map pairs limit :=
  need (Int.lt 0 (List.length pairs)) "COMPOSE_EMPTY_MAP";
  let old := List.map (fun (a,_)=>a) pairs in let targets := List.map (fun (_,b)=>b) pairs in
  unique_refs old;unique_refs targets;
  List.iter (fun a=>need (Bool.neg (in_refs a targets)) "COMPOSE_OVERLAPPING_MAP") old;
  List.iter (fun p=>pair_type p limit) pairs.
Ltac2 lookup pairs c :=
  match List.filter (fun (a,_)=>ref_eq a c) pairs with
  | []=>None
  | [(a,b)]=>same a c "COMPOSE_INSTANCE_DRIFT";Some b
  | _=>reject "COMPOSE_AMBIGUOUS_MAP"
  end.
Ltac2 rec map_term fuel pairs t :=
  tick fuel;
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Constant _ _=>(match lookup pairs t with Some b=>b | None=>t end)
  | _=>Constr.Unsafe.map (map_term fuel pairs) t
  end.
Ltac2 old_edges v pairs :=
  edges_to (List.map (fun (a,_)=>a) pairs) v.
Ltac2 allowed_edge e :=
  match e with Edge _ _ r _=>match r with
   | BodyTerm=>()
   | PublicType=>reject "COMPOSE_PUBLIC_TYPE_DEPENDENCY"
   | BodyType=>reject "COMPOSE_BODY_TYPE_DEPENDENCY"
   | Unsupported=>reject "COMPOSE_UNSUPPORTED_REGION"
  end end.
Ltac2 context_type_same sc tc a b limit :=
  Receipt.Receipt.frames sc tc [] limit;
  let t := checked_type sc (decode (Ref.ref limit) a) limit in
  let u := checked_type tc (decode (Ref.ref limit) b) limit in
  need (NativeBridge.NativeBridge.context_conv (kernel_context sc limit) t u limit)
    "COMPOSE_CONTEXT_TYPE_DRIFT".
Ltac2 audit_edges raw actual picked pairs limit :=
  List.iter (fun e=>match e with Edge c p _ depth=>
    let dst := match lookup pairs c with Some d=>d | None=>reject "COMPOSE_EDGE_NO_TARGET" end in
    let (sc,a) := app_at raw p limit in let (tc,b) := app_at actual p limit in
    same a c "COMPOSE_SOURCE_OCCURRENCE_DRIFT";same b dst "COMPOSE_TARGET_OCCURRENCE_DRIFT";
    need (Int.equal depth (List.length sc)) "COMPOSE_EDGE_DEPTH_DRIFT";
    context_type_same sc tc a b limit;
    let par := match p with []=>[] | _::q=>q end in
    let (pc,pa) := app_at raw par limit in let (qc,qa) := app_at actual par limit in
    context_type_same pc qc pa qa limit;
    log_path "COMPOSE_TYPED_OCCURRENCE " p;
    log_ref "COMPOSE_FROM " c;log_ref "COMPOSE_TO " dst
  end) picked.
Ltac2 candidate src pairs limit :=
  validate_map pairs limit;
  let v := inspect_vertex src limit in
  let raw := match v with Vertex _ status _ _ i _ b _=>
    need (String.equal status "BODY_OPAQUE") "COMPOSE_OPAQUE_REQUIRED";
    need (String.equal i "0,0") "COMPOSE_INSTANCE_UNSUPPORTED";
    match b with Some x=>x | None=>reject "COMPOSE_BODY_UNAVAILABLE" end
  end in
  let picked := old_edges v pairs in
  List.iter allowed_edge picked;
  List.iter (fun (a,_)=>need (List.exist (fun e=>match e with Edge c _ _ _=>ref_eq a c end) picked)
      "COMPOSE_UNUSED_REPLACEMENT") pairs;
  need (match edges_to (List.map (fun (_,b)=>b) pairs) v with []=>true | _=>false end) "COMPOSE_PREEXISTING_REPLACEMENT";
  let out := rebuild_checked (decode (Ref.ref limit) (map_term (Ref.ref limit) pairs raw)) limit in
  need (NativeBridge.NativeBridge.context_conv [] (Constr.type src) (Constr.type out) limit) "COMPOSE_PUBLIC_TYPE_DRIFT";
  let final_edges := scan out false limit in
  need (Bool.neg (List.exist (fun e=>match e with Edge c _ _ _=>in_refs c (List.map (fun (a,_)=>a) pairs) end) final_edges))
    "COMPOSE_OLD_REFERENCE_REMAINS";
  let found := List.filter (fun e=>match e with Edge c _ _ _=>in_refs c (List.map (fun (_,b)=>b) pairs) end) final_edges in
  need (Int.equal (List.length found) (List.length picked)) "COMPOSE_TARGET_OCCURRENCE_COUNT";
  audit_edges raw out picked pairs limit;
  log_num "COMPOSE_REPLACEMENT_OCCURRENCES " (List.length picked);
  log "COMPOSE_CANDIDATE_CHECKED";
  (out,picked).
Ltac2 actual_chain s t pairs limit :=
  let src := snap_ref s in let dst := snap_ref t in
  let (out,picked) := candidate src pairs limit in
  Receipt.Receipt.same_type src dst limit;
  same out (snap_body t) "COMPOSE_ACTUAL_BODY_MISMATCH";
  (* Actual occurrence audit, not merely candidate construction. *)
  audit_edges (snap_body s) (snap_body t) picked pairs limit;
  RegionAudit.RegionAudit.require_closed dst;
  log_num "COMPOSE_ACTUAL_OCCURRENCES " (List.length picked);
  log_ref "COMPOSE_ACTUAL_RECEIPT_PASS " dst.
Ltac2 rec verify fuel cert limit :=
  tick fuel;
  match cert with
  | Seed s t nsites nneg=>
    validate_snapshot s limit;validate_snapshot t limit;
    Receipt.Receipt.literal "composition_seed" (snap_ref s) (snap_ref t) nsites nneg limit;
    log_ref "CERT_SEED_RECHECKED " (snap_ref t)
  | Derived s t parents=>
    validate_snapshot s limit;validate_snapshot t limit;
    List.iter (fun x=>verify fuel x limit) parents;
    actual_chain s t (List.map cert_pair parents) limit
  end.
Ltac2 seed src dst nsites nneg limit :=
  Seed (capture src limit) (capture dst limit) nsites nneg.
Ltac2 derive src dst parents limit :=
  Derived (capture src limit) (capture dst limit) parents.
Ltac2 compose src parents limit :=
  let fuel := Ref.ref 64 in
  List.iter (fun x=>verify fuel x limit) parents;
  let (out,_) := candidate src (List.map cert_pair parents) limit in out.
Ltac2 accept cert limit := verify (Ref.ref 64) cert limit.
End Compose.
