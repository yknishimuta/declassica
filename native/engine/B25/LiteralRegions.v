(* Type-preserving existential regions, shared registry. General over the
   actual domain/predicate, including proof-dependent predicates. All changed
   proof subterms keep their native type in the unchanged lexical telescope.
   Type annotations, producer payloads and case motives are kept intact.
   The raw-site ledger rejects any unvisited ex_ind. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr List Array Int Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import NativeBridge ContextIndex NativeRewrite.
From B23 Require Import NativeExact.
From B24 Require Import NativeRegions.
From B25 Require Import TypedContracts.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact NativeRegions.NativeRegions TypedContracts.TypedContracts.
Module LiteralRegions.
Ltac2 Type literal_trace := [ LiteralTrace (path,path,route,stability_contract option,path list,path list) ].
Ltac2 is_ex h := NativeRewrite.NativeRewrite.is_const (ex_ind_const ()) h.
Ltac2 is_open h := NativeRewrite.NativeRewrite.is_const (key constr:(@open_nn)) h.
Ltac2 checked_same ctx t out limit :=
  need (types_conv ctx (NativeRewrite.NativeRewrite.native (checked_type ctx t limit))
                       (NativeRewrite.NativeRewrite.native (checked_type ctx out limit)) limit)
    "REGISTERED_REGION_TYPE_DRIFT".
Ltac2 rec rewrite_region fuel limit traces p q ctx t :=
  tick fuel;
  let same_child := fun i x=>rewrite_region fuel limit traces (i::p) (i::q) ctx x in
  let down := fun i fr x=>rewrite_region fuel limit traces (i::p) (i::q) (fr::ctx) x in
  match t with
  | IRLam n r ty b=>IRLam n r ty (down 1 (BindFrame p n r ty) b)
  | IRLet n r ty v b=>
    let v' := same_child 1 v in
    checked_same ctx v v' limit;
    (* A value used in the body type must remain definitionally equal. *)
    let out := IRLet n r ty v' (down 2 (LetFrame p n r ty v) b) in
    checked_same ctx t out limit;
    out
  | IRCase ci pred r inv scr arms=>
    let arms' := map_case_arms p q arms (fun p' q' arm =>
      rewrite_region fuel limit traces p' q' ctx arm) in
    let out := IRCase ci pred r inv scr arms' in
    checked_same ctx t out limit;
    out
  | IRCast x k ty=>IRCast (same_child 0 x) k ty
  | IRApp h a=>
    if is_ex h then
      (let contract := producer ctx LiteralRegion a limit in
       match contract with Producer rt _ _ goal _ payload tr yr =>
       let _ := match get a 3 with IRLam _ _ _ (IRLam _ _ _ _) => () | _=>reject "REGISTERED_HANDLER_TELESCOPE" end in
       let a0 := get a 0 in let pr := get a 1 in let g := get a 2 in
       let evr := get a 4 in
       let out := match rt with
       | Copy=>reject "COPY_REQUIRES_IMAGE_CONTRACT"
       | Direct=>
         Ref.set traces (LiteralTrace p q rt None tr yr :: Ref.get traces);
         let b := rewrite_region fuel limit traces (4::p) (4::q) ctx (get a 3) in
         IRApp h [|a0;pr;g;b;evr|]
       | Negative=>
         let (s,sr) := stability ctx goal limit in
         Ref.set traces (LiteralTrace p q rt (Some sr) tr yr :: Ref.get traces);
         let b := rewrite_region fuel limit traces (4::p) (6::q) ctx (get a 3) in
         IRApp (NativeRewrite.NativeRewrite.native constr:(@open_nn))
            [|a0;pr;g;NativeRewrite.NativeRewrite.native s;NativeRewrite.NativeRewrite.native payload;b|]
       end in
       checked_same ctx t out limit;
       out
       end)
    else IRApp (same_child 0 h) (Array.mapi (fun i x=>same_child (Int.add 1 i) x) a)
  | IRFix _ _ _ _=>reject "REGISTERED_RECURSION_UNSUPPORTED"
  | IRCoFix _ _ _=>reject "REGISTERED_RECURSION_UNSUPPORTED"
  | _=>t
  end.
Ltac2 site_paths root output limit :=
  let res := Ref.ref [] in
  walk (Ref.ref limit) (fun p ctx t=>match t with
    | IRApp h a=>
      if Bool.or (is_ex h) (Bool.and output (is_open h)) then
        (need (Int.equal (Array.length a) (if is_ex h then 5 else 6)) "REGISTERED_SITE_ARITY";
         let _ := checked_type ctx t limit in
         Ref.set res ((p,if is_ex h then Direct else Negative)::Ref.get res))
      else ()
    | _=>() end) [] [] (decode (Ref.ref limit) root);
  Ref.get res.
Ltac2 transform source limit :=
  let raw := checked_body source limit in
  let root := decode (Ref.ref limit) raw in
  let _ := rebuild_checked root limit in
  let sites := site_paths raw false limit in
  need (Bool.neg (Int.equal (List.length sites) 0)) "REGISTERED_NO_SOURCE_SITE";
  let fuel := Ref.ref limit in
  let trace := Ref.ref [] in
  let ir := rewrite_region fuel limit trace [] [] [] root in
  let trs := List.rev (Ref.get trace) in
  need (Int.equal (List.length sites) (List.length trs)) "REGISTERED_UNCONSUMED_SITE";
  List.iter (fun (p,_) =>
    match List.filter (fun tr=>match tr with LiteralTrace pi _ _ _ _ _=>same_path pi p end) trs with
    | [_]=>() | _=>reject "REGISTERED_UNCONSUMED_SITE" end) sites;
  let negs := List.length (List.filter (fun t=>match t with LiteralTrace _ _ Negative _ _ _=>true | _=>false end) trs) in
  need (Int.lt 0 negs) "REGISTERED_NO_NEGATIVE_CHANGE";
  let out := rebuild_checked ir limit in
  need (NativeBridge.NativeBridge.context_conv [] (Constr.type source) (Constr.type out) limit) "REGISTERED_PUBLIC_TYPE_DRIFT";
  List.iter (fun c=>need (Bool.neg (NativeRewrite.NativeRewrite.contains_constant (key c) ir limit))
    "REGISTERED_FORBIDDEN_REFERENCE") [source;constr:(classic);constr:(@NNPP);constr:(cardinal_Im_intro)];
  let targets := site_paths out true limit in
  need (Int.equal (List.length targets) (List.length trs)) "REGISTERED_OUTPUT_SITE_COUNT";
  List.iter (fun t=>match t with LiteralTrace p q r _ tr yr=>
    match List.filter (fun (q',_)=>same_path q' q) targets with
    | [(_,rt)]=>need (String.equal (route_name r) (route_name rt)) "REGISTERED_OUTPUT_ROUTE";
      pairpath (String.concat "" ["LITERAL_SITE_";route_name r;" "]) p q;
      log_num "PRODUCER_TERM_ORIGINS " (List.length tr);
      log_num "PRODUCER_TYPE_ORIGINS " (List.length yr)
    | _=>reject "REGISTERED_OUTPUT_SITE_PATH" end end) trs;
  log_num "LITERAL_SITE_COUNT " (List.length trs);
  log_num "LITERAL_NEGATIVE_COUNT " negs;
  log_num "LITERAL_FUEL_USED " (Int.sub limit (Ref.get fuel));
  log "LITERAL_CANDIDATE_CHECKED";
  (out,trs).
End LiteralRegions.
