(* B24 preparation: proof-index only. Nested structure does not entail a
   witness dependency. Record native free binder origins of the producer and
   its inferred type; no claims of a complete semantic dependency graph. *)
From Coq Require Import Sets.Image.
From Ltac2 Require Import Ltac2 Constr Int Array List Ref.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex.
From B23 Require Import NativeExact.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact.
Module RegionIndex.
Ltac2 Type region := [ Region (path, path list, path list, constr, constr) ].
Ltac2 Type linked := [ Linked (path, path option, path list, path list) ].
Ltac2 free_origins ctx term limit :=
  let result := Ref.ref [] in
  let fuel := Ref.ref limit in
  let rec scan d t :=
    tick fuel;
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Rel i =>
      if Int.lt d i then
        (match origin ctx (Int.sub i d) with
         | Some p => if List.exist (same_path p) (Ref.get result) then () else Ref.set result (p::Ref.get result)
         | None => reject "REGION_DANGLING_ORIGIN" end)
      else ()
    | _ => Constr.Unsafe.iter_with_binders (fun d _ => Int.add d 1) scan d t
    end in
  scan 0 term; List.rev (Ref.get result).
Ltac2 rec root_path n := if Int.equal n 0 then [] else 1::root_path (Int.sub n 1).
Ltac2 all_regions root limit :=
  let (bs,t) := outer (Ref.ref limit) root in
  let _ := args t constr:(cardinal_ind) 7 "REGION_EXPECTED_CARDINAL_INDUCTION" in
  let step := 4::root_path (List.length bs) in
  let rs := Ref.ref [] in
  let budget := Ref.ref 32 in
  walk (Ref.ref limit) (fun p ctx t =>
    match t with
    | IRApp h a =>
      if NativeRewrite.NativeRewrite.is_const (ex_ind_const ()) h then
        (tick budget;
         need (ancestor step p) "REGION_EX_OUTSIDE_SUCCESSOR";
         need (Int.equal (Array.length a) 5) "REGION_EX_ARITY";
         let _ := match get a 3 with
           | IRLam _ _ _ (IRLam _ _ _ _) => ()
           | _ => reject "REGION_HANDLER_NOT_TWO_BINDERS" end in
         let producer := get a 4 in
         let pt := checked_type ctx producer limit in
         let rt := checked_type ctx t limit in
         let term_refs := free_origins ctx (encode (Ref.ref limit) producer) limit in
         let type_refs := free_origins ctx pt limit in
         Ref.set rs (Region p term_refs type_refs pt rt :: Ref.get rs))
      else ()
    | _ => () end) [] [] (decode (Ref.ref limit) root);
  let all := List.rev (Ref.get rs) in
  let linked := List.map (fun r =>
    match r with Region p tr yr _ _ =>
      let parents := List.filter (fun r => match r with Region q _ _ _ _ =>
        if same_path p q then false else ancestor (1::1::4::q) p end) all in
      let closest := List.fold_left (fun best x => match x with Region q _ _ _ _ =>
        match best with None => Some q | Some b =>
          if Int.lt (List.length b) (List.length q) then Some q else best end end) None parents in
      (* Witness origin is the handler lambda and its proof lambda. *)
      let witness_refs := fun refs => List.filter (fun o =>
        List.exist (fun r => match r with Region q _ _ _ _ =>
          if same_path (4::q) o then true else same_path (1::4::q) o end) parents) refs in
      Linked p closest (witness_refs tr) (witness_refs yr)
    end) all in
  List.iter (fun l => match l with Linked p parent tr yr =>
     log_path "REGION_SITE " p;
     Message.print (Message.concat (Message.of_string "REGION_PARENT ") (opt_message parent));
     log_num "REGION_PRODUCER_WITNESS_REFS " (List.length tr);
     log_num "REGION_TYPE_WITNESS_REFS " (List.length yr);
     List.iter (log_path "REGION_WITNESS_ORIGIN ") tr;
     List.iter (log_path "REGION_TYPE_ORIGIN ") yr
  end) linked;
  linked.
End RegionIndex.
