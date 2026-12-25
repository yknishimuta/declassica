(* SPDX-License-Identifier: MIT *)
From Ltac2 Require Import Ltac2 Constr List Array Ref Int.
From B21 Require Import NativeIR ScopedSites.
From B22 Require Import ContextIndex NativeRewrite NativeAssumptions.
From B23 Require Import NativeExact.
From B24 Require Import RegionParts.
From B25 Require Import TypedContracts.
Import NativeIR.NativeIR ScopedSites.ScopedSites ContextIndex.ContextIndex NativeExact.NativeExact.

Lemma stable_known (P : Prop) (p : P) : Stable P.
Proof. intros _. exact p. Qed.

Lemma stable_negation (P : Prop) : Stable (~P).
Proof. intros nn p. apply nn. intro np. exact (np p). Qed.

Lemma stable_sum_decision (P : Prop) (decision : {P} + {~P}) : Stable P.
Proof. intros nn. destruct decision as [p|np]. exact p. exact (False_rect _ (nn np)). Qed.

Lemma stable_prop_decision (P : Prop) (decision : P \/ ~P) : Stable P.
Proof. intros nn. destruct decision as [p|np]. exact p. exact (False_rect _ (nn np)). Qed.

Module EvidenceSearch.
Ltac2 Type reason := [ LocalStability | LocalProof | LocalSumDecision | LocalPropDecision
                     | LocalImplication
                     | TrueEvidence | FalseEvidence | NegationEvidence | ConjunctionEvidence
                     | EqualityEvidence ].
Ltac2 Type witness := [ Witness (constr, (reason * path option) list) ].
Ltac2 ir t := NativeRewrite.NativeRewrite.native t.
Ltac2 stability_type goal := app constr:(@Stable) [|goal|].
Ltac2 consume fuel :=
  let remaining := Ref.get fuel in
  need (Int.lt 0 remaining) "EVIDENCE_SEARCH_BUDGET";
  Ref.set fuel (Int.sub remaining 1).
Ltac2 local ctx types wanted fuel limit :=
  let matches := List.filter (fun (_,_,ty) =>
    consume fuel; types_conv ctx ty (ir wanted) limit) types in
  match matches with
  | [] => None
  | [(i,p,_)] => Some (rel i, p)
  | _ => reject "EVIDENCE_SEARCH_AMBIGUOUS"
  end.
Ltac2 local_witness ctx entries goal fuel limit :=
  let neg := app constr:(not) [|goal|] in
  let lookup := fun t => local ctx entries t fuel limit in
  match lookup (stability_type goal) with
  | Some (e,p) => Some (Witness e [(LocalStability,Some p)])
  | None =>
    match lookup goal with
    | Some (e,p) => Some (Witness (app constr:(@stable_known) [|goal;e|]) [(LocalProof,Some p)])
    | None =>
      match lookup (app constr:(@sumbool) [|goal;neg|]) with
      | Some (e,p) => Some (Witness (app constr:(@stable_sum_decision) [|goal;e|]) [(LocalSumDecision,Some p)])
      | None =>
        match lookup (app constr:(or) [|goal;neg|]) with
        | Some (e,p) => Some (Witness (app constr:(@stable_prop_decision) [|goal;e|]) [(LocalPropDecision,Some p)])
        | None => None
        end
      end
    end
  end.
(* Bounded backward chaining through nondependent local implications. Every
   application is checked in the actual binder telescope. The search does
   not synthesize dependent arguments or inspect global theorem names. *)
Ltac2 rec exact_chain ctx entries goal fuel depth limit found remaining :=
  match remaining with
  | [] => found
  | (i,p,ty)::rest =>
    consume fuel;
    let next :=
      match Constr.Unsafe.kind (encode (Ref.ref limit) ty) with
      | Constr.Unsafe.Prod b tail =>
        if Constr.equal tail (lift 1 goal) then
          let premise := Constr.Binder.type b in
          let argument :=
            match local ctx entries premise fuel limit with
            | Some (arg,arg_path) => Some (arg,[(LocalProof,Some arg_path)])
            | None =>
              if Int.lt 1 depth then
                exact_chain ctx entries premise fuel (Int.sub depth 1) limit None entries
              else None
            end in
          match argument with
          | Some (arg,trace) =>
            let applied := app (rel i) [|arg|] in
            let actual := checked_type ctx (ir applied) limit in
            if types_conv ctx (ir actual) (ir goal) limit then
              (match found with
               | None => Some (applied,(LocalImplication,Some p)::trace)
               | Some _ => reject "EVIDENCE_SEARCH_AMBIGUOUS"
               end)
            else found
          | None => found
          end
        else found
      | _ => found
      end in
    exact_chain ctx entries goal fuel depth limit next rest
  end.
Ltac2 local_implication ctx entries goal fuel depth limit :=
  match exact_chain ctx entries goal fuel depth limit None entries with
  | Some (proof,trace) =>
    Some (Witness (app constr:(@stable_known) [|goal;proof|]) trace)
  | None => None
  end.
Ltac2 rec derive ctx entries goal fuel depth limit :=
  consume fuel;
  need (Int.lt 0 depth) "EVIDENCE_SEARCH_DEPTH";
  match local_witness ctx entries goal fuel limit with
  | Some w => Some w
  | None =>
    match local_implication ctx entries goal fuel depth limit with
    | Some w => Some w
    | None =>
    if Constr.equal goal constr:(True) then
      Some (Witness (app constr:(@stable_known) [|goal;constr:(I)|]) [(TrueEvidence,None)])
    else if Constr.equal goal constr:(False) then
      Some (Witness constr:(fun nn : ~~False => nn (fun f => f)) [(FalseEvidence,None)])
    else
      match Constr.Unsafe.kind goal with
      | Constr.Unsafe.Prod b tail =>
        if Bool.and (Constr.equal tail constr:(False))
             (Constr.equal (checked_type ctx (ir (Constr.Binder.type b)) limit) constr:(Prop)) then
          Some (Witness (app constr:(@stable_negation) [|Constr.Binder.type b|]) [(NegationEvidence,None)])
        else None
      | Constr.Unsafe.App h a =>
        if Bool.and (Constr.equal h constr:(not)) (Int.equal (Array.length a) 1) then
          Some (Witness (app constr:(@stable_negation) a) [(NegationEvidence,None)])
        else if Bool.and (Constr.equal h constr:(and)) (Int.equal (Array.length a) 2) then
          (let first := derive ctx entries (get a 0) fuel (Int.sub depth 1) limit in
           let second := derive ctx entries (get a 1) fuel (Int.sub depth 1) limit in
           match (first,second) with
           | (Some (Witness p lp),Some (Witness q lq)) =>
             Some (Witness (app constr:(@stable_and) [|get a 0;get a 1;p;q|])
                    ((ConjunctionEvidence,None)::List.append lp lq))
           | _ => None
           end)
        else if Constr.equal h constr:(@eq) then
          match TypedContracts.TypedContracts.structural goal with
          | Some proof => Some (Witness proof [(EqualityEvidence,None)])
          | None => None
          end
        else None
      | _ => None
      end
    end
  end.
Ltac2 reason_name reason :=
  match reason with
  | LocalStability => "LOCAL_STABILITY"
  | LocalProof => "LOCAL_PROOF"
  | LocalSumDecision => "LOCAL_SUM_DECISION"
  | LocalPropDecision => "LOCAL_PROP_DECISION"
  | LocalImplication => "LOCAL_IMPLICATION"
  | TrueEvidence => "TRUE"
  | FalseEvidence => "FALSE"
  | NegationEvidence => "NEGATION"
  | ConjunctionEvidence => "CONJUNCTION"
  | EqualityEvidence => "REGISTERED_EQUALITY"
  end.
Ltac2 search ctx goal work depth limit :=
  let fuel := Ref.ref work in
  let entries := List.mapi (fun i frame =>
    consume fuel;
    let j := Int.add i 1 in
    (j,frame_id frame,ir (checked_type ctx (IRRel j) limit))) ctx in
  match derive ctx entries goal fuel depth limit with
  | Some (Witness proof trace) =>
    let actual := checked_type ctx (ir proof) limit in
    need (types_conv ctx (ir actual) (ir (stability_type goal)) limit) "EVIDENCE_SEARCH_TYPE_DRIFT";
    List.iter (fun (reason,origin) =>
      log (String.concat " " ["EVIDENCE_SEARCH_RULE";reason_name reason]);
      match origin with Some p => log_path "EVIDENCE_SEARCH_ORIGIN " p | None => () end) trace;
    log_num "EVIDENCE_SEARCH_STEPS " (Int.sub work (Ref.get fuel));
    log "EVIDENCE_SEARCH_TYPE_CHECKED";
    proof
  | None => reject "EVIDENCE_SEARCH_NO_WITNESS"
  end.
Ltac2 audit envelope :=
  let rows := NativeAssumptions.NativeAssumptions.evidence_assumptions envelope in
  List.iter (fun (kind,name,_) =>
    log (String.concat " " ["EVIDENCE_SEARCH_RETAINED_ASSUMPTION";kind;name])) rows;
  need (List.is_empty rows) "EVIDENCE_SEARCH_ASSUMPTION_REJECTED";
  log "EVIDENCE_SEARCH_ASSUMPTIONS_EMPTY".
End EvidenceSearch.
