From Ltac2 Require Import Ltac2.
From B23 Require Import NativeExact.
From B25 Require Import TypedContracts ImageRegions LiteralRegions.
Import TypedContracts.TypedContracts NativeExact.NativeExact.
Module Dispatch.
Ltac2 dispatch source limit :=
  let raw := checked_body source limit in
  match select_root raw limit with
  | Cardinal => log "REGISTRY_ROOT_CARDINAL";
    let (out,_,_,_) := ImageRegions.ImageRegions.transform source limit in out
  | Literal => log "REGISTRY_ROOT_LITERAL";
    let (out,_) := LiteralRegions.LiteralRegions.transform source limit in out
  end.
End Dispatch.
