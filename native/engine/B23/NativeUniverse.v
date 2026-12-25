(* Bind the experimental mathematical primitives to the actual monomorphic
   type universe accepted by the installed native Image declaration.
   Do not fabricate fresh constraints during read-only kernel inference. *)
From Coq Require Import Sets.Image.
Definition ImageType := ltac:(let t := type of @Im in lazymatch t with forall (_ : ?s), _ => exact s end).
Set Printing Universes.
Print ImageType.
Print Assumptions ImageType.
