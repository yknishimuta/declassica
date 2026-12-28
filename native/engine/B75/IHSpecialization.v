(* SPDX-License-Identifier: MIT *)
(* B75 research route: apply an IH only to typed indices and local evidence. *)
Ltac b75_ih_partial ih first_index second_index :=
  let indexed := constr:(ih first_index second_index) in
  let indexed_type := type of indexed in
  let expanded := eval hnf in indexed_type in
  lazymatch expanded with
  | ?premise -> ?remaining =>
      match goal with
      | [ evidence : premise |- _ ] =>
          constr:(indexed evidence)
      end
  end.

