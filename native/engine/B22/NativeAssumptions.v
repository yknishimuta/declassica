From Ltac2 Require Import Ltac2.
Declare ML Module "declassica_b22.assumptions".
Module NativeAssumptions.
Ltac2 @ external assumptions : constr -> (string * string * constant option) list :=
  "declassica_b22.assumptions" "assumptions".
Ltac2 @ external evidence_assumptions : constr -> (string * string * constant option) list :=
  "declassica_b22.assumptions" "evidence_assumptions".
End NativeAssumptions.
