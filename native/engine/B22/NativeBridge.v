From Ltac2 Require Import Ltac2.
Declare ML Module "declassica_b22.plugin".
Module NativeBridge.
Ltac2 @ external inspect : constr -> int -> (string * (string * string * string) * (constr * constr option)) :=
  "declassica_b22.plugin" "inspect".
Ltac2 @ external context_type : (binder * constr option) list -> constr -> int -> constr :=
  "declassica_b22.plugin" "context_type".
Ltac2 @ external context_conv : (binder * constr option) list -> constr -> constr -> int -> bool :=
  "declassica_b22.plugin" "context_conv".
Ltac2 @ external context_term_conv : (binder * constr option) list -> constr -> constr -> int -> bool :=
  "declassica_b22.plugin" "context_term_conv".
End NativeBridge.
