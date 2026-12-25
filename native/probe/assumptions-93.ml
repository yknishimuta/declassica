let objects env global =
  let theory, objects =
    Assumptions.assumptions (Library.indirect_accessor [@alert "-deprecated"])
      (Conv_oracle.get_transp_state (Environ.oracle env)) [global]
  in
  if theory.Printer.has_impredicative_set || theory.has_rewrite_rules || theory.has_type_in_type then
    CErrors.user_err Pp.(str "NATIVE_PROBE_THEORY_ASSUMPTIONS");
  objects
