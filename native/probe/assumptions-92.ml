let objects env global =
  Assumptions.assumptions (Library.indirect_accessor [@alert "-deprecated"])
    (Conv_oracle.get_transp_state (Environ.oracle env)) [global]
