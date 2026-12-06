val check : flags:Config0.checker_flags -> env_only:bool -> Ast0.Env.program -> bool
(** Whether the program is well-typed, with the flags [flags] of MetaRocq's checker, or,
    when [env_only], only its environment: its declarations, one after the other from
    the empty environment (its term is then ignored) *)
