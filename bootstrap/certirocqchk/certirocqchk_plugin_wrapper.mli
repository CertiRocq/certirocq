val check : flags:Config0.checker_flags -> env_only:bool -> ?library:Names.DirPath.t ->
  Ast0.Env.program -> bool
(** Whether the program is well-typed, with the flags [flags] of MetaRocq's checker, or,
    when [env_only], only its environment: its declarations, one after the other from
    the empty environment (its term is then ignored). With [library], only the
    declarations of that library are checked, the others are trusted. A declaration
    that does not typecheck is left out of the environment, and the check goes on: the
    error reports all of them. *)
