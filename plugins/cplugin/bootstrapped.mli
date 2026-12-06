(** The functions of the bootstrapped compiler and checker (bootstrap/certirocqc and
    bootstrap/certirocqchk), for the certirocq command.

    The command, a custom Rocq toplevel, links this plugin, but it cannot link
    theirs: the C code of the compiler and of the checker defines the same symbols.
    It requires the theory that loads one of them, whose plugin registers its
    functions here when it is linked. *)

type compiler = {
  compile_only : opaque_access:Global.indirect_accessor ->
                 Certirocq.options -> Names.GlobRef.t -> unit;
  (** Compiles a definition to C, in the files [F.c] and [F.h] of the build directory
      of the options, where [F] is their file name *)
  glue : opaque_access:Global.indirect_accessor ->
         Certirocq.options -> Names.GlobRef.t list -> unit;
  (** Generates the glue code of the types of definitions (with none, only the
      functions that apply closures and read values), in [F.c] and [F.h] *)
  build_C : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> string;
  (** Compiles a definition to an executable, linked with the runtime, whose path it
      returns *)
  eval_gr : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> Constr.t;
  (** Evaluates a definition of a first-order type, and returns its value *)
}

(** The declarations that the check of a library checks, in its environment:
    - [Closure]: those of the library and of its dependencies that it needs (with the
      verified quotation, whose environment is the whole of the library and of its
      dependencies, as [All]);
    - [Library]: those of the library, the others being trusted, as Rocq's kernel when
      it compiles the library, and rocqchk -norec;
    - [All]: those of the library and of all its dependencies, as rocqchk (only with
      the verified quotation) *)
type scope = Closure | Library | All

type checker = {
  module_globals : Names.ModPath.t -> Names.GlobRef.t list;
  (** The constants and inductive types of a module (or of the library being
      defined) and of its submodules, in the order of their declarations *)
  check : opaque_access:Global.indirect_accessor ->
          flags:Config0.checker_flags -> Names.GlobRef.t -> unit;
  (** Checks a global, and fails if it does not typecheck, with the flags [flags] of
      MetaRocq's checker *)
  check_scope : opaque_access:Global.indirect_accessor ->
                flags:Config0.checker_flags -> scope:scope ->
                Names.ModPath.t -> Names.GlobRef.t list -> unit;
  (** [check_scope ~scope mp globals] checks the globals [globals] of the module [mp]
      and their dependencies, the declarations that [scope] selects: their environment
      is checked once, from the empty one, each declaration in the environment of the
      ones before it. A declaration that does not typecheck is left out, and the check
      goes on; then it fails, with all of them. *)
}

val register_compiler : compiler -> unit
val register_checker : checker -> unit

val compiler : unit -> compiler
(** The registered compiler; fails if its plugin is not loaded *)

val checker : unit -> checker
(** The registered checker; fails if its plugin is not loaded *)
