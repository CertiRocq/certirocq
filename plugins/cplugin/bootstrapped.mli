(** The functions of the bootstrapped compiler and checker (bootstrap/certirocqc and
    bootstrap/certirocqchk), for the certirocq command.

    Their plugins register them here when they are loaded, on the options of this
    plugin, and this module registers them in [Certirocq_registry] (the compiler as
    [bootstrapped]), whose interface the command uses. *)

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
  show_ir : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> unit;
  (** Writes the last IR (λANF) of a definition, in [F.ir] of the build directory *)
  compile_wasm : opaque_access:Global.indirect_accessor ->
                 Certirocq.options -> Names.GlobRef.t -> unit;
  (** Compiles a definition to a WebAssembly module, in [F.wasm] of the build directory *)
}

(** As [Certirocq_registry.scope] *)
type scope = Certirocq_registry.scope = Closure | Library | All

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
