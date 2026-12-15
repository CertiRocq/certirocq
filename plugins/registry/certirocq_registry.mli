(** What the plugins of CertiRocq and the certirocq command share.

    The command links this library and none of the plugins: it requires the theory that
    loads the plugin of the compiler or of the checker, which registers its functions
    here. One process loads one of the two extracted plugins at most, CertiRocq.Plugin
    or the vanilla plugin (with the bootstrapped compiler or checker): they register the
    same commands, summaries and library objects of Rocq.

    Nothing here has a type of a plugin, whose data the plugins represent each in their
    own way: the options are given by name, and each plugin converts them. *)

(** {1 Options of the compiler} *)

(** The argument of an option, with its name in the documentation (and for [Name] the
    values allowed) *)
type option_kind =
  | Flag
  | Nat of string
  | String of string
  | Name of string * string list

(** An option: its name without dashes ([O] for [-O], [time-anf] for [--time-anf]) *)
type option_spec = { name : string; kind : option_kind; doc : string }

(** The options of the compiler, with their documentation, from which the help of the
    CertiRocq commands and the options of the certirocq command are made. The grammar
    of the commands ([cargs] in plugins/common/certirocq_commands.mlg) parses the same
    options, and [Certirocq_options.args_of_named] gives their meaning. *)
val compiler_options : option_spec list

(** The λ□ optimisations of [--lbox-opt], and the names it accepts: each optimisation
    P, [all], and [noP] to turn P off *)
val lbox_opt_passes : string list
val lbox_opt_names : string list

(** The λANF settings of [--anf-opt], and the names it accepts: each setting P, [all],
    [noall], and [noP] to turn P off *)
val anf_opt_passes : string list
val anf_opt_names : string list

(** [-O], [--time-anf] *)
val option_flag : option_spec -> string

(** [-O N], [--time-anf] *)
val option_usage : option_spec -> string

(** Options by name, as the command gives them: [(name, argument)], the argument empty
    for a flag (e.g. [("O", "2")], [("lbox-opt", "nocse")], [("build-dir", d)]), in the
    order that they apply *)
type options = (string * string) list

(** The specification of an option given by name; fails with [Invalid_argument] on an
    unknown name, or an argument that the option does not take *)
val check_option : string * string -> option_spec

(** {1 Quotation} *)

(** [--quoting verified]: the definitions are read by the verified reader of .vo files
    (bootstrap/voreader) *)
val verified_quoting : bool ref

(** [--quote-sharing] of the certirocq command, for all the quotations *)
val quote_sharing : bool ref

(** [with_quote_sharing b f]: [f ()], with MetaRocq's option MetaRocq Quotation Sharing
    set when [b] or [!quote_sharing] *)
val with_quote_sharing : bool -> (unit -> 'a) -> 'a

(** {1 Compilers} *)

type compiler = {
  compile_only : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
  (** Compiles a definition to C, in the files [F.c] and [F.h] of the build directory
      (by default [F] is the name of the definition), and returns the path of [F.c] *)
  glue : opaque_access:Global.indirect_accessor -> options -> unit;
  (** Generates the functions that apply closures and read values, in the files of
      [output] in the build directory *)
  build_C : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
  (** Compiles a definition to an executable, linked with the runtime, whose path it
      returns *)
  eval_gr : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> Constr.t;
  (** Evaluates a definition of a first-order type, and returns its value *)
  show_ir : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
  (** Writes the last IR (λANF) of a definition, as [CertiRocq Show IR], in the file of
      [compile_only] but with the extension [.ir], whose path it returns *)
  compile_wasm : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
  (** Compiles a definition to a WebAssembly module, as [CertiRocq Compile Wasm], in the
      file of [compile_only] but with the extension [.wasm], whose path it returns; fails
      if the compiler has no backend to WebAssembly (the vanilla plugin) *)
}

(** The compiler of a plugin, from its functions on its own options ['o]: [options args
    name] makes them, for the default file name [name]; [c_file o] is the C file that
    [compile_only] writes with them *)
val make_compiler :
  options:(options -> string -> 'o) ->
  c_file:('o -> string) ->
  get_name:(Names.GlobRef.t -> string) ->
  compile_only:(opaque_access:Global.indirect_accessor -> 'o -> Names.GlobRef.t -> unit) ->
  glue:(opaque_access:Global.indirect_accessor -> 'o -> Names.GlobRef.t list -> unit) ->
  build_C:(opaque_access:Global.indirect_accessor -> 'o -> Names.GlobRef.t -> string) ->
  eval_gr:(opaque_access:Global.indirect_accessor -> 'o -> Names.GlobRef.t -> Constr.t) ->
  show_ir:(opaque_access:Global.indirect_accessor -> 'o -> Names.GlobRef.t -> unit) ->
  compile_wasm:(opaque_access:Global.indirect_accessor -> 'o -> Names.GlobRef.t -> unit) ->
  compiler

(** The compilers, by name: [ocaml] (CertiRocq.Plugin), [vanilla-ocaml] (the vanilla
    plugin), [bootstrapped] (the bootstrapped compiler that is loaded) *)
val register_compiler : string -> compiler -> unit

(** The compiler of that name; fails if its plugin is not loaded *)
val compiler : string -> compiler

(** {1 Checker} *)

(** The flags of MetaRocq's checker (with let-ins in the types of constructors) *)
type checker_flags = {
  check_univs : bool;
  prop_sub_type : bool;
  indices_matter : bool;
  with_eta : bool;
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
  check_scope : opaque_access:Global.indirect_accessor ->
                flags:checker_flags -> scope:scope ->
                Names.ModPath.t -> Names.GlobRef.t list -> unit;
  (** [check_scope ~scope mp globals] checks the globals [globals] of the module [mp]
      and their dependencies, the declarations that [scope] selects, and fails with all
      those that do not typecheck *)
}

val register_checker : checker -> unit

(** The registered checker; fails if its plugin is not loaded *)
val checker : unit -> checker

(** {1 The reader of .vo files} *)

(** The report of the verified reader of .vo files (Reports.v of MetaRocq/vo-checker) on
    its arguments, as lines: [FILE.vo] (the segments of the file and the failures to
    decode it), with [-h] or [-v] the hashes of what it decodes; [-t FILE.vo ...] the
    hashes of the translation to MetaRocq of the last library, in the environment of
    the others; [-d FILE.vo] the dependencies of the library *)
val register_vo_report : (string list -> string list) -> unit

(** The registered report; fails if the plugin of the reader is not loaded *)
val vo_report : unit -> string list -> string list
