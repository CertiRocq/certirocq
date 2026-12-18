type command_args =
 | TYPED_ERASURE
 | NO_INLINING
 | UNVERIFIED_REMAPPINGS
 | BYPASS_QED
 | CPS
 | TIME
 | TIMEANF
 | OPT of int
 | DEBUG
 | CARGS of int
 | ANFVARIANT of int
 | BUILD_DIR of string
 | OUTPUT_SUFFIX of string
 | ENTRY_POINT of string
 | OUTPUT of string
 | C_BACKEND
 | LBOX_OPT of string
 | ANF_OPT of string
 | VERIFIED
 | QUOTE_SHARING

(* A constant implemented by a C function: its name and the function's, the number of
   arguments of its wrapper with those that the function does not take (types and proofs,
   see [Pipeline_utils.primitive]), and whether the function takes the thread info *)
type prim = ((Kernames.kername * Kernames.ident) * (int * bool list) * bool)

type inductive_mapping = Kernames.inductive * (string * int list)
type inductives_mapping = inductive_mapping list

type extract_inductive = { cstrs : Kernames.kername list; elim : Kernames.kername }
type extract_inductives = (Kernames.kername * extract_inductive list) list

(** The optional λ□ optimisations ([recursor_inlining.LboxOptimizations]), all off by default:
    MetaRocq's ([Optimizations.optimizations]) and the inlining of the recursors *)
type lbox_optimizations =
  { inline_recursors : bool;
    specialize_instances : bool;
    common_subexpressions : bool;
    lbox_iota : bool;
    lbox_case_id : bool;
    lbox_fix_eta : bool;
    lbox_case_fun : bool;
    lbox_let_fun : bool;
    lift_constants : bool;
  }

(** The settings of the λANF pipeline that [--anf-opt] turns on or off
    ([Pipeline_utils.AnfFlag]) *)
type anf_flag =
  | Anf_lambda_lift
  | Anf_inline_wrappers
  | Anf_inline_known
  | Anf_inline_before
  | Anf_inline_after
  | Anf_dpe
  | Anf_unthunk
  | Anf_literals
  | Anf_case
  | Anf_eta
  | Anf_spec
  | Anf_apply

type options =
  { typed_erasure : bool;
    no_inlining : bool;
    unverified_remappings : bool;
    bypass_qed : bool;
    cps : bool;
    time : bool;
    time_anf : bool;
    olevel : int;
    debug : bool;
    args : int;
    anf_variant : int;
    build_dir : string;
    overwrite : bool;
    (* The commands may write over existing files: only in a build directory that was
       given ([Set CertiRocq Build Directory] or --build-dir), see [output_file] *)
    output_given : bool;
    (* --output named the files, which the commands write as given, see [output_file] *)
    filename : string;
    ext : string;
    toplevel_name : string;
    prims : prim list;
    inductives_mapping : inductives_mapping;
    extracted_inductives : extract_inductives;
    c_backend : bool; (* CompileIO: print C even with COMPCERT_BACKEND=1 *)
    lbox_opts : lbox_optimizations;
    anf_opts : (anf_flag * bool) list;
    (* The λANF settings turned on (true) or off (false) by --anf-opt, in order, on top of
       the defaults of -O and --anf-variant ([Pipeline_utils.anf_overrides]) *)
    verified : bool;
    quote_sharing : bool; (* MetaRocq's quotation shares the quoted values of shared subterms *)
    (** Only the verified passes of the pipeline (see [verified_options] in
        theories/Codegen/pipeline_correctness_C.v), without the registered constants
        implemented in C and unboxed constructors. The reorderings of constructors
        ([CertiRocq Extract Inductives]) are kept. *)
  }

val no_lbox_optimizations : lbox_optimizations

(** The names accepted by [--lbox-opt]: each optimisation P, [all], and [noP] to turn P off
    (the options apply in order: [--lbox-opt all --lbox-opt nocse]) *)
val lbox_opt_names : string list

(** The names accepted by [--anf-opt]: each λANF setting P, [all], and [noP] to turn P off
    (the options apply in order, after the defaults of [-O] and [--anf-variant]) *)
val anf_opt_names : string list

(** The options given by name, as [Certirocq_registry.options] (the certirocq command):
    [(name, argument)], the argument empty for a flag. Fails on an unknown name, or an
    argument that the option does not take. *)
val args_of_named : (string * string) list -> command_args list

val check_build_dir : string -> string

(** [output_file o path] is [path], a file that a command is about to write. Fails if
    the file exists, unless it is under the build directory and [o.overwrite] (a build
    directory was given), or a command of this process wrote it. With [named], [path]
    is a file of the program, named after [o.filename]: if --output gave that name
    ([o.output_given]), it is written as given. *)
val output_file : ?named:bool -> options -> string -> string

(** [warn_overridden ~what ~registered prims] warns (certirocq-override-registration, on
    by default) about each constant of [prims], implemented in C by the command [what]
    ("Extract Constants", "Register"), that [registered] implements with another C
    function: [prims] override them (#299). *)
val warn_overridden : what:string -> registered:prim list -> prim list -> unit

(** Fails on the options that name the generated files and functions ([--output],
    [--output-suffix], [--entry-point]): [CertiRocq Eval] names them itself *)
val check_eval_args : command_args list -> unit

val default_options :
  build_dir:string option ->
  inductives_mapping:inductives_mapping ->
  extracted_inductives:extract_inductives ->
  unit ->
  options

val make_options :
  build_dir:string option ->
  inductives_mapping:inductives_mapping ->
  extracted_inductives:extract_inductives ->
  command_args list ->
  prim list ->
  string ->
  options
