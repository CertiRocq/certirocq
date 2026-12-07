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
 | VERIFIED
 | QUOTE_SHARING

type prim = ((Kernames.kername * Kernames.ident) * int * bool)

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
    filename : string;
    ext : string;
    toplevel_name : string;
    prims : prim list;
    inductives_mapping : inductives_mapping;
    extracted_inductives : extract_inductives;
    c_backend : bool; (* CompileIO: print C even with COMPCERT_BACKEND=1 *)
    lbox_opts : lbox_optimizations;
    verified : bool;
    quote_sharing : bool; (* MetaRocq's quotation shares the quoted values of shared subterms *)
    (** Only the verified passes of the pipeline (see [verified_options] in
        theories/Codegen/pipeline_correctness_C.v), without the registered constants
        implemented in C and representations of inductive types. *)
  }

val no_lbox_optimizations : lbox_optimizations

(** Whether some λ□ optimisation is enabled *)
val any_lbox_optimization : lbox_optimizations -> bool

(** The names accepted by [--lbox-opt]: each optimisation P, [all], and [noP] to turn P off
    (the options apply in order: [--lbox-opt all --lbox-opt nocse]) *)
val lbox_opt_names : string list

val check_build_dir : string -> string

val default_options :
  build_dir:string ->
  inductives_mapping:inductives_mapping ->
  extracted_inductives:extract_inductives ->
  unit ->
  options

val make_options :
  build_dir:string ->
  inductives_mapping:inductives_mapping ->
  extracted_inductives:extract_inductives ->
  command_args list ->
  prim list ->
  string ->
  options
