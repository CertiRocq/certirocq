type import =
    FromRelativePath of string
  | FromAbsolutePath of string
  | FromLibrary of string * string option
  | LibraryPath of string
  | Link of string

(** This is governed by the global CertiRocq Debug flag *)
val debug : (unit -> Pp.t) -> unit

val make_help_msg : supports_wasm:bool -> string

val string_of_bytestring : Bytestring.String.t -> string
val bytestring_of_string : string -> Bytestring.String.t
val extract_constant : Names.GlobRef.t -> string -> Kernames.kername * Kernames.ident
val debug_mappings : (Kernames.kername * Kernames.ident) list -> unit

(** [bind_remapping_constants env sigma ~exclude extr c] binds the constants with a body
    that [extr] (the mappings of [CertiRocq Extract Inductive To Constants]) maps
    constructors and eliminators to, but those of [exclude], in front of [c]:
    [let _ := fun xs1 => c1 xs1 in ... let _ := fun xsn => cn xsn in c], each applied
    to all its arguments, so that typed erasure can remove their type arguments. Quoting this term declares them before any
    of the declarations that [c] uses, so that they are declared before their uses
    once the remapping has replaced the constructors and [match]es by them. *)
val bind_remapping_constants : Environ.env -> Evd.evar_map -> exclude:Kernames.kername list ->
  Certirocq_options.extract_inductives -> EConstr.t -> Evd.evar_map * EConstr.t

(** {6 Quotation}

    The quotation of terms to MetaRocq programs, which the commands of the plugins
    compile and check: by MetaRocq's quoter, or by the verified reader of .vo files
    (bootstrap/voreader/plugin), which the certirocq command chooses with --quoting
    verified. *)

type quoter = bypass:bool -> opaque_access:Global.indirect_accessor ->
  prims:Pipeline_utils.primitives ->
  Environ.env -> Evd.evar_map -> Constr.t -> Metarocq_template_plugin.Ast0.Env.program

(** Registers the verified quoter: the plugin of the reader does when it is loaded *)
val register_verified_quoter : quoter -> unit

(** Chooses the verified quoter (or MetaRocq's, the default), which must be registered
    when a term is quoted *)
val set_verified_quoting : bool -> unit

(** Whether the verified quoter is chosen *)
val verified_quoting : unit -> bool

(** Whether MetaRocq's quotation shares the quoted values of shared kernel subterms, for
    the commands that are not given [--quote-sharing] themselves: the certirocq command
    sets it with its option [--quote-sharing] *)
val set_quote_sharing : bool -> unit

(** [with_quote_sharing sharing f] runs [f] with MetaRocq's option
    [MetaRocq Quotation Sharing] on, if [sharing] or [set_quote_sharing true], and
    restores the option afterwards; otherwise it runs [f] with the option as it is
    (off by default). With the option on, MetaRocq's quotation caches the quoted value
    of each kernel subterm by physical equality, so that a shared subterm is quoted
    once and gives one shared quoted value: it saves much time and memory on large
    proofs, and costs some on small terms. The verified quoter ignores the option. It
    fails if MetaRocq does not have the option (it has it from MetaRocq#1387). *)
val with_quote_sharing : bool -> (unit -> 'a) -> 'a

(** The quotation of a term, by the chosen quoter. The constants [prims] are implemented
    in C: the verified quoter removes their bodies ([Pipeline_utils.strip_prim_bodies]),
    MetaRocq's leaves it to the caller. *)
(** [check_closed ?gr env sigma c] fails with a user error if [c] depends on variables of
    the section or of the goal, which cannot be quoted to a closed program; [gr] names
    the constant that [c] is, if any. *)
val check_closed : ?gr:Names.GlobRef.t -> Environ.env -> Evd.evar_map -> EConstr.t -> unit

val quote_term_rec : quoter

(** {6 Raw programs}

    The verified quoter gives raw programs: their values stay in the heap of the
    compiled reader, which the compiled compiler and checker read as they are
    (runtime/certirocq_raw.h), without copying them to the OCaml heap and back. The OCaml
    code that reads a program, such as the vanilla compiler, converts it first. *)

(** Whether the program is a raw one. The programs are of type [Ast0.Env.program], of
    MetaRocq's extraction or of that of the plugins, which are the same. *)
val is_raw_program : 'program -> bool

(** Registers the conversion of raw programs to the representation of MetaRocq's
    quotation: the plugin of the reader does *)
val register_raw_to_ml : (Obj.t -> Obj.t) -> unit

(** The program, as an OCaml value of MetaRocq's representation: a copy of it, if it is
    a raw one *)
val ml_program : 'program -> 'program
