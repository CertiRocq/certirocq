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
    [let _ := c1 in ... let _ := cn in c]. Quoting this term declares them before any
    of the declarations that [c] uses, so that they are declared before their uses
    once the remapping has replaced the constructors and [match]es by them. *)
val bind_remapping_constants : Environ.env -> Evd.evar_map -> exclude:Kernames.kername list ->
  Certirocq_options.extract_inductives -> EConstr.t -> Evd.evar_map * EConstr.t
