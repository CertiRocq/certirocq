open Plugin_utils

type command_args = Certirocq_options.command_args
type prim = Certirocq_options.prim
type inductive_mapping = Certirocq_options.inductive_mapping
type inductives_mapping = Certirocq_options.inductives_mapping
type extract_inductive = Certirocq_options.extract_inductive
type extract_inductives = Certirocq_options.extract_inductives
type options = Certirocq_options.options

val default_options : unit -> options
val make_options : command_args list -> prim list -> string -> options

(* Register primitive operations and associated include file *)
(* With [~remapped:true] (CertiRocq Register Remapped), the registrations are used only
   with --allow-unverified-remappings *)
val register : ?remapped:bool -> prim list -> import list -> unit

val register_inductives : inductives_mapping -> unit
(* The mappings of [CertiRocq Extract Inductive To Constants], with the target types and
    readback functions of the inductive types, and the C files of these functions *)
val register_constant_inductives : extract_inductives -> Certirocq_remap.remap_target list ->
  import list -> unit
val get_global_remap_targets : unit -> Certirocq_remap.remap_target list
val register_unboxed : (string * string) list -> unit
val register_inlines : Kernames.kername list -> unit

val get_name : Names.GlobRef.t -> string

(** The MetaRocq program [p], as MetaRocq's quotation represents it in OCaml, from its
    representation by a program compiled by CertiRocq (the reader of .vo files, see
    bootstrap/voreader/plugin), where the sets of universes and of constraints are in a
    block with the proof that they are well-formed *)
val unfix_program : Obj.t -> Obj.t

(* Support for running dynamically linked certirocq-compiled programs *)
type readback_function = Obj.t -> int
type certirocq_run_function = (unit -> Obj.t) * (string * readback_function) list

(* [register_certirocq_run global_id fresh_name function readbacks]. A same global_id
  can be compiled multiple times with different definitions, fresh_name indicates
  the version used this time. [readbacks] are the C readback functions of the remapped
  inductive types linked with the program, by their names (see Certirocq_remap). *)
val register_certirocq_run : string -> string -> (unit -> Obj.t) ->
  (string * readback_function) list -> unit
val run_certirocq_run : string -> certirocq_run_function

module type CompilerInterface = sig
  type name_env
  val compile : Pipeline_utils.coq_Options -> Ast0.Env.program -> ((name_env * Clight.program) * Clight.program) CompM.error * Bytestring.String.t
  val printProg : Clight.program -> name_env -> string -> import list -> unit

  val generate_glue : Pipeline_utils.coq_Options -> Ast0.Env.global_declarations -> 
    (((name_env * Clight.program) * Clight.program) * Bytestring.String.t list) CompM.error

  (** The pipeline to WebAssembly, if the compiler has one: the module, in the binary
      format *)
  val compile_wasm :
    (Pipeline_utils.coq_Options -> Ast0.Env.program ->
     Bytestring.String.t CompM.error * Bytestring.String.t) option
end

module CompileFunctor (CI : CompilerInterface) : sig
  val compile_only : opaque_access:Global.indirect_accessor ->
                     options -> Names.GlobRef.t -> import list -> unit
  val generate_glue_only : opaque_access:Global.indirect_accessor ->
                           options -> Names.GlobRef.t -> unit
  val build_C : opaque_access:Global.indirect_accessor ->
                options -> Names.GlobRef.t -> import list -> string
  (** Compiles to C, then to an executable linked with the runtime, whose path it
      returns *)

  val compile_C : opaque_access:Global.indirect_accessor ->
                  options -> Names.GlobRef.t -> import list -> unit
  val show_ir : opaque_access:Global.indirect_accessor ->
                options -> Names.GlobRef.t -> unit
  val compile_wasm : opaque_access:Global.indirect_accessor ->
                     options -> Names.GlobRef.t -> unit
  (** Compiles to a WebAssembly module, in the build directory; fails if [CI] has no
      backend to WebAssembly *)

  val glue_command : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t list -> unit
  val eval_gr : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> import list -> Constr.t
  val eval : opaque_access:Global.indirect_accessor -> options -> Environ.env -> Evd.evar_map -> EConstr.t -> import list -> Constr.t
end

val compile_only : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> import list -> unit
val generate_glue_only : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> unit
val build_C : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> import list -> string
val compile_C : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> import list -> unit
val show_ir : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> unit
val compile_wasm : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> unit
val glue_command : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t list -> unit
val eval_gr : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> import list -> Constr.t
val eval : opaque_access:Global.indirect_accessor -> options -> Environ.env -> Evd.evar_map -> EConstr.t -> import list -> Constr.t
