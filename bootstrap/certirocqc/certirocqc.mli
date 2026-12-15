open Certirocq_vanilla_plugin
open Plugin_utils

val compile_only : opaque_access:Global.indirect_accessor ->
                   Certirocq.options -> Names.GlobRef.t -> import list -> unit
val build_C : opaque_access:Global.indirect_accessor ->
              Certirocq.options -> Names.GlobRef.t -> import list -> string
val compile_C : opaque_access:Global.indirect_accessor ->
                Certirocq.options -> Names.GlobRef.t -> import list -> unit
val generate_glue_only : opaque_access:Global.indirect_accessor ->
                         Certirocq.options -> Names.GlobRef.t -> unit
val show_ir : opaque_access:Global.indirect_accessor ->
              Certirocq.options -> Names.GlobRef.t -> unit
val compile_wasm : opaque_access:Global.indirect_accessor ->
                   Certirocq.options -> Names.GlobRef.t -> unit
val glue_command : opaque_access:Global.indirect_accessor ->
                   Certirocq.options -> Names.GlobRef.t list -> unit
val eval_gr : opaque_access:Global.indirect_accessor ->
              Certirocq.options -> Names.GlobRef.t -> import list -> Constr.t
val eval : opaque_access:Global.indirect_accessor -> Certirocq.options ->
           Environ.env -> Evd.evar_map -> EConstr.t -> import list -> Constr.t
