open Certirocq_vanilla_plugin

val check : opaque_access:Global.indirect_accessor -> Names.GlobRef.t -> unit

val check_module : opaque_access:Global.indirect_accessor -> Names.ModPath.t -> unit
(** Checks the constants and inductive types of a module and of its submodules, and
    fails if one of them does not typecheck *)
