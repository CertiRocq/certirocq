open Certirocq_vanilla_plugin

(** The flags of the checker: Rocq's (MetaRocq's default_checker_flags), changed by
    the options [--eta] (the eta rules for functions and primitive records, as MetaRocq
    UnsafeCheck: they are not verified, but Rocq's libraries need them),
    [--indices-matter] and [--type-in-type] (or [--no-check-univs]; as Rocq's
    -indices-matter and -type-in-type), and [--no-prop-sub-type] (Prop is not a subtype of Type) *)
type flag = Eta | Indices_matter | Type_in_type | No_prop_sub_type

val checker_flags : flag list -> Config0.checker_flags

val check : opaque_access:Global.indirect_accessor ->
  flags:Config0.checker_flags -> Names.GlobRef.t -> unit
(** Checks a global, with the flags [flags] *)

val check_globals : opaque_access:Global.indirect_accessor ->
  flags:Config0.checker_flags -> Names.GlobRef.t list -> unit
(** Checks globals and their dependencies, and fails at the first declaration that does
    not typecheck: their environment is checked once, from the empty one, each declaration
    in the environment of the ones before it *)

val check_module : opaque_access:Global.indirect_accessor ->
  flags:Config0.checker_flags -> Names.ModPath.t -> unit
(** Checks the constants and inductive types of a module and of its submodules, with
    their dependencies (as [check_globals]), and fails at the first declaration that does
    not typecheck *)
