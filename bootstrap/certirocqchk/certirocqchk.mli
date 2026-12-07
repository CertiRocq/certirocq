open Certirocq_vanilla_plugin

(** The flags of the checker: Rocq's (MetaRocq's default_checker_flags), changed by
    the options [--eta] (the eta rules for functions and primitive records, as MetaRocq
    UnsafeCheck: they are not verified, but Rocq's libraries need them),
    [--indices-matter] and [--type-in-type] (or [--no-check-univs]; as Rocq's
    -indices-matter and -type-in-type), and [--no-prop-sub-type] (Prop is not a subtype of Type).
    [Quote_sharing] ([--quote-sharing]) is not one: it is the option of the quotation of the
    checked program (see [Plugin_utils.with_quote_sharing]), which [checker_flags] ignores *)
type flag = Eta | Indices_matter | Type_in_type | No_prop_sub_type | Quote_sharing

val quote_sharing : flag list -> bool

val checker_flags : flag list -> Config0.checker_flags

val check : opaque_access:Global.indirect_accessor ->
  flags:Config0.checker_flags -> Names.GlobRef.t -> unit
(** Checks a global, with the flags [flags] *)

val check_globals : opaque_access:Global.indirect_accessor ->
  flags:Config0.checker_flags -> ?library:Names.DirPath.t -> Names.GlobRef.t list -> unit
(** Checks globals and their dependencies: their environment is checked once, from the
    empty one, each declaration in the environment of the ones before it. With
    [library], only the declarations of that library are checked, the others are
    trusted. A declaration that does not typecheck is left out, and the check goes on;
    then it fails, with all of them. *)

(** The declarations that the check of a module checks (Bootstrapped.scope) *)
type scope = Bootstrapped.scope = Closure | Library | All

val check_scope : opaque_access:Global.indirect_accessor ->
  flags:Config0.checker_flags -> scope:scope -> Names.ModPath.t -> Names.GlobRef.t list -> unit
(** [check_scope ~scope mp globals] checks the globals [globals] of the module [mp], as
    [check_globals], with the declarations that [scope] selects *)

val check_module : opaque_access:Global.indirect_accessor ->
  flags:Config0.checker_flags -> ?scope:scope -> Names.ModPath.t -> unit
(** Checks the constants and inductive types of a module and of its submodules, with
    their dependencies (as [check_scope], by default with the scope [Closure]) *)
