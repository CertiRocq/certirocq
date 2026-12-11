(** {6 The inductive types remapped to constants}

    [CertiRocq Extract Inductive To Constants] represents the values of an inductive type
    as those of a target type, which can be an axiom (implemented in C): each constructor
    becomes a constant and each [match] the application of an eliminator. The mappings
    are typechecked when they are registered ([check_remapping]), and the values can be
    read back by a trusted C function, which builds the Rocq term of a value
    ([read_with]). *)

(** The target type of an inductive type remapped to constants, the C function that
    reads its values back, if any, and the description of its literals, if any *)
type remap_target = {
  remap_ind : Names.inductive;
  remap_type : Names.GlobRef.t;
  remap_readback : string option;
  remap_literals : ERemapLiteralSpec.type_literals option;
}

(** [check_remapping env targets mind trs] checks the mappings [trs] of the inductive
    types of the block [mind], one for each, as the constants of their constructors and
    their eliminator. Each remapped inductive type of [targets] (which includes those of
    [mind]) stands for its target type [T]. Then:
    - the constant of a constructor has the type of the constructor;
    - the eliminator of an inductive type [I] has the type
      [forall P : Type, T -> B_1 -> ... -> B_n -> P], where [B_k] is
      [forall (args of the constructor k), P] when the constructor [k] has arguments,
      [unit -> P] otherwise.

    The remapping happens after erasure, where the eliminator is applied to the erasure
    of [P], a box, unless typed erasure removed its binder (see [ERemapLiterals]).
    Inductive types with parameters or indices, or universe polymorphic ones, are not
    supported. *)
val check_remapping : Environ.env -> remap_target list -> Names.MutInd.t ->
  (Names.Constant.t list * Names.Constant.t) list -> unit

(** [read_literals env ind c] is the description of the literals of [ind] that the
    constant [c] gives (of type [ERemapLiteralSpec.type_literals]): its normal form, which
    must be a closed value describing each of the constructors of [ind]. *)
val read_literals : Environ.env -> Names.inductive -> Names.Constant.t ->
  ERemapLiteralSpec.type_literals

(** {6 Readback}

    A C readback function, of type [constr f(value v)] (runtime/rocq_readback.h), builds
    the term of the value [v] through the functions of rocq_readback.h, which call back
    the plugin. A [constr] is the index of a term in a table of the plugin, as an OCaml
    integer, so that the C code holds no pointer to the OCaml heap. The table lives
    during one readback of a value ([with_readback]). *)

(** [with_readback env ~read_value f] runs [f], within which the C readback functions can
    build terms. [read_value v ty] reads back the value [v] of type [ty]: for a value
    that a readback function reads back in turn ([rocq_readback_value]). Nested calls
    share the table of the outermost one. *)
val with_readback : Environ.env -> read_value:(Obj.t -> Constr.t -> Constr.t) -> (unit -> 'a) -> 'a

(** [read_with env sigma ~name f v ty] is the term that the readback function [f] (of C
    name [name]) gives for the value [v] of type [ty], within [with_readback]: it fails if
    the term does not have type [ty]. *)
val read_with : Environ.env -> Evd.evar_map -> name:string -> (Obj.t -> int) ->
  Obj.t -> Constr.t -> Constr.t
