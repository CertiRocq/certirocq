(** * The descriptions of the literals of the remapped inductive types

    A mapping of [CertiRocq Extract Inductive To Constants] can name, after its readback
    function, a Gallina constant of type [type_literals]: the description of the literals
    of the remapped type, with which [ERemapLiterals] makes primitive literals of its closed
    values. For instance, the positive numbers of CertiRocq.Plugin.RemapBig, integers of
    which those in [-2^62, 2^62) are unboxed primitive integers:

    [{| lit_cstrs := [LitAffine 2 1; LitAffine 2 0; LitConst 1];
        lit_repr := ReprInt (- 2 ^ 62) (2 ^ 62) |}]

    for the constructors [xI], [xO] and [xH] (the value of [xI p] is [2 * p + 1]). The
    descriptions are trusted, as the remapping: the constant of a constructor must build,
    from the values of its arguments, the value that its description gives, and the
    representation of a value must be that value in the representation of the type.

    This file depends only on the standard library, so that the libraries of remappings
    can give literals without loading the erasure; it is meant to move to MetaRocq, as
    [ERemapLiterals]. *)

From Stdlib Require Import ZArith List.

(** The value of a constructor, from those of its arguments *)
Inductive literal_spec :=
| LitConst (z : Z)    (* a constant constructor, the number [z] *)
(** A constructor of one argument, whose value is a number [z] (a literal of a type
    with numeric literals, not necessarily the same type): the number [a * z + b].
    For instance [S] is [LitAffine 1 1] for [nat], [xO] and [xI] are [LitAffine 2 0]
    and [LitAffine 2 1] for [positive] ([xH] being [LitConst 1]), and [Zneg] is
    [LitAffine (-1) 0] for [Z], of an argument in [positive]. So [xI (xO xH)] is
    [2 * (2 * 1 + 0) + 1 = 5], and [Zneg (xI (xO xH))] is [-5]. *)
| LitAffine (a b : Z)
| LitStringNil        (* the empty string *)
| LitStringCons       (* a byte (a constant constructor of index below 256), followed by a
                         string *)
| LitNone.            (* a constructor that is not part of literals *)

(** The primitive literal of a value of the type, when it has one *)
Inductive literal_repr :=
| ReprInt (lo hi : Z) (* the numbers in [[lo, hi)], as primitive integers (modulo 2^63) *)
| ReprString          (* the strings, as primitive strings *)
| ReprNone.           (* no primitive literals: the literals are built by the constants
                         of their constructors *)

(** The literals of a remapped inductive type: the description of each of its
    constructors, in order, and the representation of its values *)
Record type_literals := { lit_cstrs : list literal_spec; lit_repr : literal_repr }.

Register type_literals as certirocq.remap.type_literals.
