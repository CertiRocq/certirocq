(* The fast, unsafe, mode of vochk and of the reader (--mode fast, see vochk_fast.v
   and voreader_fast.v): the binary numbers positive, N and Z (and nat, remap_nat.v) are
   compiled to primitive integers, which CertiRocq represents unboxed, instead of trees
   of constructors. This file remaps positive, N and Z; remap_nat.v remaps nat to primitive
   integers too, with the conversions between them and nat.

   - A positive, natural or integer is the 63-bit signed integer that it denotes:
     xI p = 2p+1, xO p = 2p, xH = 1, N0 = 0, Npos p = p, Z0 = 0, Zpos p = p,
     Zneg p = -p. Positives and naturals must stay below 2^62, integers in
     [-2^62, 2^62): this is not checked by the constructors below, but it is by the
     arithmetic of remap_int.c (add, sub, mul, succ, double, pow, shifts abort on
     overflow), cheaply.
   - Each constructor becomes the constant below, and each [match] on these types the
     application of its eliminator to the scrutinee and to the branches, as functions of
     the arguments of their constructors (a constant constructor's branch takes [tt]):
     [CertiRocq Extract Inductive To Constants], applied by the erasure pipeline when it
     is given --allow-unverified-remappings. The plugin checks that the constants have
     the types of the constructors and of eliminators of these types, where [int]
     stands for each of them.
   - The usual operations on these types (Pos.add, Z.compare, ...) are implemented in C
     on the integers (remap_int.c), by [CertiRocq Register Remapped], so that they do
     not go through the constructors and eliminators, when the types are remapped.
   - The closed numbers of the program in [-2^62, 2^62) become primitive integer
     literals ([lits_positive], ..., CertiRocq's ERemapLiteralSpec.v), instead of
     applications of the constants of their constructors.

   The constructors and eliminators are Gallina definitions on primitive integers, that
   CertiRocq inlines. As the remapping happens after erasure, the code of the
   operations on positive, N and Z comes before them in the program's environment, while
   CertiRocq's backend requires each constant to be defined before it is used: the
   plugin binds them in front of the program that it compiles, so that they come first.
   The eliminators are polymorphic in the type of their result, which the erasure
   pipeline erases.

   The data that the two units of vochk exchange (the PCUIC environment: its universe
   sets are AVL trees whose heights are Z, its terms have nat indices) must be
   represented in the same way by both: both units use the same remapping. *)

From Corelib Require Import PrimInt63.
From Corelib Require Numbers.Cyclic.Int63.Uint63Axioms.
From Stdlib Require Import ZArith.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require ByteCompare.
From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
From CertiRocq.Compiler Require Import ERemapLiteralSpec.

Local Open Scope uint63_scope.

Definition pos_xI (p : int) : int := PrimInt63.lor (PrimInt63.lsl p 1) 1.
Definition pos_xO (p : int) : int := PrimInt63.lsl p 1.
Definition pos_xH : int := 1.
Definition pos_elim {P : Type} (p : int) (fI fO : int -> P) (fH : unit -> P) : P :=
  if PrimInt63.eqb p 1 then fH tt
  else if PrimInt63.eqb (PrimInt63.land p 1) 1 then fI (PrimInt63.lsr p 1)
  else fO (PrimInt63.lsr p 1).

Definition N_N0 : int := 0.
Definition N_Npos (p : int) : int := p.
Definition N_elim {P : Type} (n : int) (f0 : unit -> P) (fpos : int -> P) : P :=
  if PrimInt63.eqb n 0 then f0 tt else fpos n.

Definition Z_Z0 : int := 0.
Definition Z_Zpos (p : int) : int := p.
Definition Z_Zneg (p : int) : int := PrimInt63.sub 0 p.
Definition Z_elim {P : Type} (z : int) (f0 : unit -> P) (fpos fneg : int -> P) : P :=
  if PrimInt63.eqb z 0 then f0 tt
  else if PrimInt63.ltsb z 0 then fneg (PrimInt63.sub 0 z)
  else fpos z.

(* The literals: the integers that the constructors build, in [-2^62, 2^62) *)
Definition int_repr : literal_repr := ReprInt (- 2 ^ 62)%Z (2 ^ 62)%Z.
Definition lits_positive : type_literals :=
  {| lit_cstrs := LitAffine 2 1 :: LitAffine 2 0 :: LitConst 1 :: nil; lit_repr := int_repr |}.
Definition lits_N : type_literals :=
  {| lit_cstrs := LitConst 0 :: LitAffine 1 0 :: nil; lit_repr := int_repr |}.
Definition lits_Z : type_literals :=
  {| lit_cstrs := LitConst 0 :: LitAffine 1 0 :: LitAffine (-1) 0 :: nil; lit_repr := int_repr |}.

CertiRocq Extract Inductive To Constants [
  positive => [ int [ pos_xI pos_xO pos_xH | pos_elim | lits_positive ] ],
  N => [ int [ N_N0 N_Npos | N_elim | lits_N ] ],
  Z => [ int [ Z_Z0 Z_Zpos Z_Zneg | Z_elim | lits_Z ] ] ].

CertiRocq Register Remapped [
  (* positive *)
  Pos.succ => "ri_pos_succ",
  Pos.pred => "ri_pos_pred",
  Pos.add => "ri_pos_add",
  Pos.add_carry => "ri_pos_add_carry",
  Pos.pred_double => "ri_pos_pred_double",
  Pos.pred_N => "ri_pos_pred_N",
  Pos.sub => "ri_pos_sub",
  Pos.mul => "ri_pos_mul",
  Pos.div2 => "ri_pos_div2",
  Pos.div2_up => "ri_pos_div2_up",
  Pos.compare_cont => "ri_pos_compare_cont",
  Pos.compare => "ri_compare",
  Pos.eqb => "ri_eqb",
  Pos.leb => "ri_leb",
  Pos.ltb => "ri_ltb",
  Pos.max => "ri_max",
  Pos.min => "ri_min",
  Pos.lor => "ri_lor",
  Pos.land => "ri_land",
  Pos.lxor => "ri_lxor",
  Pos.ldiff => "ri_ldiff",
  Pos.Nsucc_double => "ri_succ_double",
  Pos.Ndouble => "ri_double",
  (* N *)
  N.succ => "ri_N_succ",
  N.pred => "ri_N_pred",
  N.add => "ri_add",
  N.sub => "ri_N_sub",
  N.mul => "ri_mul",
  N.compare => "ri_compare",
  N.eqb => "ri_eqb",
  N.leb => "ri_leb",
  N.ltb => "ri_ltb",
  N.max => "ri_max",
  N.min => "ri_min",
  N.double => "ri_double",
  N.succ_double => "ri_succ_double",
  N.succ_pos => "ri_N_succ",
  N.div2 => "ri_N_div2",
  N.even => "ri_even",
  N.odd => "ri_odd",
  N.div => "ri_N_div",
  N.modulo => "ri_N_modulo",
  N.shiftl => "ri_N_shiftl",
  N.shiftr => "ri_N_shiftr",
  N.lor => "ri_lor",
  N.land => "ri_land",
  N.lxor => "ri_lxor",
  N.ldiff => "ri_ldiff",
  (* Z *)
  Z.succ => "ri_succ",
  Z.pred => "ri_pred",
  Z.add => "ri_add",
  Z.sub => "ri_sub",
  Z.mul => "ri_mul",
  Z.opp => "ri_opp",
  Z.abs => "ri_abs",
  Z.sgn => "ri_sgn",
  Z.double => "ri_double",
  Z.succ_double => "ri_succ_double",
  Z.pred_double => "ri_pred_double",
  Z.pos_sub => "ri_sub",
  Z.compare => "ri_compare",
  Z.eqb => "ri_eqb",
  Z.leb => "ri_leb",
  Z.ltb => "ri_ltb",
  Z.geb => "ri_Z_geb",
  Z.gtb => "ri_Z_gtb",
  Z.max => "ri_max",
  Z.min => "ri_min",
  Z.of_N => "ri_id",
  Z.to_N => "ri_Z_to_N",
  Z.abs_N => "ri_abs",
  Z.to_pos => "ri_Z_to_pos",
  Z.div => "ri_Z_div",
  Z.modulo => "ri_Z_modulo",
  Z.quot => "ri_Z_quot",
  Z.rem => "ri_Z_rem",
  Z.even => "ri_even",
  Z.odd => "ri_odd",
  Z.div2 => "ri_Z_div2",
  Z.shiftl => "ri_Z_shiftl",
  Z.shiftr => "ri_Z_shiftr",
  Z.lor => "ri_lor",
  Z.land => "ri_land",
  Z.lxor => "ri_lxor",
  (* A byte is represented by its number (its constructors are constant): its number as
     an N is the byte itself. MetaRocq compares the bytes of its strings by their
     numbers (ByteCompare), which would otherwise be built from the constructors. *)
  (* The conversions between primitive integers and Z: [of_Z] reduces modulo 2^63, which
     the two's complement representation of Z does; [to_Z] aborts on the integers that
     do not fit in Z, [2^62] and more. They would otherwise build and destruct the
     binary numbers with literals, such as [size], a nat, and [wB = 2^63], which does
     not fit. *)
  Uint63Axioms.to_Z => "ri_uint63_to_Z",
  Uint63Axioms.of_Z => "ri_id",
  Uint63Axioms.of_pos => "ri_id",
  Byte.to_N => "ri_id",
  ByteCompare.eqb => "ri_eqb",
  ByteCompare.compare => "ri_compare"
] Include [ Absolute "runtime/remap_int.h" ].
