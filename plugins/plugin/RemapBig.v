(* The natural and binary numbers nat, positive, N and Z remapped to integers of
   arbitrary size, small ones unboxed and big ones computed by GMP (runtime/remap_big.h):
   requiring this library makes CertiRocq compile them so, with --allow-unverified-remappings,
   instead of as trees of constructors. The bootstrapped compiler and checker of the
   unverified-remap variant are compiled with it (bootstrap/*/remap).

   - A number of any of these types is the integer that it denotes: xI p = 2p+1,
     xO p = 2p, xH = 1, N0 = Z0 = O = 0, Npos p = Zpos p = p, Zneg p = -p, S n = n+1.
     An integer in [-2^62, 2^62) is a primitive integer, unboxed; a larger one is a
     block of the heap, which the collector does not scan (remap_big.h). The type of
     these integers is the axiom [bigint], the target type of the remapping.
   - Each constructor becomes the constant below, and each [match] on these types the
     application of its eliminator to the scrutinee and to the branches, as functions of
     the arguments of their constructors (a constant constructor's branch takes [tt]):
     [CertiRocq Extract Inductive To Constants], applied by the erasure pipeline when it
     is given --allow-unverified-remappings. The plugin checks that the constants have
     the types of the constructors and of eliminators of these types, where [bigint]
     stands for each of them.
   - CertiRocq Eval reads the numbers back as terms of their types, by the C functions
     of runtime/remap_big_readback.c, which are trusted.
   - The closed numbers of the program become integer literals ([lits_positive], ...,
     ERemapLiteralSpec.v), those in [-2^62, 2^62) that the plugin can represent as
     primitive integers: a larger one is built by the constants of its constructors.
   - The usual operations on these types (Pos.add, Z.compare, Nat.sub, ...) are
     implemented in C, by [CertiRocq Register Remapped], so that they do not go through
     the constructors and eliminators, when the types are remapped (without
     --allow-unverified-remappings, their Rocq definitions are compiled). Those that can return a new big number allocate it,
     and take the thread_info ([with tinfo]).

   Nothing checks that these C functions implement the Rocq definitions: they are
   trusted, and tested (remap_big.c). The arithmetic of small numbers is inline, in
   remap_big.h.

   The constructors and eliminators are Gallina definitions, which CertiRocq inlines,
   on the axioms below, which are C functions. The eliminators are polymorphic in the
   type of their result, which the erasure pipeline erases. *)

From CertiRocq.Plugin Require Import Loader PrimInt63.
From Corelib Require Import PrimInt63.
From Corelib Require Numbers.Cyclic.Int63.Uint63Axioms.
From Stdlib Require Import ZArith Arith.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require ByteCompare.
From CertiRocq.Compiler Require Import ERemapLiteralSpec.

Local Open Scope uint63_scope.

(* The integers of arbitrary size, and the small ones from primitive integers *)
Axiom bigint : Type.
Axiom rb_of_int : int -> bigint.
Axioms rb_is_zero rb_is_one rb_is_neg rb_odd : bigint -> bool.
Axioms rb_succ rb_pred rb_double rb_succ_double rb_half rb_opp : bigint -> bigint.

Definition pos_xI (p : bigint) : bigint := rb_succ_double p.
Definition pos_xO (p : bigint) : bigint := rb_double p.
Definition pos_xH : bigint := rb_of_int 1.
(* The erasure pipeline inlines the constructors and eliminators, then β-reduces them:
   a [match] becomes the body of its eliminator, where the scrutinee and the branches
   replace the arguments, and each branch is then applied to the arguments of its
   constructor (MetaRocq's [betared] substitutes the arguments, values or not). The
   eliminators therefore bind the scrutinee, and the arguments that they compute, with
   [let]s, so that the inlined code computes them once. *)
Definition pos_elim {P : Type} (p : bigint) (fI fO : bigint -> P) (fH : unit -> P) : P :=
  let p := p in
  if rb_is_one p then fH tt
  else let q := rb_half p in if rb_odd p then fI q else fO q.

Definition N_N0 : bigint := rb_of_int 0.
Definition N_Npos (p : bigint) : bigint := p.
Definition N_elim {P : Type} (n : bigint) (f0 : unit -> P) (fpos : bigint -> P) : P :=
  let n := n in
  if rb_is_zero n then f0 tt else fpos n.

Definition Z_Z0 : bigint := rb_of_int 0.
Definition Z_Zpos (p : bigint) : bigint := p.
Definition Z_Zneg (p : bigint) : bigint := rb_opp p.
Definition Z_elim {P : Type} (z : bigint) (f0 : unit -> P) (fpos fneg : bigint -> P) : P :=
  let z := z in
  if rb_is_zero z then f0 tt
  else if rb_is_neg z then let p := rb_opp z in fneg p
  else fpos z.

Definition nat_O : bigint := rb_of_int 0.
Definition nat_S (n : bigint) : bigint := rb_succ n.
Definition nat_elim {P : Type} (n : bigint) (fO : unit -> P) (fS : bigint -> P) : P :=
  let n := n in
  if rb_is_zero n then fO tt else let m := rb_pred n in fS m.

(* The literals: the integers that the constructors build, those in [-2^62, 2^62) being
   unboxed primitive integers *)
Definition big_repr : literal_repr := ReprInt (- 2 ^ 62)%Z (2 ^ 62)%Z.
Definition lits_positive : type_literals :=
  {| lit_cstrs := LitAffine 2 1 :: LitAffine 2 0 :: LitConst 1 :: nil; lit_repr := big_repr |}.
Definition lits_N : type_literals :=
  {| lit_cstrs := LitConst 0 :: LitAffine 1 0 :: nil; lit_repr := big_repr |}.
Definition lits_Z : type_literals :=
  {| lit_cstrs := LitConst 0 :: LitAffine 1 0 :: LitAffine (-1) 0 :: nil; lit_repr := big_repr |}.
Definition lits_nat : type_literals :=
  {| lit_cstrs := LitConst 0 :: LitAffine 1 1 :: nil; lit_repr := big_repr |}.

CertiRocq Extract Inductive To Constants [
  positive => [ bigint [ pos_xI pos_xO pos_xH | pos_elim | "rb_readback_positive" | lits_positive ] ],
  N => [ bigint [ N_N0 N_Npos | N_elim | "rb_readback_N" | lits_N ] ],
  Z => [ bigint [ Z_Z0 Z_Zpos Z_Zneg | Z_elim | "rb_readback_Z" | lits_Z ] ],
  nat => [ bigint [ nat_O nat_S | nat_elim | "rb_readback_nat" | lits_nat ] ] ]
  Include [ Library "remap_big_readback.h" ].

CertiRocq Register Remapped [
  (* The constructors and eliminators *)
  rb_of_int => "rb_id",
  rb_is_zero => "rb_is_zero",
  rb_is_one => "rb_is_one",
  rb_is_neg => "rb_is_neg",
  rb_odd => "rb_odd",
  rb_succ => "rb_succ" with tinfo,
  rb_pred => "rb_pred" with tinfo,
  rb_double => "rb_double" with tinfo,
  rb_succ_double => "rb_succ_double" with tinfo,
  rb_half => "rb_half" with tinfo,
  rb_opp => "rb_opp" with tinfo,
  (* positive *)
  Pos.succ => "rb_succ" with tinfo,
  Pos.pred => "rb_pos_pred" with tinfo,
  Pos.add => "rb_add" with tinfo,
  Pos.add_carry => "rb_pos_add_carry" with tinfo,
  Pos.pred_double => "rb_pred_double" with tinfo,
  Pos.pred_N => "rb_pred" with tinfo,
  Pos.sub => "rb_pos_sub" with tinfo,
  Pos.mul => "rb_mul" with tinfo,
  Pos.div2 => "rb_pos_div2" with tinfo,
  Pos.div2_up => "rb_pos_div2_up" with tinfo,
  Pos.compare_cont => "rb_pos_compare_cont",
  Pos.compare => "rb_compare",
  Pos.eqb => "rb_eqb",
  Pos.leb => "rb_leb",
  Pos.ltb => "rb_ltb",
  Pos.max => "rb_max",
  Pos.min => "rb_min",
  Pos.lor => "rb_lor" with tinfo,
  Pos.land => "rb_land" with tinfo,
  Pos.lxor => "rb_lxor" with tinfo,
  Pos.ldiff => "rb_ldiff" with tinfo,
  Pos.Nsucc_double => "rb_succ_double" with tinfo,
  Pos.Ndouble => "rb_double" with tinfo,
  (* N *)
  N.succ => "rb_succ" with tinfo,
  N.pred => "rb_N_pred" with tinfo,
  N.add => "rb_add" with tinfo,
  N.sub => "rb_N_sub" with tinfo,
  N.mul => "rb_mul" with tinfo,
  N.compare => "rb_compare",
  N.eqb => "rb_eqb",
  N.leb => "rb_leb",
  N.ltb => "rb_ltb",
  N.max => "rb_max",
  N.min => "rb_min",
  N.double => "rb_double" with tinfo,
  N.succ_double => "rb_succ_double" with tinfo,
  N.succ_pos => "rb_succ" with tinfo,
  N.div2 => "rb_half" with tinfo,
  N.even => "rb_even",
  N.odd => "rb_odd",
  N.div => "rb_N_div" with tinfo,
  N.modulo => "rb_N_modulo" with tinfo,
  N.pow => "rb_pow" with tinfo,
  N.shiftl => "rb_shiftl" with tinfo,
  N.shiftr => "rb_shiftr" with tinfo,
  N.lor => "rb_lor" with tinfo,
  N.land => "rb_land" with tinfo,
  N.lxor => "rb_lxor" with tinfo,
  N.ldiff => "rb_ldiff" with tinfo,
  (* Z *)
  Z.succ => "rb_succ" with tinfo,
  Z.pred => "rb_pred" with tinfo,
  Z.add => "rb_add" with tinfo,
  Z.sub => "rb_sub" with tinfo,
  Z.mul => "rb_mul" with tinfo,
  Z.opp => "rb_opp" with tinfo,
  Z.abs => "rb_abs" with tinfo,
  Z.sgn => "rb_sgn",
  Z.double => "rb_double" with tinfo,
  Z.succ_double => "rb_succ_double" with tinfo,
  Z.pred_double => "rb_pred_double" with tinfo,
  Z.pos_sub => "rb_sub" with tinfo,
  Z.compare => "rb_compare",
  Z.eqb => "rb_eqb",
  Z.leb => "rb_leb",
  Z.ltb => "rb_ltb",
  Z.geb => "rb_Z_geb",
  Z.gtb => "rb_Z_gtb",
  Z.max => "rb_max",
  Z.min => "rb_min",
  Z.of_N => "rb_id",
  Z.to_N => "rb_Z_to_N",
  Z.abs_N => "rb_abs" with tinfo,
  Z.to_pos => "rb_Z_to_pos",
  Z.div => "rb_Z_div" with tinfo,
  Z.modulo => "rb_Z_modulo" with tinfo,
  Z.quot => "rb_Z_quot" with tinfo,
  Z.rem => "rb_Z_rem" with tinfo,
  Z.even => "rb_even",
  Z.odd => "rb_odd",
  Z.div2 => "rb_half" with tinfo,
  Z.shiftl => "rb_shiftl" with tinfo,
  Z.shiftr => "rb_shiftr" with tinfo,
  Z.lor => "rb_lor" with tinfo,
  Z.land => "rb_land" with tinfo,
  Z.lxor => "rb_lxor" with tinfo,
  (* nat *)
  Nat.succ => "rb_succ" with tinfo,
  Nat.pred => "rb_N_pred" with tinfo,
  Nat.add => "rb_add" with tinfo,
  Nat.tail_add => "rb_add" with tinfo,
  Nat.double => "rb_double" with tinfo,
  Nat.mul => "rb_mul" with tinfo,
  Nat.tail_mul => "rb_mul" with tinfo,
  Nat.sub => "rb_N_sub" with tinfo,
  Nat.eqb => "rb_eqb",
  Nat.leb => "rb_leb",
  Nat.ltb => "rb_ltb",
  Nat.compare => "rb_compare",
  Nat.max => "rb_max",
  Nat.min => "rb_min",
  Nat.even => "rb_even",
  Nat.odd => "rb_odd",
  Nat.pow => "rb_pow" with tinfo,
  Nat.div => "rb_N_div" with tinfo,
  Nat.modulo => "rb_N_modulo" with tinfo,
  Nat.div2 => "rb_half" with tinfo,
  Nat.land => "rb_land" with tinfo,
  Nat.lor => "rb_lor" with tinfo,
  Nat.lxor => "rb_lxor" with tinfo,
  Nat.ldiff => "rb_ldiff" with tinfo,
  (* The conversions between the types, which are identities or clamp *)
  Pos.of_succ_nat => "rb_succ" with tinfo,
  Pos.of_nat => "rb_Z_to_pos",
  Pos.to_nat => "rb_id",
  N.of_nat => "rb_id",
  N.to_nat => "rb_id",
  Z.of_nat => "rb_id",
  Z.to_nat => "rb_Z_to_N",
  Z.abs_nat => "rb_abs" with tinfo,
  (* A byte is represented by its number (its constructors are constant, 2k+1 for the
     byte k), as a nat and as an N *)
  Byte.to_nat => "rb_id",
  Byte.to_N => "rb_id",
  (* The conversions between primitive integers and Z: [of_Z] reduces modulo 2^63;
     [to_Z] is the unsigned integer. They would otherwise build and destruct the binary
     numbers with literals, such as [size], a nat, and [wB = 2^63]. *)
  Uint63Axioms.to_Z => "rb_uint63_to_Z" with tinfo,
  Uint63Axioms.of_Z => "rb_uint63_of_Z",
  Uint63Axioms.of_pos => "rb_uint63_of_Z"
] Include [ Library "remap_big.h", Link "gmp" ].
