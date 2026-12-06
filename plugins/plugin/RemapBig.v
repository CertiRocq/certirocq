(* The natural and binary numbers nat, positive, N and Z remapped to integers of
   arbitrary size, small ones unboxed and big ones computed by GMP (runtime/remap_big.h):
   requiring this library makes CertiRocq compile them so, with --allow-unverified-remappings,
   instead of as trees of constructors. The bootstrapped compiler and checker of the
   unverified-remap variant are compiled with it (bootstrap/*/remap).

   - A number of any of these types is the integer that it denotes: xI p = 2p+1,
     xO p = 2p, xH = 1, N0 = Z0 = O = 0, Npos p = Zpos p = p, Zneg p = -p, S n = n+1.
     An integer in [-2^62, 2^62) is a primitive integer, unboxed; a larger one is a
     block of the heap, which the collector does not scan (remap_big.h).
   - Each constructor becomes the constant below, and each [match] on these types the
     application of its eliminator to the scrutinee and to the branches, as functions of
     the arguments of their constructors (a constant constructor's branch takes one
     argument, which it ignores): [CertiRocq Extract Inductive To Constants], applied by
     the erasure pipeline when it is given --allow-unverified-remappings.
   - The usual operations on these types (Pos.add, Z.compare, Nat.sub, ...) are
     implemented in C, by [CertiRocq Register], so that they do not go through the
     constructors and eliminators. Those that can return a new big number allocate it,
     and take the thread_info ([with tinfo]).

   Nothing checks that these C functions implement the Rocq definitions: they are
   trusted, and tested (remap_big.c). The arithmetic of small numbers is inline, in
   remap_big.h.

   The constructors and eliminators are Gallina definitions, which CertiRocq inlines,
   on primitive integers and on the axioms below, which are C functions. As the
   remapping happens after erasure, their types do not matter: their results are typed
   [int] and the eliminators take no type argument, which the remapped [match]es would
   not give. *)

From CertiRocq.Plugin Require Import Loader PrimInt63.
From Corelib Require Import PrimInt63.
From Corelib Require Numbers.Cyclic.Int63.Uint63Axioms.
From Stdlib Require Import ZArith Arith.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require ByteCompare.

Local Open Scope uint63_scope.

Axioms rb_is_zero rb_is_one rb_is_neg rb_odd : int -> bool.
Axioms rb_succ rb_pred rb_double rb_succ_double rb_half rb_opp : int -> int.

Definition pos_xI (p : int) : int := rb_succ_double p.
Definition pos_xO (p : int) : int := rb_double p.
Definition pos_xH : int := 1.
(* The erasure pipeline inlines the constructors and eliminators, then β-reduces them:
   a [match] becomes the body of its eliminator, where the scrutinee and the branches
   replace the arguments, and each branch is then applied to the arguments of its
   constructor (MetaRocq's [betared] substitutes the arguments, values or not). The
   eliminators therefore bind the scrutinee, and the arguments that they compute, with
   [let]s, so that the inlined code computes them once. *)
Definition pos_elim (p : int) (fI fO fH : int -> int) : int :=
  let p := p in
  if rb_is_one p then fH 0
  else let q := rb_half p in if rb_odd p then fI q else fO q.

Definition N_N0 : int := 0.
Definition N_Npos (p : int) : int := p.
Definition N_elim (n : int) (f0 fpos : int -> int) : int :=
  let n := n in
  if rb_is_zero n then f0 0 else fpos n.

Definition Z_Z0 : int := 0.
Definition Z_Zpos (p : int) : int := p.
Definition Z_Zneg (p : int) : int := rb_opp p.
Definition Z_elim (z : int) (f0 fpos fneg : int -> int) : int :=
  let z := z in
  if rb_is_zero z then f0 0
  else if rb_is_neg z then let p := rb_opp z in fneg p
  else fpos z.

Definition nat_O : int := 0.
Definition nat_S (n : int) : int := rb_succ n.
Definition nat_elim (n : int) (fO fS : int -> int) : int :=
  let n := n in
  if rb_is_zero n then fO 0 else let m := rb_pred n in fS m.

CertiRocq Extract Inductive To Constants [
  positive => [ [ pos_xI pos_xO pos_xH | pos_elim ] ],
  N => [ [ N_N0 N_Npos | N_elim ] ],
  Z => [ [ Z_Z0 Z_Zpos Z_Zneg | Z_elim ] ],
  nat => [ [ nat_O nat_S | nat_elim ] ] ].

CertiRocq Register [
  (* The constructors and eliminators *)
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
  ByteCompare.ByteN.to_N => "rb_id",
  (* The conversions between primitive integers and Z: [of_Z] reduces modulo 2^63;
     [to_Z] is the unsigned integer. They would otherwise build and destruct the binary
     numbers with literals, such as [size], a nat, and [wB = 2^63]. *)
  Uint63Axioms.to_Z => "rb_uint63_to_Z" with tinfo,
  Uint63Axioms.of_Z => "rb_uint63_of_Z",
  Uint63Axioms.of_pos => "rb_uint63_of_Z"
] Include [ Library "remap_big.h" ].
