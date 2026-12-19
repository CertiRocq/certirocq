(* nat as primitive integers, with positive, N and Z (remap_int.v), for the fast and
   unsafe mode of vochk: O = 0, S n = n + 1, and [match n] tests whether n is 0. As for
   the other types, its usual operations are implemented in C (remap_int.c) and only
   the additions, multiplications and powers check that their results stay below
   2^62. The conversions between nat and the binary numbers become identities. Its
   closed numbers become primitive integer literals ([lits_nat]), as those of the other
   types. *)

From Corelib Require Import PrimInt63.
From Stdlib Require Import ZArith Arith.
From Stdlib Require Strings.Byte.
From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
Require Export remap_int.
From CertiRocq.Compiler Require Import ERemapLiteralSpec.

Local Open Scope uint63_scope.

Definition nat_O : int := 0.
Definition nat_S (n : int) : int := PrimInt63.add n 1.
Definition nat_elim {P : Type} (n : int) (fO : unit -> P) (fS : int -> P) : P :=
  if PrimInt63.eqb n 0 then fO tt else fS (PrimInt63.sub n 1).

Definition lits_nat : type_literals :=
  {| lit_cstrs := LitConst 0 :: LitAffine 1 1 :: nil; lit_repr := int_repr |}.

CertiRocq Extract Inductive To Constants [
  nat => [ int [ nat_O nat_S | nat_elim | lits_nat ] ] ].

CertiRocq Register Remapped [
  Nat.succ => "ri_succ",
  Nat.pred => "ri_N_pred",
  Nat.add => "ri_add",
  Nat.tail_add => "ri_add",
  Nat.double => "ri_double",
  Nat.mul => "ri_mul",
  Nat.tail_mul => "ri_mul",
  Nat.sub => "ri_N_sub",
  Nat.eqb => "ri_eqb",
  Nat.leb => "ri_leb",
  Nat.ltb => "ri_ltb",
  Nat.compare => "ri_compare",
  Nat.max => "ri_max",
  Nat.min => "ri_min",
  Nat.even => "ri_even",
  Nat.odd => "ri_odd",
  Nat.pow => "ri_pow",
  Nat.div => "ri_N_div",
  Nat.modulo => "ri_N_modulo",
  Nat.div2 => "ri_N_div2",
  Nat.land => "ri_land",
  Nat.lor => "ri_lor",
  Nat.lxor => "ri_lxor",
  Nat.ldiff => "ri_ldiff",
  (* The conversions *)
  Pos.of_succ_nat => "ri_succ",
  Pos.of_nat => "ri_Z_to_pos",
  Pos.to_nat => "ri_id",
  N.of_nat => "ri_id",
  N.to_nat => "ri_id",
  Z.of_nat => "ri_id",
  Z.to_nat => "ri_Z_to_N",
  Z.abs_nat => "ri_abs",
  Byte.to_nat => "ri_id"
] Include [ Absolute "runtime/remap_int.h" ].
