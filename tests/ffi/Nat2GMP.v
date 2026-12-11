From MetaRocq Require Import Show.
From CertiRocq.Plugin Require Import CertiRocq.
(* The programs use primitives, which MetaRocq quotes as axioms: CertiRocq implements them *)
Set Warnings "-primitive-turned-into-axiom".
From Corelib Require Import Nat BinNums PrimInt63 PrimString.
From Stdlib Require Import ZArith.
Set CertiRocq Build Directory "_build".
Definition test_gmp :=
  msg_info (show (GMP.nat_case_dummy GMP.zero (fun _ => GMP.zero) (fun _ => GMP.one))).

CertiRocq Eval --allow-unverified-remappings --time --debug test_gmp.

(* The eliminator of nat is a C function: under untyped erasure, the remapped [match]es
   apply it to the erasure of the type of their result first, which nat_case_dummy takes
   (z_nat_case_untyped_erasure), while typed erasure removes this argument (nat_case,
   below) *)
CertiRocq Extract Inductive To Constants [
  nat => [ GMP.t [ GMP.zero GMP.succ | GMP.nat_case_dummy ] ] ].

Definition testzi :=
  let g := Uint63Axioms.to_Z 1000%uint63 in
  msg_info (show g).

CertiRocq Show IR --allow-unverified-remappings --debug testzi.
CertiRocq Eval --allow-unverified-remappings --debug testzi.

Notation " f $ x " := (f x) (only parsing, at level 100, x at next level, right associativity).

Eval compute in CertiEval msg_info (show $ Uint63Axioms.to_Z 100%uint63).

CertiRocq Extract Inductive To Constants [
  nat => [ GMP.t [ GMP.zero GMP.succ | GMP.nat_case ] ] ].

Definition testzi2 :=
  let g := Uint63Axioms.to_Z 1000%uint63 in
  msg_info (show g).

CertiRocq Show IR --allow-unverified-remappings --typed-erasure --debug testzi2.
CertiRocq Eval --allow-unverified-remappings --typed-erasure --debug testzi2.

Definition testzib :=
  show (match Nat.add 2 3 with
  | 0 => 0
  | S n => n
  end).

CertiRocq Show IR --allow-unverified-remappings --typed-erasure --debug testzib.
CertiRocq Eval --allow-unverified-remappings --typed-erasure --debug testzib.

Eval compute in CertiEvalTyped testzib.

CertiRocq Register [
  Corelib.Init.Nat.pred => "z_nat_pred" with tinfo,
  Corelib.Init.Nat.add => "z_add" with tinfo
] Include [ ].

Definition test_add_override :=
  show (Nat.add 1 1005).

CertiRocq Show IR --allow-unverified-remappings --typed-erasure --debug test_add_override.
CertiRocq Eval --allow-unverified-remappings --typed-erasure --debug --time test_add_override.
