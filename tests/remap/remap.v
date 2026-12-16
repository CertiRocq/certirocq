(* CertiRocq Extract Inductive To Constants with constructors and eliminators defined in
   Gallina: the remapping happens after erasure, which keeps only the declarations that
   the program uses, and the backend requires each constant to be declared before its
   uses. The plugin binds these constants in front of the program, so that they are
   kept and declared before the code that the remapping makes use them. *)

From CertiRocq.Plugin Require Import CertiRocq.
From CertiRocq.Compiler Require Import ERemapLiteralSpec.
From Corelib Require Import PrimInt63.
From Stdlib Require Import List ZArith.
Import ListNotations.
Set CertiRocq Build Directory "_build".
Set Warnings "-primitive-turned-into-axiom".

Local Open Scope uint63_scope.

(* Unary numbers... *)
Inductive num := Zero | Succ (n : num).

Fixpoint double (n : num) : num :=
  match n with Zero => Zero | Succ n => Succ (Succ (double n)) end.

Fixpoint to_int (n : num) : int :=
  match n with Zero => 0 | Succ n => PrimInt63.add (to_int n) 1 end.

(* The program does not mention the constants of the remapping: they used to be
   dropped by erasure, then declared as axioms by the remapping ("Axioms found") *)
Definition test := to_int (double (Succ (Succ (Succ Zero)))).

(* ... represented by primitive integers *)
Definition num_Zero : int := 0.
Definition num_Succ (n : int) : int := PrimInt63.add n 1.
Definition num_elim {P : Type} (n : int) (fZ : unit -> P) (fS : int -> P) : P :=
  if PrimInt63.eqb n 0 then fZ tt else fS (PrimInt63.sub n 1).

(* Its closed values are primitive integers (literals), and its values are read back by
   num_readback, in C (num_readback.c, which dune compiles) *)
Definition num_literals : type_literals :=
  {| lit_cstrs := [LitConst 0; LitAffine 1 1]; lit_repr := ReprInt 0 (2 ^ 62)%Z |}.

(* The descriptions of literals must describe each constructor, and be closed *)
Definition num_literals_short : type_literals :=
  {| lit_cstrs := [LitConst 0]; lit_repr := ReprInt 0 (2 ^ 62)%Z |}.
Fail CertiRocq Extract Inductive To Constants [
  num => [ int [ num_Zero num_Succ | num_elim | num_literals_short ] ] ].
Axiom some_spec : literal_spec.
Definition num_literals_open : type_literals :=
  {| lit_cstrs := [LitConst 0; some_spec]; lit_repr := ReprNone |}.
Fail CertiRocq Extract Inductive To Constants [
  num => [ int [ num_Zero num_Succ | num_elim | num_literals_open ] ] ].
Fail CertiRocq Extract Inductive To Constants [
  num => [ int [ num_Zero num_Succ | num_elim | num_Zero ] ] ].

CertiRocq Extract Inductive To Constants [
  num => [ int [ num_Zero num_Succ | num_elim | "num_readback" | num_literals ] ] ]
  Include [ "num_readback.h" ].

(* The program mentions the constants after the code that uses [num]: quotation used
   to declare them after this code ("The erased program is not well-formed") *)
Definition constants := (num_Zero, num_Succ, @num_elim).
Definition test_after := let r := test in let _ := constants in r.

CertiRocq Compile --allow-unverified-remappings test.
CertiRocq Compile --allow-unverified-remappings test_after.

Check (eq_refl : (CertiEval test) = 6).
Check (eq_refl : (CertiEval test_after) = 6).

(* The readback of the values of num, with untyped and typed erasure (where the
   eliminator does not take the erasure of the type of its result) *)
Ltac read_back c :=
  certirocq_eval --allow-unverified-remappings (let x := c in x) (fun v => exact v).
Notation "'ReadBack' c" := ltac:(read_back c) (at level 0, c at level 200, only parsing).
Ltac read_back_typed c :=
  certirocq_eval --typed-erasure --allow-unverified-remappings (let x := c in x) (fun v => exact v).
Notation "'ReadBackTyped' c" := ltac:(read_back_typed c) (at level 0, c at level 200, only parsing).

Definition nums := (double (Succ (Succ Zero)), Zero, Succ (double (Succ Zero))).
Example read_nums : (ReadBack nums) = nums := eq_refl.
Example read_nums_typed : (ReadBackTyped nums) = nums := eq_refl.

(* The values of other types are read back as before, as the values in a num *)
Example read_mixed : (ReadBack (to_int (Succ Zero), [double (Succ Zero)])) =
  (1, [Succ (Succ Zero)]) := eq_refl.

(* An eliminator implemented in C (cnum_elim.c): the remapped [match]es apply it to the
   erasure of the type of their result first, whatever the erasure, and its wrapper drops
   it *)
Inductive cnum := CZero | CSucc (n : cnum).
Axiom cnum_elim : forall {P : Type}, int -> (unit -> P) -> (int -> P) -> P.
CertiRocq Register [ cnum_elim => "cnum_elim" with tinfo ] Include [ Absolute "cnum_elim.h" ].
CertiRocq Extract Inductive To Constants [
  cnum => [ int [ num_Zero num_Succ | cnum_elim ] ] ].

Fixpoint cnum_to_int (n : cnum) : int :=
  match n with CZero => 0 | CSucc n => PrimInt63.add (cnum_to_int n) 1 end.
Definition cnum_ints := (cnum_to_int CZero, cnum_to_int (CSucc (CSucc CZero))).
Example elim_in_C : (ReadBack cnum_ints) = (0, 2) := eq_refl.
Example elim_in_C_typed : (ReadBackTyped cnum_ints) = (0, 2) := eq_refl.
