(* CertiRocq Extract Inductive To Constants with constructors and eliminators defined in
   Gallina: the remapping happens after erasure, which keeps only the declarations that
   the program uses, and the backend requires each constant to be declared before its
   uses. The plugin binds these constants in front of the program, so that they are
   kept and declared before the code that the remapping makes use them. *)

From CertiRocq.Plugin Require Import CertiRocq.
From Corelib Require Import PrimInt63.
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
Definition num_elim (n : int) (fZ fS : int -> int) : int :=
  if PrimInt63.eqb n 0 then fZ 0 else fS (PrimInt63.sub n 1).

CertiRocq Extract Inductive To Constants [ num => [ [ num_Zero num_Succ | num_elim ] ] ].

(* The program mentions the constants after the code that uses [num]: quotation used
   to declare them after this code ("The erased program is not well-formed") *)
Definition constants := (num_Zero, num_Succ, num_elim).
Definition test_after := let r := test in let _ := constants in r.

CertiRocq Compile --allow-unverified-remappings test.
CertiRocq Compile --allow-unverified-remappings test_after.

Check (eq_refl : (CertiEval test) = 6).
Check (eq_refl : (CertiEval test_after) = 6).
