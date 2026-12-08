(* The literals of the remapped types (CertiRocq.Plugin.RemapBig, RemapString): the
   extraction of inductive types to constants makes the closed literals of nat, positive,
   N, Z and of MetaRocq's bytestrings primitive literals (ERemapLiterals.v), those that
   have one: the numbers in [-2^62, 2^62) and the strings. Each check compares a literal
   with a value computed at run time; out of the range, a literal is built by the
   constants of its constructors, from smaller literals. *)

From CertiRocq.Plugin Require Import CertiRocq RemapBig RemapString.
From Corelib Require Import PrimInt63.
From Stdlib Require Import ZArith List.
From MetaRocq.Utils Require Import bytestring.
Import ListNotations.
Set CertiRocq Build Directory "_build".
Set Warnings "-primitive-turned-into-axiom".

Local Open Scope bs_scope.

Definition checks (n : nat) : list bool :=
  [ Nat.eqb (1000 + n) 1001;
    Nat.eqb 0 (n - 1);
    Pos.eqb 1024 (Pos.of_nat (1023 + n));
    N.eqb 255%N (N.of_nat (254 + n));
    Z.eqb (-15)%Z (- 5 * 3 * Z.of_nat n)%Z;
    (* The bounds of the unboxed integers, and beyond *)
    Z.eqb (-4611686018427387904)%Z (- 2 ^ 62 * Z.of_nat n)%Z;
    Z.eqb 4611686018427387903%Z (2 ^ 62 - Z.of_nat n)%Z;
    Z.eqb 4611686018427387904%Z (2 ^ 62 * Z.of_nat n)%Z;
    Z.eqb (-4611686018427387905)%Z (- 2 ^ 62 - Z.of_nat n)%Z;
    Z.eqb 340282366920938463463374607431768211456%Z (2 ^ 128 * Z.of_nat n)%Z;
    (* Strings *)
    String.eqb ("hel" ++ "lo") "hello";
    Nat.eqb (String.length "hello, world") (11 + n);
    String.eqb (String.String "a"%byte (String.String "010"%byte "")) ("a" ++ "
");
    String.eqb "" (String.substring 0 (n - 1) "abc");
    negb (String.eqb "abc" "abd") ].

(* The number of checks that fail, as a primitive integer *)
Definition test : PrimInt63.int :=
  List.fold_left (fun (k : PrimInt63.int) (b : bool) => if b then k else PrimInt63.add k 1%uint63)
    (checks 1) 0%uint63.

Local Close Scope bs_scope.
CertiRocq Compile --allow-unverified-remappings test.
Check (eq_refl : (CertiEval test) = 0%uint63).
