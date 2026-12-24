(* The readback of the values of the types remapped by CertiRocq.Plugin.RemapBig and
   RemapString, by their readback functions in C (runtime/remap_big_readback.c,
   remap_string_readback.c), with untyped and typed erasure: the numbers small and big
   (beyond the unboxed integers, [-2^62, 2^62)), and the bytestrings, alone and in the
   values of other types. *)

From CertiRocq.Plugin Require Import CertiRocq RemapBig RemapString.
From Corelib Require Import PrimInt63.
From Stdlib Require Import ZArith List.
From MetaRocq.Utils Require Import bytestring.
Import ListNotations.
Set CertiRocq Build Directory "_build".
Set Warnings "-primitive-turned-into-axiom".

Ltac read_back c :=
  certirocq_eval --allow-unverified-remappings (let x := c in x) (fun v => exact v).
Notation "'ReadBack' c" := ltac:(read_back c) (at level 0, c at level 200, only parsing).
Ltac read_back_typed c :=
  certirocq_eval --typed-erasure --allow-unverified-remappings (let x := c in x) (fun v => exact v).
Notation "'ReadBackTyped' c" := ltac:(read_back_typed c) (at level 0, c at level 200, only parsing).

(* Computed at run time from [n], so that they are not literals *)
Definition zs (n : Z) : list Z :=
  [0; n; -n; 2 ^ 62 * n - 1; - 2 ^ 62 * n; - 2 ^ 62 * n - 1; 2 ^ 100 * n; - 2 ^ 100 * n + 3]%Z.

Example read_Z : (ReadBack (zs 1)) = zs 1 := eq_refl.
Example read_Z_typed : (ReadBackTyped (zs 7)) = zs 7 := eq_refl.

Definition others (n : nat) : positive * N * nat * N :=
  (Pos.of_nat (1023 + n), N.of_nat n, 6 * 7 + n, (2 ^ 80 + N.of_nat n)%N).

Example read_others : (ReadBack (others 1)) = others 1 := eq_refl.
Example read_others_typed : (ReadBackTyped (others 0)) = others 0 := eq_refl.

(* Shifting 0 gives 0, even by amounts too large to shift other numbers by (#301) *)
Definition shifts (n : N) : list N * list Z :=
  ([N.shiftl 0 (2 ^ 62 * n); N.shiftl 0 (2 ^ 100 * n); N.shiftr 5 (2 ^ 62 * n)]%N,
   [Z.shiftl 0 (2 ^ 62 * Z.of_N n); Z.shiftr 0 (- 2 ^ 100 * Z.of_N n);
    Z.shiftl (-5) (- 2 ^ 62 * Z.of_N n)]%Z).

Example read_shifts : (ReadBack (shifts 1)) = ([0; 0; 0]%N, [0; 0; -1]%Z) := eq_refl.

Local Open Scope bs_scope.

Definition strings (s : string) : list string := [""; s; String.append s "cd"].

Example read_strings : (ReadBack (strings "ab")) = strings "ab" := eq_refl.
Example read_strings_typed : (ReadBackTyped (strings "x")) = strings "x" := eq_refl.
