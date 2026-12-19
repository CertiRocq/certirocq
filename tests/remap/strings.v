(* CertiRocq.Plugin.RemapString without importing RemapBig: String.length, in C, returns a
   nat as RemapBig represents it, so RemapString exports RemapBig (#293) *)

From CertiRocq.Plugin Require Import CertiRocq RemapString.
From MetaRocq.Utils Require Import bytestring.
Set CertiRocq Build Directory "_build".
Set Warnings "-primitive-turned-into-axiom".

Local Open Scope bs_scope.

Ltac read_back c :=
  certirocq_eval --allow-unverified-remappings (let x := c in x) (fun v => exact v).
Notation "'ReadBack' c" := ltac:(read_back c) (at level 0, c at level 200, only parsing).

Definition lengths (s : string) := (String.length s, String.length s + 1, Nat.eqb (String.length s) 3).
Example read_lengths : (ReadBack (lengths "abc")) = (3, 4, true) := eq_refl.
