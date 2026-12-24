(* The comparisons of bytes and bytestrings in C (CertiRocq.Plugin.PrimBytes), without
   remapping the bytestrings: the programs link (#298) *)

From CertiRocq.Plugin Require Import CertiRocq PrimBytes.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import bytestring.
Import ListNotations.
Set CertiRocq Build Directory "_build".
Set Warnings "-primitive-turned-into-axiom".

Local Open Scope bs_scope.

Definition compares (s : string) : list comparison * list bool :=
  ([String.compare s "ab"; String.compare s "b"; String.compare s "a"],
   [String.eqb s "ab"; String.eqb s "abc"]).

Example compare_strings : (CertiEval (compares "ab")) = ([Eq; Lt; Gt], [true; false]) := eq_refl.
