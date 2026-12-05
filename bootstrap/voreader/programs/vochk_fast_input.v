(* Compiles the input unit of vochk_fast.v (vochk_fast.input) to C (build/vochk_fast.input.c),
   as vochk_input.v *)
From CertiRocq.CertiRocqC Require Import Loader.
Require Import voreader vochk_fast.
CertiRocqC Compile --allow-unsafe-erasure --build-dir "build" -O 2 vochk_fast.input.
