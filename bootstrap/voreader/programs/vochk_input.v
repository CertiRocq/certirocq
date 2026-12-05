(* Compiles the input unit of vochk (vochk.input: the reader and the translation) to C
   (build/vochk.input.c) *)
From CertiRocq.CertiRocqC Require Import Loader.
Require Import voreader vochk.
CertiRocqC Compile --build-dir "build" -O 2 vochk.input.
