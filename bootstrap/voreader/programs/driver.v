(* Compiles the reader (voreader.main) to C (build/voreader.main.c, which run.sh
   compiles and links) with the bootstrapped compiler, in direct style. The
   optimizations of -O 2 are needed for the loops to run in constant stack space:
   with -O 1, each iteration takes stack space, which overflows on large files. *)
From CertiRocq.CertiRocqC Require Import Loader.
Require Import voreader.
CertiRocqC Compile --build-dir "build" -O 2 voreader.main.
