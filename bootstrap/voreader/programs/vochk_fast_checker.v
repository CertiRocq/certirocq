(* Compiles the checker unit of vochk_fast.v (vochk_fast.checker) to C
   (build/vochk_fast.checker.c), as vochk_checker.v. The unit uses the glue of
   vochk_checker.v (build/vochk_glue.c), which does not depend on the program.
   --allow-unsafe-erasure enables the remapping of the inductive types to constants. *)
From CertiRocq.CertiRocqC Require Import Loader.
Require Import voreader vochk_fast.
CertiRocqC Compile --allow-unsafe-erasure --build-dir "build" -O 2 vochk_fast.checker.
