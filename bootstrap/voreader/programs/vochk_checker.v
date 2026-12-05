(* Compiles the checker unit of vochk (vochk.checker) to C (build/vochk.checker.c), with
   the glue that applies its closure (build/vochk_glue.c), as driver.v compiles the
   reader. Importing voreader declares its primitives (CertiRocq Register). *)
From CertiRocq.CertiRocqC Require Import Loader.
Require Import voreader vochk.
CertiRocqC Compile --build-dir "build" -O 2 vochk.checker.
CertiRocqC Generate Glue --build-dir "build" --output "vochk_glue" [ ].
