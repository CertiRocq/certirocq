(* Compiles the reader (voreader.main) to C (build/driver_fast.main.c) in the fast and
   unsafe mode of vochk (see vochk_fast.v and remap_nat.v): nat, positive, N and Z are
   represented by primitive integers. It is the mode fast of build/voreader
   (build_voreader.sh). *)
From CertiRocq.CertiRocqC Require Import Loader.
Require Import voreader.
Require Import remap_nat.
Definition main := let _ := remap_nat.constants in voreader.main.
CertiRocqC Compile --allow-unsafe-erasure --build-dir "build" -O 2 main.
