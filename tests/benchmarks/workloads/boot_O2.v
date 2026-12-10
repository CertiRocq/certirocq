(* certirocqc compiled by the bootstrapped compiler (verified C) (CertiRocqC Compile) *)
From CertiRocq.CertiRocqC.Compiler Require Import CertiRocqC.
From CertiRocq.CertiRocqC Require Import Loader.
Set Warnings "-primitive-turned-into-axiom".
Set MetaRocq Timing.
Time CertiRocqC Compile --build-dir "boot_O2" --time -O 2 certirocqc.
