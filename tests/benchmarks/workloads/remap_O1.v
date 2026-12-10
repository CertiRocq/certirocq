(* certirocqc compiled by the bootstrapped compiler with remapped inductives (unverified-remap C) (CertiRocqC Compile) *)
From CertiRocq.CertiRocqC.Compiler Require Import CertiRocqC.
From CertiRocq.CertiRocqC.Remap Require Import Loader.
Set Warnings "-primitive-turned-into-axiom".
Set MetaRocq Timing.
Time CertiRocqC Compile --build-dir "remap_O1" --time -O 1 certirocqc.
