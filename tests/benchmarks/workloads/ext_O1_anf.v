(* certirocqc compiled by the extracted compiler (CertiRocq Compile) *)
From CertiRocq.Plugin Require Import CertiRocq.
From MetaRocq.Utils Require Import utils.
Open Scope bs_scope.
Require Import CertiRocq.Compiler.pipeline.
From CertiRocq.CertiRocqC.Compiler Require Import CertiRocqC.
Set Warnings "-primitive-turned-into-axiom".
Set MetaRocq Timing.
Time CertiRocq Compile --build-dir "ext_O1_anf" --time --time-anf -O 1 certirocqc.
