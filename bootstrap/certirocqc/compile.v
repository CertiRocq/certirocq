From CertiRocq.Plugin Require Import CertiRocq.
From MetaRocq.Utils Require Import utils.
Open Scope bs_scope.

Require Import CertiRocq.Compiler.pipeline.
From CertiRocq.Plugin Require Import CertiRocq.
From CertiRocq.CertiRocqC.Compiler Require Import CertiRocqC.

Set Warnings "-primitive-turned-into-axiom".

(* At -O 2, whose optimizations of λANF make the compiled compiler faster (it compiles
   itself about 20 % faster than at -O 1) *)
CertiRocq Compile --time -O 2 certirocqc.
CertiRocq Generate Glue --output "glue" [ ].
