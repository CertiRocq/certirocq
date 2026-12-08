From CertiRocq.Plugin Require Import CertiRocq.
From MetaRocq.Utils Require Import utils.
Open Scope bs_scope.

Require Import CertiRocq.Compiler.pipeline.
From CertiRocq.Plugin Require Import CertiRocq.
From CertiRocq.CertiRocqC.Compiler Require Import CertiRocqC.

Set Warnings "-primitive-turned-into-axiom".

(* At -O 2, whose optimizations of λANF make the compiled compiler faster (it compiles
   itself about 20 % faster than at -O 1), with the verified λ□ optimisations of MetaRocq
   and the inlining of recursors, but for the elimination of common subexpressions,
   which is slow on large programs *)
CertiRocq Compile --time -O 2 --lbox-opt all --lbox-opt nocse certirocqc.
CertiRocq Generate Glue --output "glue" [ ].
