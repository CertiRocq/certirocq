From CertiRocq.Plugin Require Import CertiRocq.
From MetaRocq.Utils Require Import utils.
Open Scope bs_scope.

Require Import CertiRocq.Compiler.pipeline.
From CertiRocq.Plugin Require Import CertiRocq.
From CertiRocq.CertiRocqC.Compiler Require Import CertiRocqC.

Set Warnings "-primitive-turned-into-axiom".

(* The comparisons of MetaRocq (of names, lists, levels) combine those of their components
   with [compare_cont c d], which CertiRocq compiles as a function: it computes [d] even
   when [c] decides the result. Inlining it (as its OCaml extraction does, Extraction
   Inline), the β-reductions of erasure then compute [d] only when [c] is [Eq], as in
   the checker. *)
From MetaRocq.Utils Require MRCompare.
CertiRocq Extract Inline [ MetaRocq.Utils.MRCompare.compare_cont ].

(* At -O 2, whose optimizations of λANF make the compiled compiler faster (it compiles
   itself about 20 % faster than at -O 1), with the verified λ□ optimisations of MetaRocq
   and the inlining of recursors, but for the elimination of common subexpressions,
   which is slow on large programs *)
CertiRocq Compile --time -O 2 --lbox-opt all --lbox-opt nocse certirocqc.
CertiRocq Generate Glue --output "glue" [ ].
