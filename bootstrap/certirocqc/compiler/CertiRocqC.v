From MetaRocq.Utils Require Import utils.
Open Scope bs_scope.

Require Import CertiRocq.Compiler.pipeline.
From CertiRocq.Common Require Import Pipeline_utils.
Require Import ExtLib.Structures.Monad.
Import Monads.
Import MonadNotation.
Import ListNotations.

(** * The main CertiRocq pipeline, with MetaRocq's erasure and C-code generation *)
Definition next_id := 100%positive.

Definition pipeline (o : Options) (p : Template.Ast.Env.program) hwt hmap :=
  CertiRocq.Compiler.pipeline.pipeline o p hwt hmap.
  
Definition compile (opts : Options) (p : Template.Ast.Env.program) hwt hmap :=
  run_pipeline _ _ opts p (fun _ => pipeline opts p hwt hmap).
  
Transparent CertiRocq.Compiler.pipeline.compile.

(* [hwt] and [hmap] are proofs, so erasure removes their uses: the C wrapper passes placeholders *)
Definition certirocqc (opts : Options) (p : Template.Ast.Env.program) hwt hmap :=
  compile opts p hwt hmap.
