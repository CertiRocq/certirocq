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
Definition certirocqc_C (opts : Options) (p : Template.Ast.Env.program) hwt hmap :=
  compile opts p hwt hmap.

(** * The pipeline to WebAssembly: λANF compiled by the backend of theories/CodegenWasm,
    and printed in the binary format *)
Definition certirocqc_wasm (opts : Options) (p : Template.Ast.Env.program) hwt hmap :=
  compile_Wasm opts p hwt hmap.

(** The compiler: both pipelines, compiled to one C program, so that the code that they
    share is compiled once. The C wrapper runs the first (to C) or the second (to
    WebAssembly). *)
Definition certirocqc := (certirocqc_C, certirocqc_wasm).
