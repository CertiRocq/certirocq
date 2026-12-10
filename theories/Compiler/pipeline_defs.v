(** * Definitions on the programs of [CertiRocq_pipeline] used by the compiler

    The definitions of [pipeline_correctness.v] that the compiler (e.g. [CertiRocq CompileIO],
    see [pipeline_fo.v]) and the readback of the plugins ([readback_defs.v]) use: this file
    imports no proof file, so that building the compiler does not check the correctness
    proofs. [pipeline_correctness.v] exports it. *)

From Stdlib Require Import ZArith NArith List.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Transform.
From MetaRocq.Erasure Require Import EAst EProgram.
From MetaRocq.Erasure Require ECSubst EPrimitive.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.Template Require TemplateProgram.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC.
From MetaRocq.PCUIC Require PCUICAst PCUICProgram.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env.
Require Import LambdaANF.term LambdaANF.state LambdaANF.eval LambdaANF.toplevel.
From CertiRocq Require Import metarocq_pipeline pipeline.

(** ** Observations *)

(** Erased values, as computed by MetaRocq's substitution-based evaluation, can be read back from
    CertiRocq's environment-based values ([fs_value_to_term]): this is the composition of
    MetaRocq's [StepIndex.Values.term_of_val] and of the inverse of
    [eval_SI_to_fuel_sem.convert_vals] (see [pipeline_correctness.fs_value_to_term_convert]). *)

Definition prim_val_of_primitive_value (p : primitive_value) : EPrimitive.prim_val EAst.term :=
  match p with
  | existT t v =>
    match t return AstCommon.prim_value t -> EPrimitive.prim_val EAst.term with
    | AstCommon.primInt => fun i => EPrimitive.prim_int i
    | AstCommon.primFloat => fun f => EPrimitive.prim_float f
    | AstCommon.primString => fun s => EPrimitive.prim_string s
    end v
  end.

Fixpoint fs_value_to_term (v : fuel_sem.value) : EAst.term :=
  match v with
  | Con_v (ind, c) vs => EAst.tConstruct ind (N.to_nat c) (map fs_value_to_term vs)
  | Clos_v rho na b => ECSubst.substl (map fs_value_to_term rho) (EAst.tLambda na b)
  | ClosFix_v rho mfix idx => ECSubst.substl (map fs_value_to_term rho) (EAst.tFix mfix idx)
  | Prim_v p => EAst.tPrim (prim_val_of_primitive_value p)
  end.

(** ** Projections of LambdaANF programs *)

(** The constructor environment, the next free constructor tag, the evaluation environment and
    the LambdaANF expression *)
Definition anf_cenv (r : LambdaANF_FullTerm) : ctor_env := r.1.1.1.1.1.1.2.
Definition anf_ctag (r : LambdaANF_FullTerm) : ctor_tag := r.1.1.1.1.1.2.
Definition anf_env (r : LambdaANF_FullTerm) : eval.env := r.1.2.
Definition anf_exp (r : LambdaANF_FullTerm) : exp := r.2.

(** The LambdaANF program built from the result of ANF conversion ([compile_LambdaANF_ANF]) *)
Definition anf_program_of (e : exp) (data : comp_data) : LambdaANF_FullTerm :=
  (M.empty _, M.empty _, state.cenv data, nect_ctor_tag data, next_ind_tag data, state.nenv data,
   state.fenv data, M.empty _, e).

(** ** Erasure *)

(** The erased program computed by the pipeline *)
Definition erased_program (o : Options) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)) : eprogram :=
  erase_program [] (erasure_config o) (lbox_optimizations o) (Pipeline_utils.inductives_mapping o)
    p hwt hmap.

(** The map from (erased) constructors to LambdaANF constructor tags *)
Definition erased_tag_map (o : Options) (p : Ast.Env.program) hwt hmap : conId_map :=
  top_tgm default_ctor_tag default_ind_tag (inductive_env_east (erased_program o p hwt hmap).1).

(** [erased_program] on the untyped route, for any guard *)
Section ErasedWt.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
(** Erasure on the untyped route, with the inductives mapping [imap], from a typing proof
    [hwt]: this is the erasure of [CertiRocq_pipeline_fo] ([CertiRocq CompileIO]). Its
    correctness relies on the post-erasure passes, λ□ optimisations included, simulating the
    application of the compiled function to its input ([erasure_app_fo.post_app_eval]). *)
Definition erase_program_wt (econf : Erasure.erasure_configuration) (opts : LboxOptimizations)
  (imap : EProgram.inductives_mapping) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 imap) : eprogram :=
  Transform.run (@certirocq_untyped_pipeline guard econf opts) (imap, p)
    (certirocq_untyped_pipeline_pre econf _ imap p hmap hwt).

Definition erased_wt (o : Options) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)) : eprogram :=
  erase_program_wt (erasure_config o) (lbox_optimizations o) (Pipeline_utils.inductives_mapping o)
    p hwt hmap.
End ErasedWt.

(** ** The PCUIC translation of the source program *)

Definition pcuic_env (p : Ast.Env.program) : PCUICAst.PCUICEnvironment.global_env :=
  PCUICProgram.trans_env_env (TemplateToPCUIC.trans_global_env p.1).

Definition pcuic_term (p : Ast.Env.program) (t : Ast.term) : PCUICAst.term :=
  TemplateToPCUIC.trans (TemplateToPCUIC.trans_global_env p.1) t.
