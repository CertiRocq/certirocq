(** * End-to-end correctness of the pipeline with the C code generator

    [CertiRocq_pipeline_correct] in [Compiler/pipeline_correctness.v] goes from a Template
    program to LambdaANF. This file adds the C code generator, with [compile_top_correct] of
    [toplevel_theorems.v]: the C function [body] returns the layout of a value that is related
    to the value of the source program, unless the collector aborts the program. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import ZArith NArith List micromega.Lia.
From compcert Require Import lib.Coqlib lib.Maps lib.Integers common.AST common.Values
     common.Memory common.Globalenvs cfrontend.Ctypes cfrontend.Clight.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Common Require Import Transform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.Utils Require Import utils.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.algebra
  LambdaANF.bounds LambdaANF.toplevel.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness.
From MetaRocq.Template Require Typing.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder.
From CertiRocq.Codegen Require Import toplevel LambdaANF_to_C LambdaANF_to_C_rel
  toplevel_theorems.

Import ListNotations.

(* What the C code generator ran on, when it succeeds on the LambdaANF program [r] *)
Lemma compile_Clight_inv prims (r : LambdaANF_FullTerm) (o : Options) w w' names header prog :
  runState (compile_Clight prims r) o w = (compM.Ret (names, header, prog), w') ->
  exists penv nenv names0,
    LambdaANF_to_C.compile (body_name o) bodyId [] (c_args o) penv (anf_exp r) (anf_cenv r) nenv
    = compM.Ret (names0, header, prog).
Proof.
  destruct r as [[[[[[[[pr penv] cenv] ctag] itag] nenv] fenv] rho] e].
  unfold compile_Clight, Pipeline_utils.LiftErrorLogCertiRocqTrans, Pipeline_utils.timePhase_opt,
    AstCommon.timePhase, anf_exp, anf_cenv.
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put Pipeline_utils.ret compM.runState compM.compM compM.errorT
    Pipeline_utils.debug_msg Pipeline_utils.get_options].
  destruct w.
  destruct (debug o), (Pipeline_utils.time o); cbv beta iota zeta;
    (destruct (LambdaANF_to_C.compile _ _ _ _ _ _ _ _)
       as [msg | [[names0 header0] prog0]] eqn:hcomp; [discriminate |]);
    intros [= _ <- <- _]; exists penv, nenv, names0; exact hcomp.
Qed.

Section EndToEnd.

  (* The source program, the options, and the LambdaANF program that the pipeline produces *)
  Context (next_id : positive) (dbg : bool) (o : Options) (p : Ast.Env.program).
  Context (r : LambdaANF_FullTerm).

  (* The C program *)
  Context (pc : Clight.program).

  Local Notation ge := (globalenv pc).

  (* Its collector, with the invariant [gc_inv], and its pointer test meet their
     specifications. A call of the collector returns with room, or it aborts the program. *)
  Context (gc_inv : heap -> mem -> block -> Z -> Prop)
          (Hgc : collector_ok (anf_cenv r) ge gc_inv (gc_aborted pc))
          (Hptr : is_ptr_spec ge).

  (* The thread info at [tb, tofs] is set up in the memory [m] *)
  Context (tb : block) (tofs : Z) (h : heap) (fs : list frame) (m : mem)
          (Htinfo : tinfo_ok (anf_cenv r) ge gc_inv h fs m tb tofs).

  Local Notation tinfo := (Vptr tb (Ptrofs.repr tofs)).

  (* The function [body] of the C program returns the layout of [v] *)
  Definition body_evaluates (v : term.val) : Prop :=
    exists (w : Values.val) (m' : mem),
      call_evaluates pc bodyId [tinfo] m w m' /\
      value_ref_C (anf_cenv r) pc v m' w.

  (* The collector aborts the program during the call of [body] *)
  Definition collector_aborts : Prop := collector_aborts_in pc bodyId [tinfo] m.

  (* The C function computes every value that the LambdaANF program computes, unless the
     collector aborts the program *)
  Lemma pipeline_C_refines w w' w'' names header prog :
    direct o = true ->
    (100 <= next_id)%positive ->
    runState (CertiRocq_pipeline next_id [] dbg p) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v c t,
      @bstep_fuel _ (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
        (Res v) t ->
      body_evaluates v \/ collector_aborts.
  Proof.
    intros hdirect hid hrun hC hmk v c t hev.
    destruct (CertiRocq_pipeline_scoping _ _ _ _ _ _ _ hdirect hrun)
      as (henv & hcl & hub & habove).
    rewrite henv in hev.
    destruct (compile_Clight_inv _ _ _ _ _ _ _ _ hC) as (penv & nenv & names0 & hcomp).
    assert (hids : forall x, Ensembles.In var (bound_var (anf_exp r)) x -> (100 <= x)%positive).
    { intros x hx. apply habove in hx. lia. }
    exact (compile_top_correct (fuel := nat) (trace := nat * nat) (anf_cenv r) pc gc_inv Hgc Hptr
             tb tofs h fs m Htinfo _ _ _ _ _ _ _ _ hcl hub hids hcomp hmk v c t hev).
  Qed.

  Theorem CertiRocq_pipeline_C_correct w w' w'' names header prog :
    (* The source program is well-typed *)
    wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o) ->
    ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
    (* We use the ANF translation, and do not register primitives *)
    direct o = true ->
    (* The identifiers below 100 are those of the C code *)
    (100 <= next_id)%positive ->
    (* The pipeline and the C code generator succeed *)
    runState (CertiRocq_pipeline next_id [] dbg p) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      exists v_er v_tgt,
        erasure_obseq o p v v_er /\
        eval_eprogram final_wcbv_flags (erased_program o p) v_er /\
        obs_val (erased_tag_map o p) v_er v_tgt /\
        (body_evaluates v_tgt \/ collector_aborts).
  Proof.
    intros hmap hwt hdirect hid hrun hC hmk v hev.
    destruct (CertiRocq_pipeline_correct next_id dbg o p w w' r hmap hwt hdirect hrun v hev)
      as (v_er & v_tgt & c & t & hobs & hev_er & hev_tgt & hv).
    exists v_er, v_tgt. split; [exact hobs|]. split; [exact hev_er|]. split; [exact hv|].
    eapply pipeline_C_refines; eauto.
  Qed.

  (* For a program that computes a value of a first-order inductive type, the C function
     returns the layout of the tree of constructors of the source value, unless the
     collector aborts the program *)
  Theorem CertiRocq_pipeline_C_firstorder w w' w'' names header prog i u args :
    (* The source program is well-typed *)
    wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o) ->
    ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
    (* We use the ANF translation, and do not register primitives *)
    direct o = true ->
    (* The erased program has no axioms nor primitive arrays *)
    wf_eprogram (certirocq_flags env_flags) (erased_program o p) ->
    (* Only the verified erasure passes are used, without inductive mappings *)
    enable_typed_erasure (erasure_config o) = false ->
    enable_unsafe (erasure_config o) = no_unsafe_passes ->
    Pipeline_utils.inductives_mapping o = [] ->
    (* The source program computes a value of a first-order inductive type *)
    ErasureFirstorder.axiom_free p.1 ->
    ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
        (Ast.mkApps (Ast.tInd i u) args) ∥ ->
    ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
    (* The identifiers below 100 are those of the C code *)
    (100 <= next_id)%positive ->
    (* The pipeline and the C code generator succeed *)
    runState (CertiRocq_pipeline next_id [] dbg p) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      exists v_tgt,
        fo_value_ref (erased_program o p).1 (erased_tag_map o p)
          (ErasureCorrectness.compile_value_box (pcuic_env p) (pcuic_term p v) []) v_tgt /\
        (body_evaluates v_tgt \/ collector_aborts).
  Proof.
    intros hmap hwt hdirect hwf htyped hunsafe himap hax hty hfo hid hrun hC hmk v hev.
    destruct (CertiRocq_pipeline_firstorder next_id dbg o p w i u args hmap hwt hdirect hwf
                htyped hunsafe himap hax hty hfo) as (r0 & w0 & hrun0 & hcorr).
    rewrite hrun in hrun0. injection hrun0 as <- <-.
    destruct (hcorr v hev) as (v_tgt & c & t & hev_tgt & hv).
    exists v_tgt. split; [exact hv|]. eapply pipeline_C_refines; eauto.
  Qed.

End EndToEnd.
