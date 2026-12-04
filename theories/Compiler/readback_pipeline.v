(** * Readback of the values of CertiRocq's pipeline

    [certirocq_readback] reads back the LambdaANF value computed by the program that
    [CertiRocq_pipeline] produces, as a PCUIC term of the expected type [T]: it decodes the
    constructor tags ([readback_val]), then puts back the parameters and the constructors
    unboxed by the pipeline ([readback_unboxed_at]).

    [CertiRocq_pipeline_readback] shows that, for programs computing values of first-order
    inductive types, it gives back the value of the source program, as
    [CertiRocq_pipeline_firstorder] does for [fo_value_ref], with the same restrictions:
    the verified passes of the untyped erasure, without inductive mappings. The value must
    have its expected type syntactically ([fo_value_unbox]), as in MetaRocq's
    [verified_erasure_pipeline_readback]. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Transform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram EFirstorder.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.Template Require Typing.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.bounds.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness readback
  readback_unbox.

(** The readback of the LambdaANF value [v] computed by the compilation of [p], at the
    expected type [T], with [fuel] for the unboxed constructors *)
Definition certirocq_readback (o : Options) (p : Ast.Env.program) hwt hmap
  (T : PCUICAst.term) (fuel : nat) (v : val) : option PCUICAst.term :=
  match readback_val (erased_tag_map o p hwt hmap) v with
  | Some t => readback_unboxed_at (pcuic_env p) (erased_program o p hwt hmap).1 fuel T t
  | None => None
  end.

(** The map of constructor tags is injective *)
Lemma erased_tag_map_inj (o : Options) (p : Ast.Env.program) hwt hmap :
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  inj_conIdMap (erased_tag_map o p hwt hmap).
Proof.
  intros [hwfg _]. exact (convert_env_inj _ _ _ (wf_env_inductive _ hwfg)).
Qed.

(** The program compiled by [CertiRocq_pipeline] computes a value that reads back to the
    value of the source program *)
Theorem CertiRocq_pipeline_readback (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w i u args
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o))
  (T : PCUICAst.term) :
  (* We use the ANF translation, and do not register primitives *)
  direct o = true ->
  (* The erased program has no axioms nor primitive arrays *)
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  (* Only the verified erasure passes are used, without inductive mappings *)
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  Pipeline_utils.inductives_mapping o = [] ->
  (* The source program computes a value of a first-order inductive type *)
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.mkApps (Ast.tInd i u) args) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
  exists r w',
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') /\
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      (* The value has the expected type [T] *)
      fo_value_unbox (pcuic_env p) (erased_program o p hwt hmap).1 T (pcuic_term p v) ->
      exists v_tgt c t,
        @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
          (Res v_tgt) t /\
        (* The readback succeeds with enough fuel, and gives the value of the source *)
        (exists fuel, certirocq_readback o p hwt hmap T fuel v_tgt = Some (pcuic_term p v)) /\
        (forall fuel x, certirocq_readback o p hwt hmap T fuel v_tgt = Some x ->
          x = pcuic_term p v).
Proof.
  intros hdirect hwf htyped hunsafe himap hax hty hfo.
  destruct (CertiRocq_pipeline_total_correct next_id dbg o p w hwt hmap hdirect hwf)
    as (r & w' & hrun & hcorr).
  exists r, w'. split => // v hev hat.
  destruct (hcorr v hev) as (v_er & v_tgt & c & t & _ & hev_er & hev_tgt & hv).
  destruct (erasure_obseq_firstorder o p hwt hmap i u args v v_er htyped hunsafe himap hax hty hfo
              hev hev_er)
    as [[Σw htree] ->].
  exists v_tgt, c, t. split => //.
  (* The tags *)
  have hrb := readback_val_obs_val _ (erased_tag_map_inj o p hwt hmap hwf) _ _
    (ErasureFirstorder.unbox_fo_tree _ _ _ htree) _ hv.
  rewrite /certirocq_readback hrb.
  (* The parameters and the unboxed constructors *)
  split.
  - destruct (readback_unboxed_at_compile _ _ _ _ hat) as [n hn].
    exists n. exact (hn n (le_n n)).
  - intros fuel x. exact (readback_unboxed_at_sound _ _ _ _ _ _ hat).
Qed.
