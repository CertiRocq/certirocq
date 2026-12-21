(** * The λbox-eta erasure pipeline on a first-order value, syntactically *)

From Stdlib Require Import Program ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Transform.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICFirstorder PCUICClassification PCUICNormalization
  PCUICWcbvEval PCUICProgram.
From MetaRocq.Erasure Require EAst EGlobalEnv ErasureFunctionProperties.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnvImpl.
From MetaRocq.Erasure Require Import EFirstorder.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure ErasureCorrectness ErasureFirstorder.
From MetaRocq.PCUIC Require PCUICFirstorderGen.
From MetaRocq.ErasurePlugin Require ErasureFirstorderGen.
From MetaRocq.Erasure Require EEnvMap EEtaExpand EEtaExpandSim.
From CertiRocq.Compiler Require Import eta_expand_env.

Import PCUICProgram Common.Transform.Transform.
#[local] Coercion EEnvMap.GlobalContextMap.global_decls : EEnvMap.GlobalContextMap.t >-> EAst.global_declarations.
#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

(** Syntactic counterpart of [verified_lbox_eta_erasure_pipeline_firstorder]: the pipeline maps
    a first-order value (a program evaluating to itself) to its [compile_value_box] tree. *)
Lemma lbox_eta_firstorder_value econf (Σ : global_env_ext_map)
  (HΣ : PCUICTyping.wf_ext Σ) (axfree : PCUICClassification.axiom_free Σ) v i u args
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ)
  (ty : PCUICTyping.typing Σ [] v (PCUICAst.mkApps (PCUICAst.tInd i u) args))
  (fo : @PCUICFirstorder.firstorder_ind Σ (PCUICFirstorder.firstorder_env Σ) i)
  (ev : PCUICWcbvEval.eval Σ v v) pr :
  (transform (@verified_lbox_eta_erasure_pipeline fake_guard_impl econf) (Σ, v) pr).2 =
  compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].
Proof.
  have [pr1 [pr2 [pr3 ->]]] := verified_lbox_eta_erasure_pipeline_unfold econf (Σ, v) pr.
  set P1 := PCUICExpandLets.expand_lets_program (Σ, v) in pr1 pr2 pr3 *.
  set P2 := transform erase_transform_noeta P1 pr1 in pr2 pr3 *.
  have hpost2 : post erase_transform_noeta P2 := correctness _ _ _.
  have hv := fo_v Σ HΣ v v i u args (sq ty) fo (sq ev).
  have eqtr : PCUICExpandLets.trans v = v.
  { clear -hv. move: v hv. eapply PCUICFirstorder.firstorder_value_inds.
    intros. rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
    f_equal. ELiftSubst.solve_all. }
  have hvt : PCUICFirstorder.firstorder_value (PCUICExpandLets.trans_global_env Σ.1, Σ.2) [] v.
  { eapply PCUICExpandLetsCorrectness.expand_lets_preserves_fo in hv; eauto. now rewrite eqtr in hv. }
  have wft : PCUICTyping.wf_ext (PCUICExpandLets.trans_global Σ).
  { exact (@PCUICExpandLetsCorrectness.trans_wf_ext extraction_checker_flags Σ HΣ). }
  have eP1 : P1 = PCUICExpandLets.expand_lets_program (Σ, v) := eq_refl.
  have nin : PCUICSN.NormalizationIn P1.1.
  { rewrite eP1. apply Normalisation. exact wft. }
  have ty1 : PCUICTyping.typing P1.1 [] P1.2
    (PCUICAst.mkApps (PCUICAst.tInd i u) (map PCUICExpandLets.trans args)).
  { rewrite eP1. pose proof (PCUICExpandLetsCorrectness.expand_lets_sound ty) as X1.
    rewrite PCUICExpandLetsCorrectness.trans_mkApps in X1. exact X1. }
  have ax1 : PCUICClassification.axiom_free P1.1.
  { rewrite eP1. now eapply (PCUICExpandLetsCorrectness.trans_axiom_free Σ). }
  have fo1 : PCUICFirstorder.firstorder_ind P1.1 (PCUICFirstorder.firstorder_env P1.1) i.
  { rewrite eP1. cbn. eapply (PCUICExpandLetsCorrectness.trans_firstorder_ind Σ); eauto. }
  have ev1 : PCUICWcbvEval.eval P1.1 P1.2 v.
  { have h : PCUICWcbvEval.eval (PCUICExpandLets.trans_global_env Σ.1) (PCUICExpandLets.trans v)
      (PCUICExpandLets.trans v).
    2: { move: h. rewrite {2}eqtr. by []. }
    unshelve eapply (PCUICExpandLetsCorrectness.trans_wcbveval (cf := extraction_checker_flags)
      (Σ := (Σ.1, Σ.2))).
    all: first [exact ev | apply HΣ | now eapply PCUICExpandLetsCorrectness.trans_wf, HΣ
      | now eapply PCUICClosedTyp.subject_closed in ty]. }
  destruct (erase_tranform_noeta_firstorder (p := P1) (pr := pr1) (normalization_in := nin)
    ty1 ax1 fo1 ev1 P2 eq_refl) as (hpres & _ & fo2).
  have e2 : P2.2 = ErasureFunctionProperties.compile_value_erase v [].
  { rewrite (erase_transform_noeta_fo_gen P1 pr1 _ P2 eq_refl) eP1 /= ?eqtr //. }
  set w := ErasureFunctionProperties.compile_value_erase v [] in e2 fo2 *.
  destruct hpost2 as [[wfg2 wft2] _ _]. rewrite e2 in wft2.
  have ctor2 : EEtaExpandSim.ctor_tree P2.1.(EEnvMap.GlobalContextMap.global_decls) w.
  { eapply (erase_ctor_tree (PCUICExpandLets.trans_global Σ)); [apply wft|exact hvt|exact hpres]. }
  set P3 := transform lambdabox_eta_expand_transform P2 pr2 in pr3 *.
  have e3 : P3 = (P3.1, w).
  { have e3 : P3.2 = w.
    { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
      rewrite lambdabox_eta_expand_program_spec; cbn [fst snd]; rewrite e2.
      eapply (EEtaExpandSim.ctor_tree_eta_id (efl := EWellformed.all_env_flags)); [reflexivity|reflexivity|exact wft2|exact ctor2]. }
    rewrite -e3. exact: surjective_pairing. }
  move: pr3. rewrite e3 => pr3.
  have fo3 : firstorder_evalue P3.1 w.
  { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
    rewrite lambdabox_eta_expand_program_spec; cbn [fst snd].
    exact (eta_expand_env_firstorder_evalue _ _ fo2). }
  have hpres3 : erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) P3.1.
  { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
    rewrite lambdabox_eta_expand_program_spec; cbn [fst snd].
    exact (eta_expand_env_preserves_inductives _ _ hpres). }
  have E : EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 w) [] =
    compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].
  { rewrite compile_evalue_strip //. subst w.
    apply (compile_evalue_erase (PCUICExpandLets.trans_global Σ) P3.1) => //. apply wft. }
  have [foi] := v_t_firstorder_ind Σ HΣ v v i u args (sq ty) fo (sq ev) _ hpres3.
  rewrite -E in foi.
  rewrite (transform_lambda_box_firstorder P3.1 econf w pr3 fo3 foi). exact E.
Qed.

(** A closed term of a first-order inductive type is not erasable, also after let-expansion
    (it evaluates to a constructor of a non-propositional inductive). *)
Lemma expand_lets_not_erasable_firstorder (Σ : global_env_ext_map) (HΣ : PCUICTyping.wf_ext Σ)
  (axfree : PCUICClassification.axiom_free Σ) t i u args
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ)
  (ty : PCUICTyping.typing Σ [] t (PCUICAst.mkApps (PCUICAst.tInd i u) args))
  (fo : @PCUICFirstorder.firstorder_ind Σ (PCUICFirstorder.firstorder_env Σ) i) :
  ~ ∥ Extract.isErasable (PCUICExpandLets.expand_lets_program (Σ, t)).1 []
      (PCUICExpandLets.trans t) ∥.
Proof.
  have nin : PCUICSN.NormalizationIn Σ by apply Normalisation.
  have [v ev] := PCUICNormalization.wcbv_normalization (fst HΣ) axfree ty.
  set Σx := (PCUICExpandLets.expand_lets_program (Σ, t)).1.
  have wfx : PCUICTyping.wf_ext Σx.
  { exact (@PCUICExpandLetsCorrectness.trans_wf_ext extraction_checker_flags Σ HΣ). }
  have tyx : PCUICTyping.typing Σx [] (PCUICExpandLets.trans t)
    (PCUICAst.mkApps (PCUICAst.tInd i u) (map PCUICExpandLets.trans args)).
  { pose proof (PCUICExpandLetsCorrectness.expand_lets_sound ty) as X1.
    rewrite PCUICExpandLetsCorrectness.trans_mkApps in X1. exact X1. }
  have fox : PCUICFirstorder.firstorder_ind Σx (PCUICFirstorder.firstorder_env Σx) i.
  { cbn. eapply (PCUICExpandLetsCorrectness.trans_firstorder_ind Σ); eauto. }
  have evx : PCUICWcbvEval.eval Σx (PCUICExpandLets.trans t) (PCUICExpandLets.trans v).
  { unshelve eapply (PCUICExpandLetsCorrectness.trans_wcbveval (cf := extraction_checker_flags)
      (Σ := (Σ.1, Σ.2))).
    all: first [exact ev | apply HΣ | now eapply PCUICExpandLetsCorrectness.trans_wf, HΣ
      | now eapply PCUICClosedTyp.subject_closed in ty]. }
  move=> [ise].
  have isev := EArities.Is_type_eval Σx _ _ (fst wfx) evx ise.
  have tyv := PCUICClassification.subject_reduction_eval (wfΣ := fst wfx) tyx evx.
  have hv := PCUICFirstorder.firstorder_value_spec Σx _ i u _ (fst wfx) PCUICTyping.localenv_nil
    tyv (PCUICWcbvEval.eval_to_value _ _ _ evx) fox.
  destruct hv as [i' n ui u' args' pandi _ _ hnp].
  move: hnp. by rewrite (EArities.isErasable_Propositional wfx isev).
Qed.

(** Variant for first-order types in the sense of [fo_type_inst]. *)
Lemma expand_lets_not_erasable_firstorder_gen (Σ : global_env_ext_map) (HΣ : PCUICTyping.wf_ext Σ)
  (axfree : PCUICClassification.axiom_free Σ) t T
  (Normalisation : forall Σ, PCUICTyping.wf_ext Σ -> PCUICSN.NormalizationIn Σ)
  (ty : PCUICTyping.typing Σ [] t T)
  (fo : PCUICFirstorderGen.fo_type_inst Σ T) :
  ~ ∥ Extract.isErasable (PCUICExpandLets.expand_lets_program (Σ, t)).1 []
      (PCUICExpandLets.trans t) ∥.
Proof.
  have nin : PCUICSN.NormalizationIn Σ by apply Normalisation.
  have [v ev] := PCUICNormalization.wcbv_normalization (fst HΣ) axfree ty.
  set Σx := (PCUICExpandLets.expand_lets_program (Σ, t)).1.
  have wfx : PCUICTyping.wf_ext Σx.
  { exact (@PCUICExpandLetsCorrectness.trans_wf_ext extraction_checker_flags Σ HΣ). }
  have fov := ErasureFirstorderGen.firstorder_value_gen_eval Σ t v T HΣ ty ev fo.
  have fox : PCUICFirstorderGen.firstorder_value_gen Σx (PCUICExpandLets.trans v) :=
    ErasureFirstorderGen.firstorder_value_gen_trans_gen Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
  have evx : PCUICWcbvEval.eval Σx (PCUICExpandLets.trans t) (PCUICExpandLets.trans v).
  { unshelve eapply (PCUICExpandLetsCorrectness.trans_wcbveval (cf := extraction_checker_flags)
      (Σ := (Σ.1, Σ.2))).
    all: first [exact ev | apply HΣ | now eapply PCUICExpandLetsCorrectness.trans_wf, HΣ
      | now eapply PCUICClosedTyp.subject_closed in ty]. }
  move=> [ise].
  have isev := EArities.Is_type_eval Σx _ _ (fst wfx) evx ise.
  destruct fox as [i' n ui args' mdecl idecl cdecl _ _ _ hnp _].
  move: hnp. by rewrite (EArities.isErasable_Propositional wfx isev).
Qed.
