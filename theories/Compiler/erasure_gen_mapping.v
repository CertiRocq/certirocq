(** * The erasure of first-order values with proof fields, with an inductive mapping

    [erasure_guard.v] and [erasure_fo_exact.v] state, for any guard, how the λ□-eta erasure
    pipeline erases first-order values with proof fields ([compile_value_gen]) and
    applications, without inductive mapping. With an inductive mapping [m], the pipeline
    reorders the constructors ([EReorderCstrs]) between the eta-expansion and the λ□
    pipeline ([verified_lbox_eta_erasure_pipeline_mapping_unfold]): the same results hold
    for the trees reordered by [m]. *)

From Stdlib Require Import Program ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Transform.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICProgram.
From MetaRocq.Erasure Require EAst EGlobalEnv EWellformed EWcbvEval EProgram EReorderCstrs.
From MetaRocq.Erasure Require Import EEnvMap.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnv PCUICWfEnvImpl.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure ErasureCorrectness ErasureFirstorder.
From MetaRocq.ErasurePlugin Require Import ErasureFirstorderGen Readback.
From MetaRocq.ErasurePlugin.transforms Require Import RebuildWfEnv ReorderCstrs.
From CertiRocq.Compiler Require Import erasure_guard erasure_fo_exact.
From MetaRocq.PCUIC Require PCUICFirstorderGen PCUICExpandLets PCUICWcbvEval.
From MetaRocq.TemplatePCUIC Require PCUICTransform.
From MetaRocq.Erasure Require EEtaExpand EWcbvEvalNamed.
Import PCUICProgram Common.Transform.Transform.

#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

Section GuardMapping.
Context {guard : abstract_guard_impl}.
#[local] Remove Hints Erasure.fake_guard_impl : typeclass_instances.

(** The mapping pipeline is the λ□ pipeline applied to the reordering of the program of the
    eta-expansion. *)
Lemma verified_lbox_eta_erasure_pipeline_mapping_unfold econf m (p : pcuic_program) pr :
  exists pr1 pr2 (Q : EProgram.eprogram_env) pr3,
  let P := transform lambdabox_eta_expand_transform
    (transform (@erase_transform_noeta guard) (PCUICExpandLets.expand_lets_program p) pr1) pr2 in
  [/\ GlobalContextMap.global_decls Q.1 =
        EReorderCstrs.reorder_env m (GlobalContextMap.global_decls P.1),
      Q.2 = EReorderCstrs.reorder m P.2,
      EReorderCstrs.wf_inductives_mapping (GlobalContextMap.global_decls P.1) m,
      (forall v, EProgram.eval_eprogram_env EWcbvEval.default_wcbv_flags P v ->
        EProgram.eval_eprogram_env EWcbvEval.default_wcbv_flags Q (EReorderCstrs.reorder m v)) &
      transform (@verified_lbox_eta_erasure_pipeline_mapping guard econf) (m, p) pr =
      transform (@verified_lambdabox_pipeline guard econf) Q pr3].
Proof.
  unfold verified_lbox_eta_erasure_pipeline_mapping, verified_lambdabox_pipeline_mapping.
  do 5 (cbn [transform compose]; unfold run, time).
  cbn [transform pcuic_expand_lets_transform_noeta_mapping erase_transform_noeta_mapping
    lambdabox_eta_expand_transform_mapping fst snd].
  match goal with |- context [transform (rebuild_wf_env_transform _ _)
      (transform (reorder_cstrs_transformation _) ?X ?prR) ?prB] =>
    set (X0 := X) in *; set (prR0 := prR) in *; set (prB0 := prB) in * end.
  do 4 eexists. split; last first.
  - reflexivity.
  - move=> v ev.
    have [v' [ev' e']] := preservation (reorder_cstrs_transformation EWcbvEval.default_wcbv_flags)
      X0 v prR0 ev.
    cbn [obseq reorder_cstrs_transformation] in e'. subst v'.
    have [v'' [ev'' e'']] := preservation (rebuild_wf_env_transform true true) _ _ prB0 ev'.
    cbn [obseq rebuild_wf_env_transform] in e''. subst v''. exact ev''.
  - by case: prR0.
  - reflexivity.
  - reflexivity.
Qed.

Lemma fo_erel_reorder Σ m s w :
  EReorderCstrs.wf_inductives_mapping Σ m ->
  fo_erel (fo_ccond Σ) s w ->
  fo_erel (fo_ccond (EReorderCstrs.reorder_env m Σ)) (EReorderCstrs.reorder m s)
    (EReorderCstrs.reorder m w).
Proof.
  move=> wfm. move: s w. apply: fo_erel_ind'.
  - move=> w. constructor.
  - move=> i n sargs args npars [hl hco] hlen hf.
    rewrite EReorderCstrs.optimize_mkApps.
    change (EReorderCstrs.reorder m (EAst.tConstruct i n sargs)) with
      (EAst.tConstruct i (EReorderCstrs.lookup_constructor_ordinal m i n)
        (map (EReorderCstrs.reorder m) sargs)).
    change (EReorderCstrs.reorder m (EAst.tConstruct i n [])) with
      (EAst.tConstruct i (EReorderCstrs.lookup_constructor_ordinal m i n) []).
    apply (fo_erel_construct _ _ _ _ _ npars).
    + rewrite length_map. split.
      * by rewrite lookup_constructor_pars_args_reorder.
      * by rewrite EReorderCstrs.is_coind_reorder.
    + by rewrite !length_map.
    + rewrite -map_skipn. apply Forall2_map.
      eapply Forall2_impl; [exact hf|]. by move=> ? ? [].
Qed.

(** [verified_lbox_eta_erasure_pipeline_firstorder_gen_erel_g], with an inductive mapping:
    the value is related to the tree reordered by [m]. *)
Theorem verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen_erel_m
  (Σ : global_env_ext_map) (HΣ : PCUICTyping.wf_ext Σ) t v
  (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥)
  (fov : PCUICFirstorderGen.firstorder_value_gen Σ v) econf m pr :
  let p := transform (@verified_lbox_eta_erasure_pipeline_mapping guard econf) (m, (Σ, t)) pr in
  exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v' ∥ /\
    fo_erel_block fo_ctrue (EReorderCstrs.reorder m (compile_value_gen Σ v [])) v'.
Proof.
  cbn zeta.
  destruct (verified_lbox_eta_erasure_pipeline_mapping_unfold econf m (Σ, t) pr)
    as [pr1 [pr2 [Q [pr3 [eQ1 eQ2 wfm hevQ ->]]]]].
  have [v1 [ev1 e1]] := preservation
    (PCUICTransform.pcuic_expand_lets_transform_noeta _) (Σ, t) v (proj2 pr) Heval.
  cbn [transform obseq PCUICTransform.pcuic_expand_lets_transform_noeta] in ev1, e1.
  subst v1.
  have [w [ev2 hw]] := preservation erase_transform_noeta _ _ pr1 ev1.
  cbn [obseq erase_transform_noeta] in hw.
  have hwf := correctness erase_transform_noeta _ pr1.
  have hpres := erase_transform_noeta_preserves_inductives_guard _ pr1.
  pose proof (proj1 pr1) as [[wfe _]].
  have fo' : PCUICFirstorderGen.firstorder_value_gen
    (PCUICExpandLets.expand_lets_program (Σ, t)).1 (PCUICExpandLets.trans v) :=
    firstorder_value_gen_trans_gen Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
  have ecv : compile_value_gen (PCUICExpandLets.expand_lets_program (Σ, t)).1
    (PCUICExpandLets.trans v) [] = compile_value_gen Σ v [] :=
    compile_value_gen_trans Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
  move: pr2 pr3 eQ1 eQ2 wfm hevQ ev2 hwf hpres.
  generalize (transform erase_transform_noeta
    (PCUICExpandLets.expand_lets_program (Σ, t)) pr1).
  intros [Σer te] pr2 pr3 eQ1 eQ2 wfm hevQ ev2 hwf hpres.
  destruct hwf as [[wfg wft] _ _].
  cbn [fst snd] in *.
  have [ev2'] := ev2.
  have hww := EWcbvEval.eval_wellformed (efl := EWellformed.all_env_flags)
    Σer eq_refl wfg te w wft ev2'.
  have hrel := erases_fo_erel _ Σer _ wfe fo' hpres w hw hww.
  rewrite ecv in hrel.
  have [w3 [ev3 [[rel _] [val3]]]] :=
    preservation lambdabox_eta_expand_transform (Σer, te) w pr2 ev2.
  cbn [fst] in rel, val3.
  have hrel3 : RerM (compile_value_gen Σ v [])
    (transform lambdabox_eta_expand_transform (Σer, te) pr2).1 w3.
  { cbn [transform lambdabox_eta_expand_transform].
    rewrite lambdabox_eta_expand_program_spec; cbn [fst snd].
    eapply fo_erel_eta; [| |exact hrel|exact rel|exact val3].
    - intros i n. apply EEtaExpand.lookup_constructor_eta_env_gen.
    - intros kn. apply is_coind_eta_expand_env. }
  (* the reordering *)
  have evQ := hevQ w3 ev3.
  have hrelQ : RerM (EReorderCstrs.reorder m (compile_value_gen Σ v [])) Q.1
    (EReorderCstrs.reorder m w3).
  { move: hrel3. rewrite /RerM /Rer => hrel3. rewrite eQ1.
    exact (fo_erel_reorder _ _ _ _ wfm hrel3). }
  have [v' [ev4 obs]] := preservation (verified_lambdabox_pipeline econf) _ _ pr3 evQ.
  exists v'. split; [exact ev4|].
  exact (fo_erel_lambdabox_pipeline_g _ econf _ pr3 _ _ obs hrelQ).
Qed.

Lemma fo_xrel_reorder Σ m s w :
  EReorderCstrs.wf_inductives_mapping Σ m ->
  fo_xrel (fo_ccond Σ) s w ->
  fo_xrel (fo_ccond (EReorderCstrs.reorder_env m Σ)) (EReorderCstrs.reorder m s)
    (EReorderCstrs.reorder m w).
Proof.
  move=> wfm. move: s w. apply: fo_xrel_ind'.
  - constructor.
  - move=> i n sargs args npars [hl hco] hlen hf.
    rewrite EReorderCstrs.optimize_mkApps.
    change (EReorderCstrs.reorder m (EAst.tConstruct i n sargs)) with
      (EAst.tConstruct i (EReorderCstrs.lookup_constructor_ordinal m i n)
        (map (EReorderCstrs.reorder m) sargs)).
    change (EReorderCstrs.reorder m (EAst.tConstruct i n [])) with
      (EAst.tConstruct i (EReorderCstrs.lookup_constructor_ordinal m i n) []).
    apply (fo_xrel_construct _ _ _ _ _ npars).
    + rewrite length_map. split.
      * by rewrite lookup_constructor_pars_args_reorder.
      * by rewrite EReorderCstrs.is_coind_reorder.
    + by rewrite !length_map.
    + rewrite -map_skipn. apply Forall2_map.
      eapply Forall2_impl; [exact hf|]. by move=> ? ? [].
Qed.

(** [lbox_eta_firstorder_gen_value_exact] with an inductive mapping: the pipeline yields the
    reordered compilation of the value. *)
Theorem lbox_eta_firstorder_gen_value_exact_m econf (Σ : global_env_ext_map)
  (HΣ : PCUICTyping.wf_ext Σ) v (fov : PCUICFirstorderGen.firstorder_value_gen Σ v)
  (pv : fo_pval Σ v) m pr :
  (transform (@verified_lbox_eta_erasure_pipeline_mapping guard econf) (m, (Σ, v)) pr).2 =
    EReorderCstrs.reorder m (compile_value_gen Σ v []).
Proof.
  destruct (verified_lbox_eta_erasure_pipeline_mapping_unfold econf m (Σ, v) pr)
    as [pr1 [pr2 [Q [pr3 [eQ1 eQ2 wfm _ ->]]]]].
  have herase := erase_transform_noeta_erases_g _ pr1.
  have hwf := correctness erase_transform_noeta _ pr1.
  have hpres := erase_transform_noeta_preserves_inductives_guard _ pr1.
  pose proof (proj1 pr1) as [[wfe _]].
  have hbx := erase_transform_noeta_bx _ pr1 wfe
    (fo_pval_trans Σ v (PCUICTyping.wf_ext_wf _ HΣ) pv).
  have fo' : PCUICFirstorderGen.firstorder_value_gen
    (PCUICExpandLets.expand_lets_program (Σ, v)).1 (PCUICExpandLets.trans v) :=
    firstorder_value_gen_trans_gen Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
  have ecv : compile_value_gen (PCUICExpandLets.expand_lets_program (Σ, v)).1
    (PCUICExpandLets.trans v) [] = compile_value_gen Σ v [] :=
    compile_value_gen_trans Σ v (PCUICTyping.wf_ext_wf _ HΣ) fov.
  move: pr2 pr3 eQ1 eQ2 wfm herase hwf hpres hbx.
  generalize (transform erase_transform_noeta (PCUICExpandLets.expand_lets_program (Σ, v)) pr1).
  intros [Σer te] pr2 pr3 eQ1 eQ2 wfm herase hwf hpres hbx.
  destruct hwf as [[wfg wft] _ _].
  cbn [fst snd] in *.
  have hrel := fo_erel_bx _ _ _ (erases_fo_erel _ Σer _ wfe fo' hpres te herase wft) hbx.
  rewrite ecv in hrel.
  set (P3 := transform lambdabox_eta_expand_transform (Σer, te) pr2) in *.
  have hrel3 : XerM (compile_value_gen Σ v []) P3.1 P3.2.
  { rewrite /P3. cbn [transform lambdabox_eta_expand_transform].
    rewrite lambdabox_eta_expand_program_spec; cbn [fst snd].
    have h := fo_xrel_eta_term Σer _ _ hrel.
    eapply fo_xrel_mono; [|exact h]. intros i n np na.
    apply fo_ccond_ext.
    - intros i' n'. apply EEtaExpand.lookup_constructor_eta_env_gen.
    - intros kn. apply Readback.is_coind_eta_expand_env. }
  have hrelQ : XerM (EReorderCstrs.reorder m (compile_value_gen Σ v [])) Q.1 Q.2.
  { move: hrel3. rewrite /XerM /Xer => hrel3. rewrite eQ1 eQ2.
    exact (fo_xrel_reorder _ _ _ _ wfm hrel3). }
  exact (fo_xrel_block_eq _ _ _ (fo_xrel_lambdabox_pipeline_tr _ econf _ pr3 hrelQ)).
Qed.

Lemma extends_reorder_env m Σ Σ' :
  EGlobalEnv.extends Σ Σ' ->
  EGlobalEnv.extends (EReorderCstrs.reorder_env m Σ) (EReorderCstrs.reorder_env m Σ').
Proof.
  move=> hext kn d. rewrite !EReorderCstrs.lookup_env_reorder.
  case hl: (EGlobalEnv.lookup_env Σ kn) => [d0|] //= [<-].
  by rewrite (hext _ _ hl).
Qed.

Section App.
Notation VLEM econf := (@verified_lbox_eta_erasure_pipeline_mapping guard econf).

(** The pipeline maps the λ□-eta erasure of [tApp t u] to the application of those of [t] and
    [u] ([lbox_eta_erasure_pipeline_extends_app_gen_g] with an inductive mapping). *)
Lemma lbox_eta_erasure_pipeline_mapping_extends_app_gen_m (Σ : global_env_ext_map) t u m pre
  econf :
  ~ ∥ Extract.isErasable (PCUICExpandLets.expand_lets_program (Σ, PCUICAst.tApp t u)).1 []
      (PCUICExpandLets.trans (PCUICAst.tApp t u)) ∥ ->
  PCUICEtaExpand.expanded Σ [] t ->
  exists pre' pre'',
  let trapp := transform (VLEM econf) (m, (Σ, PCUICAst.tApp t u)) pre in
  let trt := transform (VLEM econf) (m, (Σ, t)) pre' in
  let tru := transform (VLEM econf) (m, (Σ, u)) pre'' in
  (EGlobalEnv.extends trt.1 trapp.1 /\ EGlobalEnv.extends tru.1 trapp.1) /\
  trapp = (trapp.1, EAst.tApp trt.2 tru.2).
Proof.
  intros ner expt.
  have [[wfΣ [T tyapp]]] := proj1 (proj2 pre).
  eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]]; [|apply wfΣ].
  unshelve eexists.
  { split; [exact (proj1 pre)|]. split; [sq; split => //; now eexists|exact (proj2 (proj2 pre))]. }
  unshelve eexists.
  { split; [exact (proj1 pre)|]. split; [sq; split => //; now eexists|exact (proj2 (proj2 pre))]. }
  cbv zeta.
  destruct (verified_lbox_eta_erasure_pipeline_mapping_unfold econf m _ pre)
    as [a1 [a2 [Q [a3 [eQ1 eQ2 wfm _ ->]]]]].
  match goal with |- context [transform (VLEM econf) (m, (Σ, t)) ?pr] =>
    destruct (verified_lbox_eta_erasure_pipeline_mapping_unfold econf m (Σ, t) pr)
      as [b1 [b2 [Qt [b3 [eQt1 eQt2 _ _ ->]]]]] end.
  match goal with |- context [transform (VLEM econf) (m, (Σ, u)) ?pr] =>
    destruct (verified_lbox_eta_erasure_pipeline_mapping_unfold econf m (Σ, u) pr)
      as [c1 [c2 [Qu [c3 [eQu1 eQu2 _ _ ->]]]]] end.
  set (F := transform lambdabox_eta_expand_transform (transform erase_transform_noeta
    (PCUICExpandLets.expand_lets_program (Σ, PCUICAst.tApp t u)) a1) a2) in *.
  set (Ft := transform lambdabox_eta_expand_transform (transform erase_transform_noeta
    (PCUICExpandLets.expand_lets_program (Σ, t)) b1) b2) in *.
  set (Fu := transform lambdabox_eta_expand_transform (transform erase_transform_noeta
    (PCUICExpandLets.expand_lets_program (Σ, u)) c1) c2) in *.
  have [extFt extFu etaFt eqF] : [/\ EGlobalEnv.extends Ft.1 F.1, EGlobalEnv.extends Fu.1 F.1,
    EEtaExpandedFix.isEtaExp F.1 [] Ft.2 & F = (F.1, EAst.tApp Ft.2 Fu.2)] :=
    lbox_eta_app_g (PCUICExpandLets.expand_lets_program (Σ, t)).1
      (PCUICExpandLets.trans t) (PCUICExpandLets.trans u) a1 b1 c1 a2 b2 c2 ner
      (@PCUICExpandLetsCorrectness.expanded_expand_lets extraction_checker_flags Σ
        (PCUICTyping.wf_ext_wf _ wfΣ) [] t expt).
  clearbody F Ft Fu.
  apply: lbox_tail_app_g.
  - rewrite eQt1 eQ1. exact: extends_reorder_env.
  - rewrite eQu1 eQ1. exact: extends_reorder_env.
  - rewrite eQ1 eQt2. apply EEtaExpandedFix.expanded_isEtaExp.
    apply: EReorderCstrs.optimize_expanded_fix => //.
    exact: EEtaExpandedFix.isEtaExp_expanded.
  - destruct Q as [Q1 Q2]. cbn [fst snd] in eQ2 |- *. rewrite eQ2 eQt2 eQu2.
    rewrite {1}eqF. reflexivity.
Qed.
End App.

End GuardMapping.
