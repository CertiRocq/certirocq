(** * MetaRocq erasure lemmas stated for [fake_guard_impl], generic in the guard *)
From Stdlib Require Import Program ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Common Require Import Transform config.
From MetaRocq.Utils Require Import bytestring utils.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICProgram PCUICFirstorderGen
  PCUICExpandLets PCUICExpandLetsCorrectness PCUICWcbvEval PCUICTyping PCUICInversion.
From MetaRocq.PCUIC Require Import PCUICNormal.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnvImpl.
From MetaRocq.Erasure Require EAstUtils EPretty Extract EProgram EConstructorsAsBlocks
  EEtaExpand EEtaExpandedFix EWellformed.
From MetaRocq.Erasure Require Import EWcbvEvalNamed ErasureFunction ErasureFunctionProperties.
From MetaRocq.Erasure Require Import EFirstorder EEnvMap.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure ErasureCorrectness Readback
  ErasureFirstorder ErasureFirstorderGen.
From MetaRocq.ErasurePlugin.transforms Require Import GuardedToUnguardedFix
  RebuildWfEnv RemoveParams RemoveMatchOnBox InlineProjections
  ConstructorsAsBlocks CoInductiveToInductive PushForce ReorderCstrs Unboxing
  ConstsToValues Inlining ImplementBox ImplementLazyForce.
From MetaRocq.TemplatePCUIC Require PCUICTransform.
From CertiRocq.Compiler Require Import eta_expand_env.
Import EProgram PCUICProgram.
Import PCUICTransform (pcuic_expand_lets_transform_noeta).
Import Common.Transform.Transform.

#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

Import Extract EWellformed EEnvMap.GlobalContextMap EAstUtils.

Section Guard.
  Context {guard : abstract_guard_impl}.
  #[local] Remove Hints Erasure.fake_guard_impl : typeclass_instances.

  Import PCUICAst PCUICAstUtils PCUICEtaExpand PCUICWfEnv EWcbvEval.

  (** [ErasureFirstorderGen.erase_transform_noeta_erases] *)
  Lemma erase_transform_noeta_erases_g (p : pcuic_program) pr :
    Extract.erases p.1 [] p.2 (transform erase_transform_noeta p pr).2.
  Proof.
    destruct p as [Σ t]. move: pr. cbn.
    unfold erase_program, erase_pcuic_program; cbn -[ErasureFunction.erase PCUICWfEnv.abstract_make_wf_env_ext].
    intros pr.
    match goal with
    | |- Extract.erases _ _ _ (ErasureFunction.erase ?X_type ?X ?Γ ?t ?wt) =>
      eapply (ErasureFunction.erases_erase (X_type := X_type) (X := X) wt)
    end.
    reflexivity.
  Qed.

  (** [ErasureFirstorder.verified_lbox_eta_erasure_pipeline_mapping_transform] *)
  Lemma verified_lbox_eta_erasure_pipeline_mapping_transform_g econf (Σ : global_env_ext_map) t pr pr' :
    transform (verified_lbox_eta_erasure_pipeline_mapping econf) ([], (Σ, t)) pr =
    transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr'.
  Proof.
    unfold verified_lbox_eta_erasure_pipeline_mapping, verified_lbox_eta_erasure_pipeline,
      verified_lambdabox_pipeline_mapping.
    do 5 (cbn [transform compose]; unfold run, time).
    cbn [transform pcuic_expand_lets_transform_noeta_mapping erase_transform_noeta_mapping
      lambdabox_eta_expand_transform_mapping lambdabox_eta_expand_transform
      reorder_cstrs_transformation rebuild_wf_env_transform pcuic_expand_lets_transform_noeta
      erase_transform_noeta fst snd].
    apply transform_eq. rewrite rebuild_reorder_lambdabox_eta_expand_program.
    f_equal. f_equal; apply proof_irrelevance.
  Qed.

  (** [ErasureFirstorderGen.fo_erel_lambdabox_pipeline]; MetaRocq states it for the fake guard *)
  Local Notation C a b := (rel_pres_compose _ _ _ _ _ _ a b).
  Lemma fo_erel_lambdabox_pipeline_g s econf :
    rel_pres (@verified_lambdabox_pipeline guard econf) (RerM s) (Rtr s).
  Proof.
    unfold verified_lambdabox_pipeline.
    refine (C (C (rp_g2u s _) (rp_strip s _ _ _)) _).
    unfold verified_lambdabox_etransform.
    refine (C (C (rp_rebuild_exp s) (rp_rmob s _)) _).
    unfold verified_lambdabox_etransform_tail.
    refine (C (C (C (C (C (C (C (rp_rebuild_exp s) (rp_inline_projections s _ _)) (rp_rebuild_exp s))
      (rp_blocks s)) _) (rp_rebuild_noexp s _ _ _)) (rp_coind s _)) (rp_push_force s _ _)).
    apply rp_optional. unfold inlining_etransform.
    exact (C (rp_inline s _ _ _ _ _) (rp_forget s _ _)).
  Qed.

  (** [ErasureFirstorderGen.verified_lbox_eta_erasure_pipeline_firstorder_gen_erel] *)
  Theorem verified_lbox_eta_erasure_pipeline_firstorder_gen_erel_g (Σ : global_env_ext_map)
    (HΣ : PCUICTyping.wf_ext Σ) t v (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥)
    (fov : PCUICFirstorderGen.firstorder_value_gen Σ v) econf pr :
    let p := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr in
    exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v' ∥ /\
      fo_erel_block fo_ctrue (compile_value_gen Σ v []) v'.
  Proof.
    cbn zeta.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, t) pr)
      as [pr1 [pr2 [pr3 ->]]].
    have [v1 [ev1 e1]] := preservation
      (PCUICTransform.pcuic_expand_lets_transform_noeta _) (Σ, t) v pr Heval.
    cbn [transform obseq PCUICTransform.pcuic_expand_lets_transform_noeta]
      in ev1, e1.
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
    move: pr2 pr3 ev2 hwf hpres.
    generalize (transform erase_transform_noeta
      (PCUICExpandLets.expand_lets_program (Σ, t)) pr1).
    intros [Σer te] pr2 pr3 ev2 hwf hpres.
    destruct hwf as [[wfg wft] _ _].
    cbn [fst snd] in *.
    have [ev2'] := ev2.
    have hww := EWcbvEval.eval_wellformed (efl := EWellformed.all_env_flags)
      Σer eq_refl wfg te w wft ev2'.
    have hrel := erases_fo_erel _ Σer _ wfe fo' hpres w hw hww.
    rewrite ecv in hrel.
    have [w3 [ev3 [[rel _] [val3]]]] :=
      preservation lambdabox_eta_expand_transform (Σer, te) w pr2 ev2.
    have [v' [ev4 obs]] :=
      preservation (verified_lambdabox_pipeline econf) _ _ pr3 ev3.
    cbn [fst] in rel, val3.
    have hrel3 : RerM (compile_value_gen Σ v [])
      (transform lambdabox_eta_expand_transform (Σer, te) pr2).1 w3.
    { cbn [transform lambdabox_eta_expand_transform].
      rewrite lambdabox_eta_expand_program_spec; cbn [fst snd].
      eapply fo_erel_eta; [| |exact hrel|exact rel|exact val3].
      - intros i n. apply eta_expand_env_lookup_constructor.
      - intros kn. apply is_coind_eta_expand_env. }
    exists v'. split; [exact ev4|].
    exact (fo_erel_lambdabox_pipeline_g _ econf _ pr3 _ _ obs hrel3).
  Qed.

  (** [ErasureFirstorderGen.verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen_erel] *)
  Theorem verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen_erel_g
    (Σ : global_env_ext_map) (HΣ : PCUICTyping.wf_ext Σ) (t v : term)
    (Heval : ∥ PCUICWcbvEval.eval Σ t v ∥) (fov : PCUICFirstorderGen.firstorder_value_gen Σ v)
    econf pr :
    let p := transform (verified_lbox_eta_erasure_pipeline_mapping econf) ([], (Σ, t)) pr in
    exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) p.1 p.2 v' ∥ /\
      fo_erel_block fo_ctrue (compile_value_gen Σ v []) v'.
  Proof.
    cbn zeta.
    rewrite (verified_lbox_eta_erasure_pipeline_mapping_transform_g econf Σ t pr (proj2 pr)).
    exact (verified_lbox_eta_erasure_pipeline_firstorder_gen_erel_g Σ HΣ t v Heval fov econf _).
  Qed.

  (** [ErasureCorrectness.lift_wfext]; MetaRocq's statement resolves [∼] via the fake guard *)
  Definition lift_wfext_g (Σ : global_env_ext_map) (wfΣ : ∥ PCUICTyping.wf_ext Σ ∥) :
    let wfe := build_wf_env_from_env Σ.1 (map_squash (PCUICTyping.wf_ext_wf Σ) wfΣ) in
    (forall Σ' : global_env, Σ' ∼ wfe -> ∥ PCUICTyping.wf_ext (Σ', Σ.2) ∥).
  Proof.
    intros wfe; cbn; intros ? ->. apply wfΣ.
  Qed.

  (** [ErasureCorrectness.snd_erase_pcuic_program]; MetaRocq's statement fixes the environment to
      the fake guard (implicit [optimized_abstract_env_impl]) *)
  Lemma snd_erase_pcuic_program_g (p : pcuic_program) (nin : PCUICTyping.wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (nin' : PCUICTyping.wf_ext p.1 -> PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn p.1)
    (wfΣ : ∥ PCUICTyping.wf_ext p.1 ∥) (wt : ∥ ∑ T : term, PCUICTyping.typing p.1 [] p.2 T ∥) :
    let wfe := build_wf_env_from_env p.1.1 (map_squash (PCUICTyping.wf_ext_wf p.1) wfΣ) in
    let Xext := abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl (guard := guard)) wfe p.1.2 (lift_wfext_g p.1 wfΣ) in
    exists wt' nin'', (@erase_pcuic_program guard p nin nin' wfΣ wt).2 =
      erase (optimized_abstract_env_impl (guard := guard)) (normalization_in := nin'') Xext [] p.2 wt'.
  Proof.
    unfold erase_pcuic_program.
    cbn -[erase]. do 2 eexists. eapply ErasureFunction.erase_irrel_global_env.
    red. cbn. intros. split => //.
    Unshelve. intros ? ->. destruct wt as [[T wt]]. now econstructor.
    destruct wfΣ.
    intros ? ? ->. now eapply nin.
  Qed.

  (** [ErasureCorrectness.wt'_erase_pcuic_program], same issue *)
  Definition wt'_erase_pcuic_program_g (p : pcuic_program)
    (wfΣ : ∥ PCUICTyping.wf_ext p.1 ∥) (wt : ∥ ∑ T : term, PCUICTyping.typing p.1 [] p.2 T ∥) :
    let wfe := build_wf_env_from_env p.1.1 (map_squash (PCUICTyping.wf_ext_wf p.1) wfΣ) in
    forall Σ : global_env_ext, Σ ∼_ext abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl (guard := guard)) wfe p.1.2
      (fun (Σ0 : global_env) (H : Σ0 ∼ wfe) => ETransform.erase_pcuic_program_obligation_1 guard p wfΣ Σ0 H) ->
      PCUICTyping.welltyped Σ [] p.2.
    intros.
    refine ((let 'sq s as wt' := wt return (wt' = wt -> PCUICTyping.welltyped Σ [] p.2) in
      let '(T; ty) as s0 := s return (sq s0 = wt -> PCUICTyping.welltyped Σ [] p.2) in
          fun _ : sq (T; ty) = wt => PCUICTyping.iswelltyped (eq_rect (p.1 : global_env_ext) (fun Σ0 : global_env_ext => PCUICTyping.typing Σ0 [] p.2 T) ty Σ (ETransform.erase_pcuic_program_obligation_3 guard p wfΣ Σ H)))
         eq_refl).
  Defined.

  (** [ErasureCorrectness.erase_nin], same issue *)
  Definition erase_nin_g (p : pcuic_program) (nin : PCUICTyping.wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (wfΣ : ∥ PCUICTyping.wf_ext p.1 ∥) :=
    fun (Σ : global_env_ext) (H : PCUICTyping.wf_ext Σ) (H0 : Σ = abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl (guard := guard)) (build_wf_env_from_env p.1.1 (map_squash (PCUICTyping.wf_ext_wf p.1) wfΣ)) p.1.2 (fun (Σ0 : global_env) (H0 : Σ0 = p.1.1) => ETransform.erase_pcuic_program_obligation_1 guard p wfΣ Σ0 H0)) =>
    ETransform.erase_pcuic_program_obligation_2 guard p nin wfΣ Σ H H0.

  (** [ErasureCorrectness.fst_erase_pcuic_program], same issue *)
  Lemma fst_erase_pcuic_program_g (p : pcuic_program) (nin : PCUICTyping.wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (nin' : PCUICTyping.wf_ext p.1 -> PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn p.1)
    (wfΣ : ∥ PCUICTyping.wf_ext p.1 ∥) (wt : ∥ ∑ T : term, PCUICTyping.typing p.1 [] p.2 T ∥) :
    let wfe := build_wf_env_from_env p.1.1 (map_squash (PCUICTyping.wf_ext_wf p.1) wfΣ) in
    let Xext := abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl (guard := guard)) wfe p.1.2 (lift_wfext_g p.1 wfΣ) in
    let nin'' := erase_nin_g p nin wfΣ in
    let er := erase (optimized_abstract_env_impl (guard := guard)) (normalization_in := nin'') Xext [] p.2 (wt'_erase_pcuic_program_g p wfΣ wt) in
    exists hprefix nin2 hfr,
    (@erase_pcuic_program guard p nin nin' wfΣ wt).1 =
    make (erase_global_deps (optimized_abstract_env_impl (guard := guard)) (term_global_deps er) wfe (PCUICAst.PCUICEnvironment.declarations p.1) nin2 hprefix).1 hfr.
  Proof.
    intros.
    unfold erase_pcuic_program. rewrite -/wfe -/nin' -/Xext.
    cbn -[erase abstract_make_wf_env_ext].
    set (er' := erase _ _ _ _ _).
    assert (er = er').
    { subst er er'.
      eapply ErasureFunction.erase_irrel_global_env.
      red. cbn. intros. split => //. }
    rewrite /erase_global_fast.
    set(prf := fun (n : nat) => _).
    set(prf' := fun (Σ : global_env) => _).
    unshelve eexists. intros ? ->; reflexivity.
    epose proof (@erase_global_deps_fast_erase_global_deps (term_global_deps er') (optimized_abstract_env_impl (guard := guard)) wfe (PCUICAst.PCUICEnvironment.declarations p.1) _ _ _) as [nin2 eq].
    exists nin2.
    set(prf'' := fun (Σ : global_env) => _).
    set(prf''' := ETransform.erase_pcuic_program_obligation_6 _ _ _ _ _ _).
    cbn zeta in prf'''. unfold erase_global_fast in prf'''.
    clearbody prf'''.
    revert prf'''. rewrite eq -H. intros prf'''.
    exists prf'''. f_equal.
    Unshelve. apply prf'.
  Qed.

  (** [ErasureCorrectness.fst_erase_pcuic_program'], same issue *)
  Lemma fst_erase_pcuic_program'_g (p : pcuic_program) (nin : PCUICTyping.wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (nin' : PCUICTyping.wf_ext p.1 -> PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn p.1)
    (wfΣ : ∥ PCUICTyping.wf_ext p.1 ∥) (wt : ∥ ∑ T : term, PCUICTyping.typing p.1 [] p.2 T ∥) :
    expanded p.1 [] p.2 ->
    let wfe := build_wf_env_from_env p.1.1 (map_squash (PCUICTyping.wf_ext_wf p.1) wfΣ) in
    let Xext := abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl (guard := guard)) wfe p.1.2 (lift_wfext_g p.1 wfΣ) in
    forall wt' nin'',
    let er := erase (optimized_abstract_env_impl (guard := guard)) (normalization_in := nin'') Xext [] p.2 wt' in
    EEtaExpandedFix.expanded (@erase_pcuic_program guard p nin nin' wfΣ wt).1 [] er.
  Proof.
    intros.
    unfold erase_pcuic_program. rewrite -/wfe -/nin' -/Xext.
    cbn -[erase abstract_make_wf_env_ext].
    set (er' := erase _ _ _ _ _).
    assert (er = er') as <-.
    { subst er er'.
      eapply ErasureFunction.erase_irrel_global_env.
      red. cbn. intros. split => //. }
    rewrite /erase_global_fast.
    epose proof erase_global_deps_fast_erase_global_deps as [nin2 eq].
    erewrite eq. clear eq.
    eapply expanded_erase; revgoals; tea. cbn. reflexivity.
    Unshelve. cbn; intros ? ->; reflexivity.
  Qed.

  (** [ErasureCorrectness.erase_noeta_eta_app] *)
  Lemma erase_noeta_eta_app_g (Σ : global_env_ext_map) t u pre :
    ~ ∥ isErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    exists pre' pre'',
    let trapp := transform erase_transform_noeta (Σ, PCUICAst.tApp t u) pre in
    let trt := transform erase_transform_noeta (Σ, t) pre' in
    let tru := transform erase_transform_noeta (Σ, u) pre'' in
    EEtaExpandedFix.isEtaExp trt.1 [] trt.2 /\
    EGlobalEnv.extends trt.1 trapp.1 /\
    EGlobalEnv.extends tru.1 trapp.1 /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros er etat.
    (* opaque preconditions keep [eapply H] below fast *)
    have pt : Common.Transform.Transform.pre erase_transform_noeta (Σ, t).
    { destruct pre as [[[wfΣ [T tyapp]]] nin]. split => //. sq. split => //.
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]].
      now eexists. apply wfΣ. }
    have pu : Common.Transform.Transform.pre erase_transform_noeta (Σ, u).
    { destruct pre as [[[wfΣ [T tyapp]]] nin]. split => //. sq. split => //.
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]].
      now eexists. apply wfΣ. }
    exists pt, pu.
    unfold transform, erase_transform_noeta. cbn -[erase_program].
    unfold erase_program.
    set (prf := map_squash _ _); clearbody prf.
    set (prf0 := map_squash _ _); clearbody prf0.
    set (prf1 := map_squash _ _); clearbody prf1.
    set (prf2 := map_squash _ _); clearbody prf2.
    set (prf3 := map_squash _ _); clearbody prf3.
    set (prf4 := map_squash _ _); clearbody prf4.
    set (erp := erase_pcuic_program (_, tApp _ _) _ _).
    destruct erp eqn:heq. f_equal. subst erp.
    pose proof (f_equal snd heq). cbn -[erase_pcuic_program] in H.
    rewrite -{}H.
    match goal with
    [ |- context [ @erase_pcuic_program ?guard (?Σ, tApp ?t ?u) ?nin ?nin' ?prf ?prf' ] ] =>
    destruct (snd_erase_pcuic_program_g (Σ, tApp t u) nin nin' prf prf') as [wt' [nin'' ->]]
    end. cbn [fst snd].
    rewrite (erase_mkApps _ _ [u]).
    { cbn; intros ? ->. destruct prf4 as [[? hu]]. repeat constructor. cbn in hu. eexists. exact hu. }
    intros.
    cbn [E.mkApps erase_terms].
    match goal with
    [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
    destruct (snd_erase_pcuic_program_g p nin nin' prf prf') as [wt'' [nin''' ->]]
    end.
    split; [|split; [|split]].
    - cbn [fst snd]. eapply EEtaExpandedFix.expanded_isEtaExp.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        epose proof (fst_erase_pcuic_program'_g p nin nin' prf prf' etat)
      end.
      eapply H.
    - clear -er heq. apply (f_equal fst) in heq. cbn [fst] in heq. rewrite -heq. clear -er.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf := nin); clearbody ninprf;
        set (ninprf' := nin'); clearbody ninprf';
        epose proof (fst_erase_pcuic_program_g p ninprf ninprf' prf prf')
      end.
      destruct H as [hpref [ning [hfr ->]]].
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf0 := nin); clearbody ninprf0;
        set (ninprf0' := nin'); clearbody ninprf0';
        epose proof (fst_erase_pcuic_program_g p ninprf0 ninprf0' prf prf')
      end.
      destruct H as [hpref' [ning' [hfr' ->]]].
      cbn -[erase_global_deps term_global_deps erase abstract_make_wf_env_ext build_wf_env_from_env].
      rewrite !erase_global_deps_erase_global.
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      assert (prf = prf1) by apply proof_irrelevance.
      assert (hpref = hpref') by apply proof_irrelevance. subst prf1 hpref'.
      assert (ning = ning') by apply proof_irrelevance. subst ning'.
      eapply extends_filter_impl.
      2:{ eapply erase_global_wf_glob. }
      intros x. unfold flip.
      clear -er.
      set (env := abstract_make_wf_env_ext _ _ _).
      match goal with
      [ |- context [ @erase ?X_type ?X ?nin ?G (tApp _ _) ?wt ] ] =>
        unshelve epose proof (@erase_mkApps X_type X nin G t [u] wt (wt'_erase_pcuic_program_g (Σ, t) prf prf0))
      end.
      assert (hargs : forall Σ : global_env_ext, Σ ∼_ext env -> ∥ All (PCUICTyping.welltyped Σ []) [u] ∥).
      { cbn; intros ? ->. do 2 constructor; auto. destruct prf. destruct prf2 as [[T HT]]. eapply PCUICInversion.inversion_App in HT as HT'.
        destruct HT' as [na [A [B [Hp []]]]]. now eexists. eapply w. }
      specialize (H hargs).
      forward H by repeat constructor.
      forward H. { cbn; intros ? ->. exact er. }
      rewrite H. rewrite term_global_deps_mkApps. intros hin. eapply KernameSet.mem_spec.
      rewrite global_deps_union. eapply KernameSet.union_spec. left.
      eapply KernameSet.mem_spec in hin. clear -hin.
      set (er0 := @erase _ _ _ _ _ _) in hin.
      set (er1 := @erase _ _ _ _ _ _).
      assert (er0 = er1). { unfold er0, er1. eapply ErasureFunction.erase_irrel_global_env. intro. cbn. intros -> ? ->; cbn; intuition eauto. }
      now rewrite -H.
    - clear -prf0 er heq etat. apply (f_equal fst) in heq. cbn [fst] in heq. rewrite -heq. clear -er etat prf0.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf := nin); clearbody ninprf;
        set (ninprf' := nin'); clearbody ninprf';
        epose proof (fst_erase_pcuic_program_g p ninprf ninprf' prf prf')
      end.
      destruct H as [hpref [ning [hfr ->]]].
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf0 := nin); clearbody ninprf0;
        set (ninprf0' := nin'); clearbody ninprf0';
        epose proof (fst_erase_pcuic_program_g p ninprf0 ninprf0' prf prf')
      end.
      destruct H as [hpref' [ning' [hfr' ->]]].
      cbn -[erase_global_deps term_global_deps erase abstract_make_wf_env_ext build_wf_env_from_env].
      rewrite !erase_global_deps_erase_global.
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      assert (prf3 = prf1) by apply proof_irrelevance.
      assert (hpref = hpref') by apply proof_irrelevance. subst prf1 hpref'.
      assert (ning = ning') by apply proof_irrelevance. subst ning'.
      eapply extends_filter_impl.
      2:{ eapply erase_global_wf_glob. }
      intros x. unfold flip.
      clear -er prf0.
      set (env := abstract_make_wf_env_ext _ _ _).
      match goal with
      [ |- context [ @erase ?X_type ?X ?nin ?G (tApp _ _) ?wt ] ] =>
        unshelve epose proof (@erase_mkApps X_type X nin G t [u] wt (wt'_erase_pcuic_program_g (Σ, t) prf3 prf0))
      end.
      assert (hargs : forall Σ : global_env_ext, Σ ∼_ext env -> ∥ All (PCUICTyping.welltyped Σ []) [u] ∥).
      { cbn; intros ? ->. do 2 constructor; auto. destruct prf4 as [[T HT]]. eexists; eapply HT. }
      specialize (H hargs).
      forward H by repeat constructor.
      forward H. { cbn; intros ? ->. exact er. }
      rewrite H. rewrite term_global_deps_mkApps. intros hin. eapply KernameSet.mem_spec.
      rewrite global_deps_union. eapply KernameSet.union_spec. right. cbn [erase_terms].
      eapply KernameSet.mem_spec in hin. clear -hin.
      set (er0 := @erase _ _ _ _ _ _) in hin.
      set (er1 := @erase _ _ _ _ _ _).
      assert (er0 = er1). { unfold er0, er1. eapply ErasureFunction.erase_irrel_global_env. intro. cbn. intros -> ? ->; cbn; intuition eauto. }
      rewrite -H. cbn. rewrite global_deps_union. eapply KernameSet.union_spec. now left.
    - f_equal. f_equal. eapply ErasureFunction.erase_irrel_global_env. red. cbn. intros; split => //.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
      destruct (snd_erase_pcuic_program_g p nin nin' prf prf') as [wt''' [nin'''' ->]]
      end. eapply ErasureFunction.erase_irrel_global_env. red. cbn. intros; split => //.
      - intros. constructor.
      - now cbn; intros ? ->.
      - cbn; intros ? ->. destruct prf0 as [[? wtt]]. eexists; apply wtt.
  Qed.

  (** The erasure and eta-expansion of an application [tApp t u] is the application of those
      of [t] and [u], in an extension of their environments ([lbox_eta_tail_app_g] before the
      λ□ pipeline). *)
  Lemma lbox_eta_app_g (Σ : global_env_ext_map) t u
    (pa : pre erase_transform_noeta (Σ, tApp t u))
    (pt : pre erase_transform_noeta (Σ, t))
    (pu : pre erase_transform_noeta (Σ, u)) a2 b2 c2 :
    ~ ∥ isErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    let F := transform lambdabox_eta_expand_transform
      (transform erase_transform_noeta (Σ, tApp t u) pa) a2 in
    let Ft := transform lambdabox_eta_expand_transform
      (transform erase_transform_noeta (Σ, t) pt) b2 in
    let Fu := transform lambdabox_eta_expand_transform
      (transform erase_transform_noeta (Σ, u) pu) c2 in
    [/\ EGlobalEnv.extends Ft.1 F.1, EGlobalEnv.extends Fu.1 F.1,
      EEtaExpandedFix.isEtaExp F.1 [] Ft.2 & F = (F.1, EAst.tApp Ft.2 Fu.2)].
  Proof.
    intros ner expt; cbv zeta.
    destruct (erase_noeta_eta_app_g Σ t u pa ner expt) as [pt' [pu' H]]. cbv zeta in H.
    destruct H as [etat [ext1 [ext2 eqapp]]].
    assert (pt = pt') by apply proof_irrelevance. subst pt'.
    assert (pu = pu') by apply proof_irrelevance. subst pu'.
    set (E := transform erase_transform_noeta (Σ, tApp t u) pa) in *.
    set (Et := transform erase_transform_noeta (Σ, t) pt) in *.
    set (Eu := transform erase_transform_noeta (Σ, u) pu) in *.
    clearbody E Et Eu. destruct Et as [Σt tt]. set (Et := (Σt, tt)) in *.
    set (ETA := lambdabox_eta_expand_etransform).
    have wfE : wf_glob (efl := EWellformed.all_env_flags) E.1 by have [[wfE _] _ _] := a2.
    destruct (transform_pre_rewrite lambdabox_eta_expand_transform _ _ a2 eqapp) as [a2' eqF].
    have etaEt : is_eta_fix_app_map (E.1, Et.2).
    { red. eapply (EEtaExpandedFix.isEtaExp_extends (efl := EWellformed.all_env_flags)); [exact ext1|exact wfE|exact etat]. }
    destruct (ETransform.transform_app ETA E.1 Et.2 Eu.2 a2' etaEt) as [prt [pru eqF']].
    have eqt : (transform lambdabox_eta_expand_transform Et b2).2 =
               (transform lambdabox_eta_expand_transform (E.1, Et.2) prt).2.
    { abstract (exact (ETransform.transform_ext_term ETA Et (E.1, Et.2) b2 prt ext1 eq_refl)). }
    have equ : (transform lambdabox_eta_expand_transform Eu c2).2 =
               (transform lambdabox_eta_expand_transform (E.1, Eu.2) pru).2.
    { abstract (exact (ETransform.transform_ext_term ETA Eu (E.1, Eu.2) c2 pru ext2 eq_refl)). }
    have extFt : extends_map (transform lambdabox_eta_expand_transform Et b2)
                             (transform lambdabox_eta_expand_transform E a2).
    { abstract (exact (ETransform.transform_ext ETA Et E b2 a2 ext1)). }
    have extFu : extends_map (transform lambdabox_eta_expand_transform Eu c2)
                             (transform lambdabox_eta_expand_transform E a2).
    { abstract (exact (ETransform.transform_ext ETA Eu E c2 a2 ext2)). }
    set (F := transform lambdabox_eta_expand_transform E a2) in *.
    set (Ft := transform lambdabox_eta_expand_transform (Σt, tt) b2) in *.
    set (Fu := transform lambdabox_eta_expand_transform Eu c2) in *.
    have etaFt : EEtaExpandedFix.isEtaExp Ft.1 [] Ft.2.
    { abstract (exact (ETransform.transform_etaexp ETA Σt tt b2 etat)). }
    have extFt' : EGlobalEnv.extends Ft.1 F.1 := extFt.
    have extFu' : EGlobalEnv.extends Fu.1 F.1 := extFu.
    have eqFapp : F = (F.1, EAst.tApp Ft.2 Fu.2).
    { rewrite eqt equ. rewrite {1}eqF eqF'. f_equal; try now rewrite eqF. }
    have wfF : wf_glob (efl := EWellformed.all_env_flags) F.1.
    { have [[wfF _] _] := correctness lambdabox_eta_expand_transform E a2. exact wfF. }
    split => //.
    eapply (EEtaExpandedFix.isEtaExp_extends (efl := EWellformed.all_env_flags)); [exact extFt'|exact wfF|exact etaFt].
  Qed.

  (** The λ□ pipeline maps an application [F] of [Ft.2] to [Fu.2], in an extension of the
      environments of [Ft] and [Fu], to the application of their images. *)
  Lemma lbox_tail_app_g econf (F Ft Fu : EProgram.eprogram_env) a3 b3 c3 :
    EGlobalEnv.extends Ft.1 F.1 -> EGlobalEnv.extends Fu.1 F.1 ->
    EEtaExpandedFix.isEtaExp F.1 [] Ft.2 -> F = (F.1, EAst.tApp Ft.2 Fu.2) ->
    let trapp := transform (verified_lambdabox_pipeline econf) F a3 in
    let trt := transform (verified_lambdabox_pipeline econf) Ft b3 in
    let tru := transform (verified_lambdabox_pipeline econf) Fu c3 in
    (EGlobalEnv.extends trt.1 trapp.1 /\ EGlobalEnv.extends tru.1 trapp.1) /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    move=> extFt' extFu' etaFt' eqFapp; cbv zeta.
    destruct (transform_pre_rewrite (verified_lambdabox_pipeline econf) _ _ a3 eqFapp) as [a3' eqG].
    destruct (transform_lambda_box_eta_app F.1 Ft.2 Fu.2 a3' econf etaFt') as [q [q' eqG']].
    split.
    - split; eapply verified_lambdabox_pipeline_extends; tea.
    - rewrite {1}eqG eqG'. f_equal.
      + now rewrite eqG.
      + f_equal; symmetry; eapply transform_lambdabox_pres_term; split => //; first [exact extFt'|exact extFu'].
  Qed.

  (** [ErasureCorrectness.lbox_eta_tail_app] *)
  Lemma lbox_eta_tail_app_g econf (Σ : global_env_ext_map) t u
    (pa : pre erase_transform_noeta (Σ, tApp t u))
    (pt : pre erase_transform_noeta (Σ, t))
    (pu : pre erase_transform_noeta (Σ, u)) a2 a3 b2 b3 c2 c3 :
    ~ ∥ isErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    let trapp := transform (verified_lambdabox_pipeline econf)
      (transform lambdabox_eta_expand_transform (transform erase_transform_noeta (Σ, tApp t u) pa) a2) a3 in
    let trt := transform (verified_lambdabox_pipeline econf)
      (transform lambdabox_eta_expand_transform (transform erase_transform_noeta (Σ, t) pt) b2) b3 in
    let tru := transform (verified_lambdabox_pipeline econf)
      (transform lambdabox_eta_expand_transform (transform erase_transform_noeta (Σ, u) pu) c2) c3 in
    (EGlobalEnv.extends trt.1 trapp.1 /\ EGlobalEnv.extends tru.1 trapp.1) /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros ner expt.
    have [extFt' extFu' etaFt' eqFapp] := lbox_eta_app_g Σ t u pa pt pu a2 b2 c2 ner expt.
    exact (lbox_tail_app_g econf _ _ _ a3 b3 c3 extFt' extFu' etaFt' eqFapp).
  Qed.

  (** [ErasureCorrectness.lbox_eta_erasure_pipeline_extends_app_gen] *)
  Lemma lbox_eta_erasure_pipeline_extends_app_gen_g (Σ : global_env_ext_map) t u pre econf :
    ~ ∥ isErasable (PCUICExpandLets.expand_lets_program (Σ, tApp t u)).1 []
        (PCUICExpandLets.trans (tApp t u)) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    exists pre' pre'',
    let trapp := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, PCUICAst.tApp t u) pre in
    let trt := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pre' in
    let tru := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, u) pre'' in
    (EGlobalEnv.extends trt.1 trapp.1 /\ EGlobalEnv.extends tru.1 trapp.1) /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros ner expt.
    have [[wfΣ [T tyapp]]] := proj1 pre.
    eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]]; [|apply wfΣ].
    unshelve eexists. { split; [sq; split => //; now eexists|exact (proj2 pre)]. }
    unshelve eexists. { split; [sq; split => //; now eexists|exact (proj2 pre)]. }
    cbv zeta.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf _ pre) as [a1 [a2 [a3 ->]]].
    match goal with |- context [transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) ?pr] =>
      destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, t) pr) as [b1 [b2 [b3 ->]]] end.
    match goal with |- context [transform (verified_lbox_eta_erasure_pipeline econf) (Σ, u) ?pr] =>
      destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, u) pr) as [c1 [c2 [c3 ->]]] end.
    unshelve eapply (lbox_eta_tail_app_g econf (PCUICExpandLets.expand_lets_program (Σ, t)).1
      (PCUICExpandLets.trans t) (PCUICExpandLets.trans u) a1 b1 c1 a2 a3 b2 b3 c2 c3).
    - exact ner.
    - exact (@PCUICExpandLetsCorrectness.expanded_expand_lets extraction_checker_flags Σ (PCUICTyping.wf_ext_wf _ wfΣ) [] t expt).
  Qed.
End Guard.
