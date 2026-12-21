(** * The λbox-eta erasure pipeline on a first-order value with proof fields, exactly *)

From Stdlib Require Import Program ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Transform.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICFirstorder PCUICClassification PCUICWcbvEval
  PCUICProgram PCUICExpandLets PCUICExpandLetsCorrectness PCUICSN.
From MetaRocq.Erasure Require EAst EAstUtils EGlobalEnv EWellformed EWcbvEval Extract EArities
  ErasureFunction ErasureFunctionProperties EEtaExpand ERemoveParams EOptimizePropDiscr
  EInlineProjections EConstructorsAsBlocks EInlining ECoInductiveToInductive EPushForce.
From MetaRocq.Erasure Require Import EEnvMap.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnv PCUICWfEnvImpl.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure ErasureCorrectness ErasureFirstorder.
From MetaRocq.PCUIC Require Import PCUICFirstorderGen.
From MetaRocq.ErasurePlugin Require Import ErasureFirstorderGen.
From MetaRocq.ErasurePlugin Require Readback.
From CertiRocq.Compiler Require Import erasure_guard eta_expand_env.
From MetaRocq.ErasurePlugin.transforms Require GuardedToUnguardedFix RebuildWfEnv RemoveParams
  RemoveMatchOnBox InlineProjections ConstructorsAsBlocks CoInductiveToInductive PushForce Inlining.
Import GuardedToUnguardedFix RebuildWfEnv RemoveParams RemoveMatchOnBox InlineProjections
  ConstructorsAsBlocks CoInductiveToInductive PushForce Inlining.

Import PCUICProgram Common.Transform.Transform.
#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

(** [fo_erel] where erased positions are [tBox] on both sides. *)
Inductive fo_xrel (C : inductive -> nat -> nat -> nat -> Prop) : EAst.term -> EAst.term -> Prop :=
| fo_xrel_box : fo_xrel C EAst.tBox EAst.tBox
| fo_xrel_construct i n sargs args npars :
  C i n npars #|sargs| ->
  #|args| = npars + #|sargs| ->
  Forall2 (fo_xrel C) sargs (skipn npars args) ->
  fo_xrel C (EAst.tConstruct i n sargs) (EAst.mkApps (EAst.tConstruct i n []) args).

Inductive fo_xrel_block (C : inductive -> nat -> nat -> nat -> Prop) :
  EAst.term -> EAst.term -> Prop :=
| fo_xrel_block_box : fo_xrel_block C EAst.tBox EAst.tBox
| fo_xrel_block_construct i n sargs args :
  C i n 0 #|sargs| ->
  Forall2 (fo_xrel_block C) sargs args ->
  fo_xrel_block C (EAst.tConstruct i n sargs) (EAst.tConstruct i n args).

Lemma fo_xrel_ind' C (P : EAst.term -> EAst.term -> Prop) :
  P EAst.tBox EAst.tBox ->
  (forall i n sargs args npars, C i n npars #|sargs| -> #|args| = npars + #|sargs| ->
    Forall2 (fun s w => fo_xrel C s w /\ P s w) sargs (skipn npars args) ->
    P (EAst.tConstruct i n sargs) (EAst.mkApps (EAst.tConstruct i n []) args)) ->
  forall s w, fo_xrel C s w -> P s w.
Proof.
  intros hb hc. fix F 3. intros s w [|i n sargs args npars hC hl hf].
  - apply hb.
  - apply (hc i n sargs args npars) => //. clear -F hf.
    move: hf; generalize (skipn npars args) => l hf.
    induction hf; constructor; [split; [assumption|now apply F]|assumption].
Qed.

Lemma fo_xrel_block_ind' C (P : EAst.term -> EAst.term -> Prop) :
  P EAst.tBox EAst.tBox ->
  (forall i n sargs args, C i n 0 #|sargs| ->
    Forall2 (fun s w => fo_xrel_block C s w /\ P s w) sargs args ->
    P (EAst.tConstruct i n sargs) (EAst.tConstruct i n args)) ->
  forall s w, fo_xrel_block C s w -> P s w.
Proof.
  intros hb hc. fix F 3. intros s w [|i n sargs args hC hf].
  - apply hb.
  - apply hc => //. clear -F hf. induction hf; constructor; [split; [assumption|now apply F]|assumption].
Qed.

Lemma fo_xrel_mono C C' s w :
  (forall i n np na, C i n np na -> C' i n np na) -> fo_xrel C s w -> fo_xrel C' s w.
Proof.
  intros hC. move: s w. apply: fo_xrel_ind'; [constructor|].
  intros i n sargs args npars hc hl IH. econstructor; eauto.
  eapply Forall2_impl; tea. now intros ? ? [].
Qed.

Lemma fo_xrel_block_mono C C' s w :
  (forall i n np na, C i n np na -> C' i n np na) -> fo_xrel_block C s w -> fo_xrel_block C' s w.
Proof.
  intros hC. move: s w. apply: fo_xrel_block_ind'; [constructor|].
  intros i n sargs args hc IH. econstructor; eauto.
  eapply Forall2_impl; tea. now intros ? ? [].
Qed.

Lemma fo_xrel_block_eq C s w : fo_xrel_block C s w -> w = s.
Proof.
  move: s w. apply: fo_xrel_block_ind' => // i n sargs args _ IH. f_equal.
  elim: IH => [|a b l l' [_ ->] _ ->] //.
Qed.

Ltac xbox := first [constructor | cbn; constructor | simp inline; constructor].

Lemma fo_xrel_strip (Σ : GlobalContextMap.t) s w :
  fo_xrel (fo_ccond Σ) s w ->
  fo_xrel (fo_ccond (ERemoveParams.strip_env Σ)) s (ERemoveParams.strip Σ w).
Proof.
  move: s w. apply: fo_xrel_ind'; [intros; xbox|].
  intros i n sargs args npars [hl hco] hlen hf.
  rewrite ERemoveParams.strip_mkApps //.
  cbn -[EGlobalEnv.lookup_inductive_pars].
  rewrite (lookup_constructor_pars_args_lookup_inductive_pars _ _ _ _ _ hl).
  eapply ERemoveParams.lookup_constructor_pars_args_strip in hl.
  apply (fo_xrel_construct _ i n sargs _ 0).
  - split => //. now rewrite ERemoveParams.is_coind_strip.
  - rewrite length_skipn length_map. lia.
  - rewrite skipn_0 skipn_map. apply Forall2_map_right.
    exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_xrel_remove_match_on_box {efl : EWellformed.EEnvFlags} (Σ : GlobalContextMap.t) s w :
  EWellformed.wf_glob Σ -> EWellformed.has_cstr_params = false ->
  fo_xrel (fo_ccond Σ) s w ->
  fo_xrel (fo_ccond (EOptimizePropDiscr.remove_match_on_box_env Σ)) s
    (EOptimizePropDiscr.remove_match_on_box Σ w).
Proof.
  intros wf nopars. move: s w. apply: fo_xrel_ind'; [intros; xbox|].
  intros i n sargs args npars [hl hco] hlen hf.
  have hnp := EConstructorsAsBlocks.lookup_constructor_pars_args_nopars _ _ _ _ _ wf nopars hl.
  subst npars. rewrite skipn_0 in hf.
  rewrite EOptimizePropDiscr.remove_match_on_box_mkApps /=.
  apply (fo_xrel_construct _ i n sargs _ 0).
  - split.
    + move: hl. rewrite /EGlobalEnv.lookup_constructor_pars_args
        -EOptimizePropDiscr.lookup_constructor_remove_match_on_box //.
    + now rewrite -EOptimizePropDiscr.is_coind_remove_match_on_box.
  - now rewrite length_map.
  - rewrite skipn_0. apply Forall2_map_right.
    exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_xrel_inline_projections {efl : EWellformed.EEnvFlags} (Σ : GlobalContextMap.t) s w :
  EWellformed.wf_glob Σ -> EWellformed.has_cstr_params = false ->
  fo_xrel (fo_ccond Σ) s w ->
  fo_xrel (fo_ccond (EInlineProjections.optimize_env Σ)) s (EInlineProjections.optimize Σ w).
Proof.
  intros wf nopars. move: s w. apply: fo_xrel_ind'; [intros; xbox|].
  intros i n sargs args npars [hl hco] hlen hf.
  have hnp := EConstructorsAsBlocks.lookup_constructor_pars_args_nopars _ _ _ _ _ wf nopars hl.
  subst npars. rewrite skipn_0 in hf.
  rewrite EInlineProjections.optimize_mkApps /=.
  apply (fo_xrel_construct _ i n sargs _ 0).
  - split.
    + move: hl. rewrite /EGlobalEnv.lookup_constructor_pars_args
        -EInlineProjections.lookup_constructor_optimize //.
    + now rewrite -EInlineProjections.is_coind_optimize.
  - now rewrite length_map.
  - rewrite skipn_0. apply Forall2_map_right.
    exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_xrel_transform_blocks {efl : EWellformed.EEnvFlags} (Σ : GlobalContextMap.t) s w :
  EWellformed.wf_glob Σ -> EWellformed.has_cstr_params = false ->
  fo_xrel (fo_ccond Σ) s w ->
  fo_xrel_block (fo_ccond (EConstructorsAsBlocks.transform_blocks_env Σ)) s
    (EConstructorsAsBlocks.transform_blocks Σ w).
Proof.
  intros wf nopars. move: s w. apply: fo_xrel_ind'; [intros; xbox|].
  intros i n sargs args npars [hl hco] hlen hf.
  have hnp := EConstructorsAsBlocks.lookup_constructor_pars_args_nopars _ _ _ _ _ wf nopars hl.
  subst npars. rewrite skipn_0 in hf.
  rewrite EConstructorsAsBlocks.transform_blocks_decompose.
  rewrite EAstUtils.decompose_app_mkApps // /=.
  rewrite hl. cbn in hlen.
  rewrite -hlen -(length_map (EConstructorsAsBlocks.transform_blocks Σ) args) EConstructorsAsBlocks.chop_firstn_skipn firstn_all skipn_all /=.
  constructor.
  - split.
    + rewrite /EGlobalEnv.lookup_constructor_pars_args
        EConstructorsAsBlocks.lookup_constructor_transform_blocks.
      exact hl.
    + now rewrite EConstructorsAsBlocks.is_coind_transform_blocks.
  - apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.
Lemma fo_xrel_eta_term (Σ : GlobalContextMap.t) s w :
  fo_xrel (fo_ccond Σ) s w -> fo_xrel (fo_ccond Σ) s (EEtaExpand.eta Σ [] 0 w).
Proof.
  move: s w. apply: fo_xrel_ind'; [intros; xbox|].
  intros i n sargs args npars [hl hco] hlen hf.
  rewrite EEtaExpand.eta_mkApps.
  { cbn [EEtaExpand.spine_missing_gen]. rewrite hl. lia. }
  have -> : EEtaExpand.eta Σ [] (#|args| + 0) (EAst.tConstruct i n []) = EAst.tConstruct i n [].
  { cbn [EEtaExpand.eta_gen map]. rewrite hl.
    destruct (Nat.ltb_spec (#|args| + 0) (npars + #|sargs|)); [lia|reflexivity]. }
  econstructor; [split; tea|now rewrite length_map|].
  rewrite skipn_map. apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Lemma fo_xrel_block_coind_trans (Σ : GlobalContextMap.t) s w :
  fo_xrel_block (fo_ccond Σ) s w ->
  fo_xrel_block fo_ctrue s (ECoInductiveToInductive.trans Σ w).
Proof.
  move: s w. apply: fo_xrel_block_ind'; [intros; xbox|].
  intros i n sargs args [hl hco] hf. cbn.
  rewrite GlobalContextMap.is_coind_spec hco.
  constructor => //. apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.


Lemma fo_xrel_block_inline C inls s w :
  fo_xrel_block C s w -> fo_xrel_block C s (EInlining.inline inls w).
Proof.
  move: s w. apply: fo_xrel_block_ind'; [intros; xbox|].
  intros i n sargs args hC hf. simp inline. constructor => //.
  apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Section PipelineRel.
  Variable s : EAst.term.
  Definition Xer (Σ : EAst.global_declarations) v := fo_xrel (fo_ccond Σ) s v.
  Definition Xbl (Σ : EAst.global_declarations) v := fo_xrel_block (fo_ccond Σ) s v.
  Definition Xtr {env} (_ : env) v := fo_xrel_block fo_ctrue s v.
  Definition XerM (Σ : GlobalContextMap.t) v := Xer Σ v.
  Definition XblM (Σ : GlobalContextMap.t) v := Xbl Σ v.
End PipelineRel.

Lemma fo_xrel_block_force_opt C s w :
  fo_xrel_block C s w -> fo_xrel_block C s (EPushForce.force_opt w).
Proof.
  move: s w. apply: fo_xrel_block_ind'; [intros; xbox|].
  intros i n sargs args hC hf. cbn.
  constructor => //. apply Forall2_map_right. exact (Forall2_snd _ _ _ _ hf).
Qed.

Section PipelineTr.
  Variable s : EAst.term.

  Lemma rt_g2u {fl wcon efl} wg :
    rel_tr (@guarded_to_unguarded_fix fl wcon efl wg) (XerM s) (XerM s).
  Proof. intros p pr hr. exact hr. Qed.

  Lemma rt_strip {fl wcon} efl ha cs :
    rel_tr (@remove_params_optimization fl wcon efl ha cs) (XerM s) (Xer s).
  Proof. intros p pr hr. cbn. now apply fo_xrel_strip. Qed.

  Lemma rt_rebuild_exp {fl efl} :
    rel_tr (ETransform.tr (@rebuild_wf_env_etransform_exp fl efl)) (Xer s) (XerM s).
  Proof. intros p pr hr. exact hr. Qed.

  Lemma rt_rmob {fl wcon efl ht hb} np :
    rel_tr (ETransform.tr (@remove_match_on_box_etransform fl wcon efl ht hb np)) (XerM s) (Xer s).
  Proof. intros p pr hr. cbn. apply fo_xrel_remove_match_on_box => //. apply pr. Qed.

  Lemma rt_inline_projections {fl wcon efl} cs np {ha ht hb} :
    rel_tr (ETransform.tr (@inline_projections_etransform fl wcon efl cs np ha ht hb)) (XerM s) (Xer s).
  Proof. intros p pr hr. cbn. apply fo_xrel_inline_projections => //. apply pr. Qed.

  Lemma rt_blocks {efl ha hr hb hp hc} :
    rel_tr (ETransform.tr (@constructors_as_blocks_etransform efl ha hr hb hp hc)) (XerM s) (Xbl s).
  Proof. intros p pr h. cbn. apply fo_xrel_transform_blocks => //. apply pr. Qed.

  Lemma rt_inline efl wfl inl ha hb :
    rel_tr (ETransform.tr (inline_etransform efl wfl inl ha hb))
      (Xbl s) (fun Σ v => Xbl s Σ.1 v).
  Proof.
    intros p pr h. cbn.
    move: (fo_ccond_inline_env (efl := efl) inl p.1). rewrite /EInlining.inline_program.
    destruct (EInlining.inline_env inl p.1) as [Σ' inls] eqn:e. cbn. intros hc.
    eapply fo_xrel_block_mono; [|apply fo_xrel_block_inline; exact h].
    intros; now apply hc.
  Qed.

  Lemma rt_forget efl wfl :
    rel_tr (ETransform.tr (forget_inlining_info_etransform efl wfl))
      (fun Σ v => Xbl s Σ.1 v) (Xbl s).
  Proof. intros p pr h. exact h. Qed.

  Lemma rt_optional b {env term eval} (o : Transform.self_transform env term eval eval) R :
    rel_tr o R R -> rel_tr (optional_self_transform b o) R R.
  Proof. destruct b => //. intros _ p pr h. exact h. Qed.

  Lemma rt_rebuild_noexp {fl efl} wf fo eta :
    rel_tr (ETransform.tr (@rebuild_wf_env_etransform_noexp fl efl wf fo eta)) (Xbl s) (XblM s).
  Proof. intros p pr hr. exact hr. Qed.

  Lemma rt_coind efl {ha hr hb hp hc hl hf} :
    rel_tr (ETransform.tr (@coinductive_to_inductive_etransform efl ha hr hb hp hc hl hf))
      (XblM s) (Xtr s).
  Proof. intros p pr h. cbn. now apply fo_xrel_block_coind_trans. Qed.

  Lemma rt_push_force efl wfl :
    rel_tr (ETransform.tr (push_force_etransform efl wfl)) (Xtr s) (Xtr s).
  Proof. intros p pr h. cbn. now apply fo_xrel_block_force_opt. Qed.

  Local Notation C a b := (rel_tr_compose _ _ _ _ _ _ a b).

  Lemma fo_xrel_lambdabox_pipeline_tr {guard : abstract_guard_impl} econf :
    rel_tr (@verified_lambdabox_pipeline guard econf) (XerM s) (Xtr s).
  Proof.
    unfold verified_lambdabox_pipeline.
    refine (C (C (rt_g2u _) (rt_strip _ _ _)) _).
    unfold verified_lambdabox_etransform.
    refine (C (C rt_rebuild_exp (rt_rmob _)) _).
    unfold verified_lambdabox_etransform_tail.
    refine (C (C (C (C (C (C (C rt_rebuild_exp (rt_inline_projections _ _)) rt_rebuild_exp)
      rt_blocks) _) (rt_rebuild_noexp _ _ _)) (rt_coind _)) (rt_push_force _ _)).
    apply rt_optional. unfold inlining_etransform.
    exact (C (rt_inline _ _ _ _ _) (rt_forget _ _)).
  Qed.
End PipelineTr.

(** Shape of the erasure function on a first-order value: erased positions are [tBox]. *)
Inductive fo_bx : EAst.term -> EAst.term -> Prop :=
| fo_bx_box : fo_bx EAst.tBox EAst.tBox
| fo_bx_construct i n sargs args np :
  #|args| = np + #|sargs| -> Forall2 fo_bx sargs (skipn np args) ->
  fo_bx (EAst.tConstruct i n sargs) (EAst.mkApps (EAst.tConstruct i n []) args).

Lemma fo_bx_construct_inv i n sargs w : fo_bx (EAst.tConstruct i n sargs) w ->
  exists args np, w = EAst.mkApps (EAst.tConstruct i n []) args /\ #|args| = np + #|sargs| /\
    Forall2 fo_bx sargs (skipn np args).
Proof. inversion 1; subst; eauto. Qed.

Lemma fo_erel_bx C s w : fo_erel C s w -> fo_bx s w -> fo_xrel C s w.
Proof.
  move: s w. apply: fo_erel_ind'.
  - move=> w h. inversion h. constructor.
  - move=> i n sargs args npars hC hl IH /fo_bx_construct_inv [args' [np' [e [hl' hf']]]].
    move: e => /EAstUtils.mkApps_eq_inj => /(_ eq_refl eq_refl) [_ e]; subst args'.
    have enp : np' = npars by lia. subst np'.
    apply: (fo_xrel_construct _ i n sargs args npars) => //. clear -IH hf'. move: IH hf'. generalize (skipn npars args) => l0 IH.
    induction IH as [|x y l l' [_ h] _ IHl]; intros hf'; inversion hf'; subst; constructor; auto.
Qed.

(** [Extract.isErasable] for arbitrary checker flags. *)
Definition erasable {cf : checker_flags} (Σ : global_env_ext) Γ t :=
  ∑ T, Σ ;;; Γ |- t : T ×
  (isArity T + (∑ u, (Σ ;;; Γ |- T : tUniv u) * Universe.is_propositional u))%type.

(** First-order values whose erased fields are erasable proofs. *)
Inductive fo_pval {cf : checker_flags} (Σ : global_env_ext) : term -> Prop :=
| fo_pval_C i n u args np :
  ~~ PCUICFirstorder.isPropositional Σ i ->
  pcuic_lookup_inductive_pars Σ i = Some np ->
  np <= #|args| ->
  Forall (fun a => (∥ erasable Σ [] a ∥ /\ fo_erased Σ a) \/ fo_pval Σ a) (skipn np args) ->
  fo_pval Σ (mkApps (tConstruct i n u) args).

Lemma fo_pval_ind' {cf : checker_flags} (Σ : global_env_ext) (P : term -> Prop) :
  (forall i n u args np, ~~ PCUICFirstorder.isPropositional Σ i ->
    pcuic_lookup_inductive_pars Σ i = Some np -> np <= #|args| ->
    Forall (fun a => (∥ erasable Σ [] a ∥ /\ fo_erased Σ a) \/ (fo_pval Σ a /\ P a))
      (skipn np args) ->
    P (mkApps (tConstruct i n u) args)) ->
  forall t, fo_pval Σ t -> P t.
Proof.
  intros hc. fix F 2. intros t [i n u args np hp hn hl hf].
  apply (hc i n u args np) => //. clear -F hf.
  move: hf; generalize (skipn np args) => l hf.
  induction hf as [|a l [h|h] _ IH]; constructor; auto.
Qed.

Section EraseBx.
  Context {X_type : PCUICWfEnv.abstract_env_impl} {X : X_type.π2.π1}
    {normalization_in : forall Σ, wf_ext Σ -> PCUICWfEnv.abstract_env_ext_rel X Σ -> PCUICSN.NormalizationIn Σ}.

  Lemma erase_terms_spec ts wt :
    Forall2 (fun a e => exists wt', e = ErasureFunction.erase X_type X [] a wt') ts
      (ErasureFunction.erase_terms X_type X [] ts wt).
  Proof.
    rewrite ErasureFunction.erase_terms_eq.
    funelim (map_All (ErasureFunction.erase X_type X []) ts wt); constructor; eauto.
  Qed.

  Lemma erase_erasable' t wt :
    (forall Σ, PCUICWfEnv.abstract_env_ext_rel X Σ -> ∥ Extract.isErasable Σ [] t ∥) ->
    ErasureFunction.erase X_type X [] t wt = EAst.tBox.
  Proof.
    intros his. rewrite ErasureFunction.erase_equation_1.
    destruct ErasureFunction.inspect_bool; [now cbn|]. exfalso.
    move/negP: i => hi. apply hi. now apply/ErasureFunction.is_erasableP.
  Qed.

  Lemma erase_construct i n u wt :
    (forall Σ, PCUICWfEnv.abstract_env_ext_rel X Σ -> ~ ∥ Extract.isErasable Σ [] (tConstruct i n u) ∥) ->
    ErasureFunction.erase X_type X [] (tConstruct i n u) wt = EAst.tConstruct i n [].
  Proof.
    intros his. rewrite ErasureFunction.erase_equation_1.
    destruct ErasureFunction.inspect_bool as [he|he]; [|now cbn]. exfalso.
    move/ErasureFunction.is_erasableP: he => hi.
    epose proof (PCUICWfEnv.abstract_env_ext_exists X) as [[Σ hΣ]].
    exact (his Σ hΣ (hi Σ hΣ)).
  Qed.

  Lemma erase_fo_bx (Σ : global_env_ext) : PCUICWfEnv.abstract_env_ext_rel X Σ -> wf_ext Σ ->
    forall t, fo_pval Σ t -> forall wt,
    fo_bx (compile_value_gen Σ t []) (ErasureFunction.erase X_type X [] t wt).
  Proof.
    move=> hX wfΣ t ht. pattern t. apply: (fo_pval_ind' Σ _ _ t ht) => {t ht}.
    move=> i n u args np hp hn hl IH wt.
    have irr : forall Σ', PCUICWfEnv.abstract_env_ext_rel X Σ' -> Σ' = Σ.
    { move=> Σ' h. exact: (PCUICWfEnv.abstract_env_ext_irr _ h hX). }
    have hw : forall Σ', PCUICWfEnv.abstract_env_ext_rel X Σ' ->
      welltyped Σ' [] (tConstruct i n u) /\ Forall (welltyped Σ' []) args.
    { move=> Σ' h. move: (irr _ h) (wt _ h) => -> hwt.
      apply: ErasureFunctionProperties.welltyped_mkApps_inv => //. sq. apply wfΣ. }
    have Ht : forall Σ', PCUICWfEnv.abstract_env_ext_rel X Σ' -> welltyped Σ' [] (tConstruct i n u).
    { move=> Σ' h. exact (proj1 (hw _ h)). }
    have Hargs : forall Σ', PCUICWfEnv.abstract_env_ext_rel X Σ' -> ∥ All (welltyped Σ' []) args ∥.
    { move=> Σ' h. sq. apply: Forall_All. exact (proj2 (hw _ h)). }
    have hne : forall Σ', PCUICWfEnv.abstract_env_ext_rel X Σ' ->
      ~ ∥ Extract.isErasable Σ' [] (mkApps (tConstruct i n u) args) ∥.
    { move=> Σ' h [he]. move: he. rewrite (irr _ h) => he.
      move: hp. by rewrite (EArities.isErasable_Propositional wfΣ he). }
    rewrite (ErasureFunctionProperties.erase_mkApps [] (tConstruct i n u) args wt Ht Hargs).
    { move=> Σ' h. rewrite (irr _ h). constructor. }
    { exact hne. }
    rewrite erase_construct.
    { move=> Σ' h hc. apply: (hne _ h). move: hc. rewrite (irr _ h) => -[hc].
      case: (wt _ hX) => T hT.
      exact: (EArities.Is_type_app Σ [] _ args T wfΣ localenv_nil hT hc). }
    rewrite (compile_value_gen_construct _ _ _ _ _ _ hp hn).
    have hsp := erase_terms_spec args (Hargs).
    have hlen := Forall2_length hsp.
    apply: (fo_bx_construct _ _ _ _ np).
    - rewrite length_skipn length_map. lia.
    - rewrite skipn_map. move/(Forall2_skipn _ _ _ _ _ np): hsp. move: IH.
      generalize (skipn np args) (skipn np (ErasureFunction.erase_terms X_type X [] args Hargs)).
      move=> l1 l2 IH hsp. elim: hsp IH => [|a e l1' l2' [wt' ->] _ IHl] IH /=; first by constructor.
      move/Forall_cons_iff: IH => [ha IH]. constructor; last exact: IHl IH.
      case: ha => [[he hfe]|[_ h]].
      + rewrite (compile_value_gen_erased _ _ hfe) erase_erasable'; last constructor.
        move=> Σ' h. by rewrite (irr _ h).
      + exact: h.
  Qed.
End EraseBx.

Lemma fo_pval_trans (Σ : global_env_ext_map) v : wf Σ -> fo_pval Σ v ->
  fo_pval (PCUICExpandLets.expand_lets_program (Σ, v)).1 (PCUICExpandLets.trans v).
Proof.
  move=> wfΣ hv. pattern v. apply: (fo_pval_ind' Σ _ _ v hv) => {v hv}.
  move=> i n u args np hp hn hl IH.
  rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
  apply: (fo_pval_C _ i n u _ np).
  - cbn. by rewrite isPropositional_trans_eq.
  - cbn. by rewrite pcuic_lookup_inductive_pars_expand_lets.
  - by rewrite length_map.
  - rewrite skipn_map. move: IH. generalize (skipn np args) => l0 IH.
    elim: IH => [|a l ha _ IHl] /=; constructor => //.
    case: ha => [[[he] hfe]|[_ h]].
    + left. split; [constructor; exact (isErasable_lets (Σ, a) wfΣ he)|exact (fo_erased_trans _ _ wfΣ hfe)].
    + right. exact h.
Qed.

Section GuardExact.
Context {guard : abstract_guard_impl}.
#[local] Remove Hints Erasure.fake_guard_impl : typeclass_instances.

Lemma erase_transform_noeta_bx (p : pcuic_program) pr : wf_ext p.1 -> fo_pval p.1 p.2 ->
  fo_bx (compile_value_gen p.1 p.2 []) (transform erase_transform_noeta p pr).2.
Proof.
  destruct p as [Σ t]. move: pr. cbn.
  unfold erase_program, erase_pcuic_program; cbn -[ErasureFunction.erase PCUICWfEnv.abstract_make_wf_env_ext].
  intros pr wfΣ hp.
  match goal with
  | |- fo_bx _ (ErasureFunction.erase ?X_type ?X ?Γ ?t ?wt) =>
    eapply (erase_fo_bx (X_type := X_type) (X := X) Σ)
  end; [reflexivity|exact wfΣ|exact hp].
Qed.

(** Running the pipeline on a value with proof fields yields exactly its compilation, with [tBox]
    at proof fields. *)
Theorem lbox_eta_firstorder_gen_value_exact econf (Σ : global_env_ext_map) (HΣ : wf_ext Σ) v
  (fov : firstorder_value_gen Σ v) (pv : fo_pval Σ v) pr :
  (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr).2 = compile_value_gen Σ v [].
Proof.
  destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, v) pr) as [pr1 [pr2 [pr3 ->]]].
  have herase := erase_transform_noeta_erases_g _ pr1.
  have hwf := correctness erase_transform_noeta _ pr1.
  have hpres := erase_transform_noeta_preserves_inductives_guard _ pr1.
  pose proof (proj1 pr1) as [[wfe _]].
  have hbx := erase_transform_noeta_bx _ pr1 wfe (fo_pval_trans Σ v (wf_ext_wf _ HΣ) pv).
  have fo' : firstorder_value_gen
    (PCUICExpandLets.expand_lets_program (Σ, v)).1 (PCUICExpandLets.trans v) :=
    firstorder_value_gen_trans_gen Σ v (wf_ext_wf _ HΣ) fov.
  have ecv : compile_value_gen (PCUICExpandLets.expand_lets_program (Σ, v)).1
    (PCUICExpandLets.trans v) [] = compile_value_gen Σ v [] :=
    compile_value_gen_trans Σ v (wf_ext_wf _ HΣ) fov.
  move: pr2 pr3 herase hwf hpres hbx.
  generalize (transform erase_transform_noeta (PCUICExpandLets.expand_lets_program (Σ, v)) pr1).
  intros [Σer te] pr2 pr3 herase hwf hpres hbx.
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
    - intros i' n'. apply eta_expand_env_lookup_constructor.
    - intros kn. apply Readback.is_coind_eta_expand_env. }
  exact (fo_xrel_block_eq _ _ _ (fo_xrel_lambdabox_pipeline_tr _ econf _ pr3 hrel3)).
Qed.
End GuardExact.
