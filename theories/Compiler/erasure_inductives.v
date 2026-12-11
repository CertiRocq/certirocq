(** * The erasure pipeline keeps the constructors of the inductive types

    Every inductive type of the erased program is declared in the source program under the
    same name, with the same constructors in the same order, and with the same numbers of
    arguments, not counting the parameters. *)

From Stdlib Require Import ssreflect ssrbool List ProofIrrelevance.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Transform.
From MetaRocq.PCUIC Require PCUICAst PCUICProgram PCUICExpandLets PCUICExpandLetsCorrectness.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC PCUICTransform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram.
From MetaRocq.Erasure Require EGlobalEnv EEnvMap EUnboxing ErasureFunction
  ErasureFunctionProperties.
From MetaRocq.Erasure.Optimizations Require EEtaExpand EExtraFlags EInstanceSpecialize ESpecRel ECommonSubexpr
  ELboxOpts ELboxOptsWf ELiftConstants.
From MetaRocq.ErasurePlugin.transforms Require Optimizations.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.ErasurePlugin Require ETransform ErasureCorrectness ErasureFirstorder.
From MetaRocq.Erasure Require EReorderCstrs.
From MetaRocq.ErasurePlugin.transforms Require ReorderCstrs RebuildWfEnv.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness template_reorder.

Import ListNotations.
Import Transform.

(** ** The shapes *)

(* The numbers of arguments of the constructors of each body of the inductive type [kn] *)

Definition template_shape (Σ : Ast.Env.global_env) (kn : kername) : option (list (list nat)) :=
  match Ast.Env.lookup_env Σ kn with
  | Some (Ast.Env.InductiveDecl m) =>
    Some (map (fun b => map Ast.Env.cstr_arity (Ast.Env.ind_ctors b)) (Ast.Env.ind_bodies m))
  | _ => None
  end.

Definition pcuic_shape (Σ : PCUICAst.PCUICEnvironment.global_env) (kn : kername)
  : option (list (list nat)) :=
  match PCUICAst.PCUICEnvironment.lookup_env Σ kn with
  | Some (PCUICAst.PCUICEnvironment.InductiveDecl m) =>
    Some (map (fun b => map PCUICAst.PCUICEnvironment.cstr_arity
                          (PCUICAst.PCUICEnvironment.ind_ctors b))
              (PCUICAst.PCUICEnvironment.ind_bodies m))
  | _ => None
  end.

Definition erased_shape (Σ : EAst.global_declarations) (kn : kername) : option (list (list nat)) :=
  match EGlobalEnv.lookup_env Σ kn with
  | Some (EAst.InductiveDecl m) =>
    Some (map (fun b => map EAst.cstr_nargs (EAst.ind_ctors b)) (EAst.ind_bodies m))
  | _ => None
  end.

(** ** Before erasure *)

Lemma pcuic_shape_trans (Σ : Ast.Env.global_env) kn sh :
  pcuic_shape (PCUICProgram.trans_env_env (TemplateToPCUIC.trans_global_env Σ)) kn = Some sh ->
  template_shape Σ kn = Some sh.
Proof.
  rewrite /pcuic_shape /template_shape.
  have := ErasureFirstorder.trans_global_env_lookup Σ kn.
  destruct (Ast.Env.lookup_env Σ kn) as [[cb|m]|].
  - intros [Σ' ->]. discriminate.
  - intros [Σ' ->]. cbn. intros [= <-]. f_equal.
    rewrite map_map. apply map_ext => b. cbn. rewrite map_map. reflexivity.
  - intros ->. discriminate.
Qed.

Lemma pcuic_shape_expand_lets (Σ : PCUICAst.PCUICEnvironment.global_env) kn :
  pcuic_shape (PCUICExpandLets.trans_global_env Σ) kn = pcuic_shape Σ kn.
Proof.
  rewrite /pcuic_shape PCUICExpandLetsCorrectness.trans_lookup.
  destruct (PCUICAst.PCUICEnvironment.lookup_env Σ kn) as [[cb|m]|] => //=.
  f_equal. rewrite map_mapi -mapi_cst_map. apply mapi_ext => i b. cbn.
  rewrite map_map. reflexivity.
Qed.

(** ** Passes that keep the constructors *)

Definition decl_shape (d : EAst.global_decl) : option (list (list nat)) :=
  match d with
  | EAst.InductiveDecl m =>
    Some (map (fun b => map EAst.cstr_nargs (EAst.ind_ctors b)) (EAst.ind_bodies m))
  | EAst.ConstantDecl _ => None
  end.

Lemma erased_shape_lookup Σ kn :
  erased_shape Σ kn =
  match EGlobalEnv.lookup_env Σ kn with Some d => decl_shape d | None => None end.
Proof. rewrite /erased_shape. by destruct EGlobalEnv.lookup_env as [[]|]. Qed.

Lemma erased_shape_option_map Σ' Σ f kn :
  EGlobalEnv.lookup_env Σ' kn = option_map f (EGlobalEnv.lookup_env Σ kn) ->
  (forall d, decl_shape (f d) = decl_shape d) ->
  erased_shape Σ' kn = erased_shape Σ kn.
Proof.
  intros hl hf. rewrite !erased_shape_lookup hl.
  destruct (EGlobalEnv.lookup_env Σ kn) => //=.
Qed.

Lemma erased_shape_map_snd f Σ kn :
  (forall d, decl_shape (f d) = decl_shape d) ->
  erased_shape (map (on_snd f) Σ) kn = erased_shape Σ kn.
Proof. apply erased_shape_option_map, EUnboxing.lookup_env_map_snd. Qed.

Lemma shape_step Σ' Σ f kn sh :
  EGlobalEnv.lookup_env Σ' kn = option_map f (EGlobalEnv.lookup_env Σ kn) ->
  (forall d, decl_shape (f d) = decl_shape d) ->
  erased_shape Σ' kn = Some sh -> erased_shape Σ kn = Some sh.
Proof. intros h hf. by rewrite (erased_shape_option_map _ _ _ _ h hf). Qed.

(* The declarations of an environment *)
Class HasDecls (env : Type) := decls_of : env -> EAst.global_declarations.
#[local] Instance decls_list : HasDecls EAst.global_declarations := fun Σ => Σ.
#[local] Instance decls_map : HasDecls EEnvMap.GlobalContextMap.t :=
  EEnvMap.GlobalContextMap.global_decls.

(* Every inductive type of the output has the same shape in the input *)
Definition keeps_shapes {env env' term term' value value' : Type} {eval eval'}
  `{HasDecls env} `{HasDecls env'}
  (o : Transform.t env env' term term' value value' eval eval') : Prop :=
  forall p pr kn sh, erased_shape (decls_of (transform o p pr).1) kn = Some sh ->
    erased_shape (decls_of p.1) kn = Some sh.

Lemma keeps_shapes_compose {env env' env'' term term' term'' value value' value'' : Type}
  {eval eval' eval''} `{HasDecls env} `{HasDecls env'} `{HasDecls env''}
  (o : Transform.t env env' term term' value value' eval eval')
  (o' : Transform.t env' env'' term' term'' value' value'' eval' eval'') hpp :
  keeps_shapes o -> keeps_shapes o' -> keeps_shapes (compose o o' hpp).
Proof.
  intros h h' p pr kn sh hs. cbn [transform compose] in hs. unfold run, time in hs.
  exact (h p pr kn sh (h' _ _ kn sh hs)).
Qed.

(** ** Erasure and eta-expansion *)

Lemma erase_noeta_lookup {guard : PCUICWfEnvImpl.abstract_guard_impl}
  (p : PCUICProgram.pcuic_program) pr kn decl :
  EGlobalEnv.lookup_env (EEnvMap.GlobalContextMap.global_decls
                          (transform ETransform.erase_transform_noeta p pr).1) kn = Some decl ->
  exists decl', PCUICAst.PCUICEnvironment.lookup_env (PCUICProgram.trans_env_env p.1.1) kn
                = Some decl' /\
    ErasureCorrectness.erase_decl_equal ErasureFunction.erase_mutual_inductive_body decl decl'.
Proof.
  destruct p as [Σ t]. cbn.
  unfold ETransform.erase_program, ETransform.erase_pcuic_program. cbn [fst snd].
  rewrite /ErasureFunctionProperties.erase_global_fast.
  match goal with
  |- context [ErasureFunctionProperties.erase_global_deps_fast ?deps ?X_type ?X ?decls
      ?normalization_in ?hprefix ] =>
    have heq := @ErasureFunctionProperties.erase_global_deps_fast_erase_global_deps deps X_type X
      decls normalization_in hprefix
  end; cbn in heq.
  specialize (heq (fun Σ eq => f_equal PCUICAst.PCUICEnvironment.declarations eq)).
  destruct heq as [nin' eq]; rewrite eq; clear eq.
  intros hl.
  eapply ErasureCorrectness.lookup_env_in_erase_global_deps in hl as [decl'' [hl eq']].
  - exists decl''. split; [exact hl|exact eq'].
  - destruct pr as [[[w ?]] ?]. eapply ErasureFunctionProperties.wf_fresh_globals, w.
Qed.

Lemma erase_noeta_shape {guard : PCUICWfEnvImpl.abstract_guard_impl}
  (p : PCUICProgram.pcuic_program) pr kn sh :
  erased_shape (EEnvMap.GlobalContextMap.global_decls
                  (transform ETransform.erase_transform_noeta p pr).1) kn = Some sh ->
  pcuic_shape (PCUICProgram.trans_env_env p.1.1) kn = Some sh.
Proof.
  rewrite /erased_shape /pcuic_shape.
  destruct EGlobalEnv.lookup_env as [decl|] eqn:hl; [|discriminate].
  destruct (erase_noeta_lookup _ _ _ _ hl) as (decl' & -> & heq).
  destruct decl as [cb|m], decl' as [cb'|m'] => //=. cbn in heq. subst m.
  intros [= <-]. f_equal. rewrite map_map. apply map_ext => b. cbn. rewrite map_map.
  reflexivity.
Qed.

Lemma eta_expand_shapes : keeps_shapes ETransform.lambdabox_eta_expand_transform.
Proof.
  intros p pr kn sh.
  cbn [transform ETransform.lambdabox_eta_expand_transform].
  rewrite ETransform.lambdabox_eta_expand_program_spec.
  cbn [fst decls_of decls_map EEnvMap.GlobalContextMap.global_decls EEnvMap.GlobalContextMap.make].
  rewrite /EEtaExpand.eta_expand_env erased_shape_map_snd; [exact id|].
  intros []; reflexivity.
Qed.

(** ** The λ□ passes *)

Ltac unfold_pass :=
  cbn [transform ETransform.ETransform.tr fst decls_of decls_list decls_map
       RemoveParams.remove_params_optimization ERemoveParams.strip_program
       RemoveMatchOnBox.remove_match_on_box_etransform RemoveMatchOnBox.remove_match_on_box_trans
       EOptimizePropDiscr.remove_match_on_box_program
       InlineProjections.inline_projections_etransform
       InlineProjections.inline_projections_optimization EInlineProjections.optimize_program
       ConstructorsAsBlocks.constructors_as_blocks_etransform
       ConstructorsAsBlocks.constructors_as_blocks_transformation
       EConstructorsAsBlocks.transform_blocks_program
       CoInductiveToInductive.coinductive_to_inductive_etransform
       CoInductiveToInductive.coinductive_to_inductive_transformation
       ECoInductiveToInductive.trans_program
       PushForce.push_force_etransform PushForce.push_force_transformation
       EPushForce.force_opt_program].

Ltac shape_by_lookup h := apply (shape_step _ _ _ _ _ h); intros []; reflexivity.

Lemma verified_lambdabox_pipeline_shapes {guard : PCUICWfEnvImpl.abstract_guard_impl} econf :
  keeps_shapes (verified_lambdabox_pipeline econf).
Proof.
  unfold verified_lambdabox_pipeline.
  repeat apply keeps_shapes_compose; intros p pr kn sh.
  (* Guarded to unguarded fixpoints *)
  - exact id.
  (* Removal of the constructor parameters *)
  - unfold_pass. rewrite /ERemoveParams.strip_env erased_shape_map_snd; [exact id|].
    intros []; reflexivity.
  (* Rebuilding the lookup table *)
  - exact id.
  (* Removal of the matches on boxes *)
  - unfold_pass. shape_by_lookup (EOptimizePropDiscr.lookup_env_remove_match_on_box kn (proj1 (proj1 pr))).
  - exact id.
  (* Inlining of the projections *)
  - unfold_pass. shape_by_lookup (EInlineProjections.lookup_env_optimize kn (proj1 (proj1 pr))).
  - exact id.
  (* Constructors as blocks *)
  - unfold_pass. shape_by_lookup (EConstructorsAsBlocks.lookup_env_transform_blocks (Σ := p.1) kn).
  (* Inlining of constants *)
  - cbn [decls_of decls_list].
    rewrite (erased_shape_option_map _ _ _ _ (ErasureCorrectness.lookup_inline econf p pr kn));
      [exact id|].
    intros d; destruct (inlining econf), d; reflexivity.
  - exact id.
  (* Coinductive types to inductive types *)
  - unfold_pass. shape_by_lookup (ECoInductiveToInductive.lookup_env_trans kn (proj1 pr)).
  (* Pushing the forces *)
  - unfold_pass. shape_by_lookup (EPushForce.lookup_env_force_opt p.1 kn).
Qed.

(** ** The λ□ optimisations of MetaRocq

    They keep the inductive types: [lookup_minductive] is the same before and after each of
    them. *)

Lemma shape_minductive Σ' Σ kn sh :
  EGlobalEnv.lookup_minductive Σ' kn = EGlobalEnv.lookup_minductive Σ kn ->
  erased_shape Σ' kn = Some sh -> erased_shape Σ kn = Some sh.
Proof.
  rewrite /erased_shape /EGlobalEnv.lookup_minductive.
  destruct (EGlobalEnv.lookup_env Σ' kn) as [[]|], (EGlobalEnv.lookup_env Σ kn) as [[]|] => //=.
  (* [bind] is opaque here *)
  all: move=> h; vm_compute in h; first [discriminate h | injection h as ->; exact id].
Qed.

Lemma keeps_shapes_minductive {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.self_transform EAst.global_declarations EAst.term
         (eval_eprogram wfl) (eval_eprogram wfl)) :
  (forall p pr kn, EGlobalEnv.lookup_minductive (transform o p pr).1 kn =
                   EGlobalEnv.lookup_minductive p.1 kn) ->
  keeps_shapes o.
Proof. intros h p pr kn sh. exact (shape_minductive _ _ kn sh (h p pr kn)). Qed.

Lemma keeps_shapes_optional {wfl : EWcbvEval.WcbvFlags} b
  (o : Transform.self_transform EAst.global_declarations EAst.term
         (eval_eprogram wfl) (eval_eprogram wfl)) :
  keeps_shapes o -> keeps_shapes (ETransform.optional_self_transform b o).
Proof. destruct b => //. intros _ p pr kn sh. exact id. Qed.

Lemma keeps_shapes_optional_false {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.self_transform EAst.global_declarations EAst.term
         (eval_eprogram wfl) (eval_eprogram wfl)) :
  keeps_shapes (ETransform.optional_self_transform false o).
Proof. intros p pr kn sh. exact id. Qed.

Lemma gstages_minductive p p' : ESpecRel.gstages p p' ->
  forall kn, EGlobalEnv.lookup_minductive p'.1 kn = EGlobalEnv.lookup_minductive p.1 kn.
Proof.
  induction 1 as [|p p' p'' [_ _ hind _ _ _] _ IH] => // kn. by rewrite IH hind.
Qed.

Lemma lift_program_minductive {efl : EEnvFlags} (p : eprogram) kn :
  wf_eprogram efl p ->
  EGlobalEnv.lookup_minductive (ELiftConstants.lift_program efl p).1 kn =
  EGlobalEnv.lookup_minductive p.1 kn.
Proof.
  unfold ELiftConstants.lift_program. destruct (ELiftConstants.lift_enabled efl p.1) eqn:He => //.
  unfold ELiftConstants.lift_enabled in He. move/andP: He => [/andP [HtC _] Hnl].
  apply ELiftConstants.NoLift_of in Hnl.
  destruct p as [Σ t]; cbn in *. intros [Hwg Hwt].
  have Hinv := ELiftConstants.lift_env_inv HtC Σ Hnl Hwg.
  destruct (ELiftConstants.lift_env Σ) as [Σ1 tbl]. cbn in Hinv.
  destruct Hinv as [Hok Hfr Hind Hcst Hnone Hwf1].
  destruct (ELiftConstants.lift_body_spec tbl t) as (t' & vs & -> & Hin & Hr).
  rewrite ELiftConstants.new_decls_nd. cbn. rewrite ELiftConstants.nd_minductive; auto.
Qed.

Lemma optimize_shapes opts :
  keeps_shapes (Optimizations.optimize_transforms (certirocq_optimizations opts)).
Proof.
  unfold Optimizations.optimize_transforms. cbv zeta.
  repeat apply keeps_shapes_compose.
  (* Boxes and lazy/force are left to CertiRocq's own passes *)
  all: first [ exact (keeps_shapes_optional_false _)
             | apply keeps_shapes_optional, keeps_shapes_minductive; intros p pr kn ].
  (* Specialisation of the instances *)
  - rewrite Optimizations.specialize_instances_rebuild_transformation_spec.
    exact (gstages_minductive _ _
      (EInstanceSpecialize.specialize_instances_program_gstages
        (efl := EExtraFlags.extra_env_flags) (hasapp := eq_refl) (hblocks := eq_refl)
        p (proj1 pr)) kn).
  (* Common subexpressions *)
  - apply ECommonSubexpr.lookup_minductive_cse.
  (* The simplifications of λ□ *)
  - apply ELboxOptsWf.lookup_minductive_optimize_env.
  - apply ELboxOptsWf.lookup_minductive_optimize_env.
  - apply ELboxOptsWf.lookup_minductive_optimize_env.
  (* Lifting of the constants *)
  - exact (lift_program_minductive p kn pr).
Qed.

(** ** CertiRocq's passes after MetaRocq *)

Lemma recursors_shapes b efl wfl excluded hApp hBox :
  keeps_shapes (ETransform.optional_self_transform b
    (recursor_inlining_transformation efl wfl excluded hApp hBox)).
Proof.
  apply keeps_shapes_optional, keeps_shapes_minductive. apply recursor_inlining_minductive.
Qed.

Ltac unfold_post_pass :=
  cbn [transform fst decls_of decls_list decls_map
       Unboxing.unbox_transformation EUnboxing.unbox_program
       ConstsToValues.consts_to_values_transformation EConstantsToValues.consts_to_values_program
       ImplementLazyForce.implement_lazy_force_transformation
       EImplementLazyForce.implement_lazy_force_program
       ImplementBox.implement_box_transformation EImplementBox.implement_box_program
       EBetaCorrect.betared_transformation EBeta.betared_program].

Lemma post_pipeline_shapes econf opts :
  inductives_extraction (enable_unsafe econf) = false ->
  keeps_shapes (certirocq_post_metarocq_pipeline econf opts).
Proof.
  destruct econf as [[? extr ?] ? ? ? ? ?]. intros hunsafe. cbn in hunsafe. subst extr.
  unfold certirocq_post_metarocq_pipeline.
  have ho := optimize_shapes opts.
  (* The λ□ optimisations, by [optimize_shapes], and the inlining of the recursors *)
  repeat (first [exact ho | apply recursors_shapes | apply keeps_shapes_compose]);
    intros p pr kn sh.
  (* Rebuilding the lookup table *)
  - exact id.
  (* Unboxing *)
  - unfold_post_pass.
    shape_by_lookup (EUnboxing.lookup_env_map_snd (EEnvMap.GlobalContextMap.global_decls p.1)
                       (EUnboxing.unbox_decl p.1) kn).
  (* The extraction of inductive types (unsafe) is skipped *)
  - exact id.
  (* β-reduction, twice *)
  - unfold_post_pass. shape_by_lookup (EBetaCorrect.lookup_env_betared p.1 kn).
  - unfold_post_pass. shape_by_lookup (EBetaCorrect.lookup_env_betared p.1 kn).
  (* Constants to values *)
  - unfold_post_pass.
    shape_by_lookup (EUnboxing.lookup_env_map_snd p.1
                       EConstantsToValues.consts_to_values_global_decl kn).
  (* Lazy and force *)
  - unfold_post_pass.
    shape_by_lookup (EUnboxing.lookup_env_map_snd p.1
                       EImplementLazyForce.implement_lazy_force_decl kn).
  (* Boxes *)
  - unfold_post_pass.
    shape_by_lookup (EUnboxing.lookup_env_map_snd p.1 EImplementBox.implement_box_decl kn).
Qed.

(** ** The whole pipeline *)

(** The reordering of constructors of an inductive mapping *)

Definition reorder_shape (m : inductives_mapping) kn (sh : list (list nat)) : list (list nat) :=
  mapi (fun i l => reorder_brs m {| inductive_mind := kn; inductive_ind := i |} l) sh.

Lemma template_shape_reorder m Σ kn :
  template_shape (reorder_genv m Σ) kn = option_map (reorder_shape m kn) (template_shape Σ kn).
Proof.
  rewrite /template_shape lookup_env_reorder.
  destruct (Ast.Env.lookup_env Σ kn) as [[|mib]|] => //=. f_equal.
  rewrite /reorder_shape map_mapi mapi_map. apply mapi_ext => i b.
  rewrite /reorder_one_ind /reorder_brs.
  destruct EReorderCstrs.lookup_inductive_assoc as [[? tags]|] => //=.
  by rewrite map_reorder_list.
Qed.

Lemma erased_shape_reorder m Σ kn :
  erased_shape (EReorderCstrs.reorder_env m Σ) kn = option_map (reorder_shape m kn) (erased_shape Σ kn).
Proof.
  rewrite /erased_shape EReorderCstrs.lookup_env_reorder.
  destruct (EGlobalEnv.lookup_env Σ kn) as [[|mib]|] => //=. f_equal.
  rewrite /reorder_shape map_mapi mapi_map. apply mapi_ext => i b.
  rewrite /EReorderCstrs.reorder_one_ind /reorder_brs.
  destruct EReorderCstrs.lookup_inductive_assoc as [[? tags]|] => //=.
  by rewrite map_reorder_list.
Qed.

Lemma lambdabox_mapping_shape {guard : PCUICWfEnvImpl.abstract_guard_impl} econf q pr kn sh :
  erased_shape (transform (verified_lambdabox_pipeline_mapping econf) q pr).1 kn = Some sh ->
  exists sh0, erased_shape (EEnvMap.GlobalContextMap.global_decls q.2.1) kn = Some sh0 /\
    sh = reorder_shape q.1 kn sh0.
Proof.
  move: pr. case: q => m' q' pr.
  rewrite /verified_lambdabox_pipeline_mapping. cbv zeta.
  cbn [transform compose]. cbv beta delta [Transform.run Transform.time].
  cbn [transform compose]. cbv beta delta [Transform.run Transform.time].
  move=> hs.
  match type of hs with erased_shape (transform _ ?X ?prX).1 _ = _ =>
    have h1 := verified_lambdabox_pipeline_shapes econf X prX kn sh hs end.
  move: h1.
  cbn [decls_of decls_map transform RebuildWfEnv.rebuild_wf_env_transform
    RebuildWfEnv.rebuild_wf_env ReorderCstrs.reorder_cstrs_transformation
    EReorderCstrs.reorder_program fst snd EEnvMap.GlobalContextMap.global_decls
    EEnvMap.GlobalContextMap.make].
  rewrite erased_shape_reorder.
  change (ReorderCstrs.to_program q').1 with (EEnvMap.GlobalContextMap.global_decls q'.1).
  destruct (erased_shape (EEnvMap.GlobalContextMap.global_decls q'.1) kn) as [sh0|] => //= - [<-].
  by exists sh0.
Qed.

Lemma eta_mapping_shape q pr kn sh :
  erased_shape (EEnvMap.GlobalContextMap.global_decls
    (transform lambdabox_eta_expand_transform_mapping q pr).2.1) kn = Some sh ->
  erased_shape (EEnvMap.GlobalContextMap.global_decls q.2.1) kn = Some sh.
Proof.
  move: pr. case: q => m' q' pr.
  cbn [transform lambdabox_eta_expand_transform_mapping fst snd].
  exact (eta_expand_shapes q' (proj2 pr) kn sh).
Qed.

Lemma erase_mapping_shape {guard : PCUICWfEnvImpl.abstract_guard_impl} q pr kn sh :
  erased_shape (EEnvMap.GlobalContextMap.global_decls
    (transform erase_transform_noeta_mapping q pr).2.1) kn = Some sh ->
  pcuic_shape (PCUICProgram.trans_env_env q.2.1.1) kn = Some sh.
Proof.
  move: pr. case: q => m' q' pr.
  cbn [transform erase_transform_noeta_mapping fst snd].
  exact (erase_noeta_shape q' (proj2 pr) kn sh).
Qed.

Lemma expand_lets_mapping_shape {cf : config.checker_flags} K q pr kn :
  pcuic_shape (PCUICProgram.trans_env_env
    (transform (pcuic_expand_lets_transform_noeta_mapping K) q pr).2.1.1) kn =
  pcuic_shape (PCUICProgram.trans_env_env q.2.1.1) kn.
Proof.
  move: pr. case: q => m' [Σ t] pr.
  cbn [transform pcuic_expand_lets_transform_noeta_mapping
    PCUICTransform.pcuic_expand_lets_transform_noeta PCUICExpandLets.expand_lets_program
    fst snd PCUICProgram.trans_env_env PCUICProgram.build_global_env_map
    PCUICExpandLets.trans_global].
  apply pcuic_shape_expand_lets.
Qed.

Lemma lbox_eta_mapping_shape {guard : PCUICWfEnvImpl.abstract_guard_impl} econf p pr kn sh :
  erased_shape (transform (verified_lbox_eta_erasure_pipeline_mapping econf) p pr).1 kn
    = Some sh ->
  exists sh0, pcuic_shape (PCUICProgram.trans_env_env p.2.1.1) kn = Some sh0 /\
    sh = reorder_shape p.1 kn sh0.
Proof.
  move: pr. case: p => m' p' pr.
  rewrite /verified_lbox_eta_erasure_pipeline_mapping. cbv zeta.
  cbn [transform compose]. cbv beta delta [Transform.run Transform.time].
  cbn [transform compose]. cbv beta delta [Transform.run Transform.time].
  move=> hs.
  match type of hs with erased_shape (transform _ ?X ?prX).1 _ = _ =>
    have h1 := lambdabox_mapping_shape econf X prX kn sh hs end.
  destruct h1 as [sh0 [hs0 ->]].
  exists sh0. split.
  - move: hs0 => /eta_mapping_shape /erase_mapping_shape.
    by rewrite expand_lets_mapping_shape.
  - cbn [transform pcuic_expand_lets_transform_noeta_mapping
      erase_transform_noeta_mapping lambdabox_eta_expand_transform_mapping fst].
    reflexivity.
Qed.

Theorem erased_program_shape (o : Options) (p : Ast.Env.program) hwt hmap kn sh :
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  erased_shape (erased_program o p hwt hmap).1 kn = Some sh ->
  template_shape (reorder_genv (Pipeline_utils.inductives_mapping o) p.1) kn = Some sh.
Proof.
  intros htyped hunsafe.
  have pr := erasure_pipeline_pre (erasure_config o) (lbox_optimizations o) _ p hmap hwt.
  rewrite /erased_program (erase_program_run _ _ _ _ _ _ pr).
  move: pr. rewrite /certirocq_erasure_pipeline htyped => pr.
  cbn [transform compose]. unfold run, time.
  move=> hs. have hs1 := post_pipeline_shapes _ _ hunsafe _ _ _ _ hs.
  move: hs1. rewrite /Erasure.erasure_pipeline_mapping.
  cbn [transform compose]. unfold run, time.
  cbn [transform untyped_pre_erasure_pipeline_mapping template_to_pcuic_noeta_mapping
    PCUICTransform.template_to_pcuic_transform_noeta TemplateToPCUIC.trans_template_program
    fst snd decls_of decls_list].
  cbv beta delta [Transform.time decls_of decls_list]. move=> hs2.
  have h2 := lbox_eta_mapping_shape _ _ _ kn sh hs2.
  destruct h2 as [sh0 [hs0 ->]].
  rewrite template_shape_reorder (pcuic_shape_trans _ _ _ hs0).
  reflexivity.
Qed.
