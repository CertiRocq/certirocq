(** * Erasure of a function applied to a closed first-order value *)

From Stdlib Require Import ssreflect ssrbool List NArith ProofIrrelevance Lia.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Transform.
From MetaRocq.Template Require Ast WcbvEval Typing TemplateProgram.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram EGlobalEnv.
From Equations Require Import Equations.
From MetaRocq.Erasure Require EAstUtils ELiftSubst ECSubst EWcbvEval EFirstorder EInduction
  EUnboxing EConstantsToValues EImplementLazyForce EImplementBox ECoInductiveToInductive.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder ErasureFirstorderGen.
From MetaRocq.PCUIC Require PCUICFirstorderGen.
From MetaRocq.PCUIC Require PCUICAst PCUICEtaExpand.
From MetaRocq.PCUIC Require PCUICProgram.
Import PCUICProgram (global_env_ext_map_global_env_ext, global_env_ext_map_global_env_map).
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC TemplateToPCUICCorrectness
  TemplateToPCUICWcbvEval.
From MetaRocq.Template Require TypingWf.
From MetaRocq.Erasure Require Extract.
From MetaRocq.ErasurePlugin Require Import Erasure.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env anf_correct
  anf_toplevel.
From CertiRocq.Compiler Require Import erasure_guard.
From CertiRocq.Compiler Require Import metarocq_pipeline pipeline correctness pipeline_correctness
  erasure_app fo_sig fo_table fo_sorted_gen erasure_fo_syntactic.

Import ListNotations.
Open Scope bs_scope.
Local Open Scope nat_scope.

Import ErasureFirstorder (unbox_fo, is_unboxable_ctor).

(** ** Trees of constructors in an extended environment *)

Lemma fo_block_lookup Σ i n m :
  lookup_constructor_pars_args Σ i n = Some (0, m) -> isSome (lookup_constructor Σ i n).
Proof. rewrite /lookup_constructor_pars_args. by case: lookup_constructor. Qed.

(** Unboxing a tree only looks at its own constructors. *)
Lemma unbox_fo_extends Σ Σ0 t :
  extends Σ Σ0 -> EFirstorder.firstorder_evalue_block Σ t -> unbox_fo Σ0 t = unbox_fo Σ t.
Proof.
  move=> ex. apply: (EFirstorder.firstorder_evalue_block_elim Σ
    (P := fun t => unbox_fo Σ0 t = unbox_fo Σ t)) => i n args hl _ hP.
  have hu : is_unboxable_ctor Σ0 i n = is_unboxable_ctor Σ i n.
  { case: n hl => [|n] hl //=.
    by rewrite (extends_lookup_constructor_inv _ _ _ _ ex (fo_block_lookup _ _ _ _ hl)). }
  have hm : map (unbox_fo Σ0) args = map (unbox_fo Σ) args.
  { elim: hP => //= x l -> _ ->. done. }
  rewrite /= hu hm. case: is_unboxable_ctor => //. case: args hP {hl hm} => [|x [|y l]] hP //.
  by inversion hP.
Qed.

Lemma unbox_fo_extends_sorted Σ Σ0 sig ind t :
  extends Σ Σ0 -> sig_declared Σ sig -> fo_sorted_gen sig ind t -> unbox_fo Σ0 t = unbox_fo Σ t.
Proof.
  move=> ex hdecl. move: ind t.
  apply: (fo_sorted_gen_elim sig (fun _ t => unbox_fo Σ0 t = unbox_fo Σ t)) => // ind n args fc hc _ hP.
  have [mdecl [idecl [cdecl [hl _]]]] := sig_declared_ctor _ _ _ _ _ hdecl hc.
  have hu : is_unboxable_ctor Σ0 (key_ind ind) n = is_unboxable_ctor Σ (key_ind ind) n.
  { case: n hl {hc} => [|n] hl //=. have hs : isSome (EGlobalEnv.lookup_constructor Σ (key_ind ind) 0) by rewrite hl.
    by rewrite (extends_lookup_constructor_inv _ _ _ _ ex hs). }
  have hm : map (unbox_fo Σ0) args = map (unbox_fo Σ) args.
  { elim: hP => //= x l y ys -> _ ->. done. }
  rewrite /= hu hm. case: is_unboxable_ctor => //. case: args hP {hl hm} => [|x [|y l]] hP //.
  by inversion hP.
Qed.

Lemma fo_block_wellformed {efl : EEnvFlags} Σ k t :
  has_tConstruct -> cstr_as_blocks -> EFirstorder.firstorder_evalue_block Σ t -> wellformed Σ k t.
Proof.
  move=> hc hb. apply: (EFirstorder.firstorder_evalue_block_elim Σ
    (P := fun t => wellformed Σ k t)) => i n args hl _ hP.
  rewrite /= hc hb hl (fo_block_lookup _ _ _ _ hl) /= eqb_refl /=.
  apply/forallb_forall => x hx. by move/Forall_forall: hP; apply.
Qed.

(** [fs_value_to_term] is injective on trees, with inverse [fs_of_tree]. *)
Lemma fs_value_to_term_tree Σ t v :
  EFirstorder.firstorder_evalue_block Σ t -> fs_value_to_term v = t -> v = fs_of_tree t.
Proof.
  move=> h. move: h v. apply: (EFirstorder.firstorder_evalue_block_elim Σ
    (P := fun t => forall v, fs_value_to_term v = t -> v = fs_of_tree t)) => i n args _ _ hP.
  case=> [[ind c] vs|vs na b|vs mfix idx|pv] /=.
  - move=> [-> <- hvs]. rewrite /dcon_of_con N2Nat.id. f_equal. subst args.
    elim: vs hP => //= v vs IH hP. inversion hP; subst. f_equal; auto.
  - move=> h. have := substl_lambda (map fs_value_to_term vs) na b. by rewrite h.
  - move=> h. have := substl_fix (map fs_value_to_term vs) mfix idx. by rewrite h.
  - by [].
Qed.

(** ** Trees with erased fields, related by [fo_erel_block] to values *)

Import ErasureFirstorderGen (fo_erel_block, fo_erel_block_box, fo_erel_block_construct, fo_ctrue).

Lemma fo_erel_block_elim C (P : term -> term -> Prop) :
  (forall w, P tBox w) ->
  (forall i n sargs args, C i n 0 #|sargs| -> Forall2 (fo_erel_block C) sargs args ->
     Forall2 P sargs args -> P (tConstruct i n sargs) (tConstruct i n args)) ->
  forall s w, fo_erel_block C s w -> P s w.
Proof.
  intros hb hc. fix aux 3. intros s w h. destruct h as [w|i n sargs args hC ha]; first exact: hb.
  apply (hc i n sargs args hC ha). clear hC. revert ha. revert args. revert sargs.
  fix aux' 3. intros sargs args ha. destruct ha; constructor.
  - now apply aux.
  - now apply aux'.
Qed.

Lemma Forall2_map_r {A B} (P : A -> B -> Prop) (f : B -> B) l l' :
  Forall2 (fun a b => P a (f b)) l l' -> Forall2 P l (map f l').
Proof. elim=> //= *; by constructor. Qed.

Lemma Forall2_map_lr {A} (P : A -> A -> Prop) (f g : A -> A) l l' :
  Forall2 (fun a b => P (f a) (g b)) l l' -> Forall2 P (map f l) (map g l').
Proof. elim=> //= *; by constructor. Qed.

(** Passes acting on constructors argument-wise preserve the relation. *)
Lemma fo_erel_block_map (f : term -> term) C s w :
  (forall i n args, f (tConstruct i n args) = tConstruct i n (map f args)) ->
  fo_erel_block C s w -> fo_erel_block C s (f w).
Proof.
  move=> hf. move: s w.
  apply: (fo_erel_block_elim C (fun s w => fo_erel_block C s (f w))) => [w'|i n sargs args hC _ hP].
  1: by constructor.
  rewrite hf. constructor => //. exact: Forall2_map_r.
Qed.

Lemma fo_erel_block_unbox (Σm : EEnvMap.GlobalContextMap.t) C s w :
  fo_erel_block C s w ->
  fo_erel_block C (unbox_fo (EEnvMap.GlobalContextMap.global_decls Σm) s) (EUnboxing.unbox Σm w).
Proof.
  move: s w. set Σu := EEnvMap.GlobalContextMap.global_decls Σm.
  apply: (fo_erel_block_elim C (fun s w => fo_erel_block C (unbox_fo Σu s) (EUnboxing.unbox Σm w)))
    => [w'|ind c sargs args hC ha hP]; first by constructor.
  simp unbox.
  have hu : EUnboxing.is_unboxable Σm ind c =
    is_unboxable_ctor (EEnvMap.GlobalContextMap.global_decls Σm) ind c.
  { destruct c; simp is_unboxable => //=. rewrite EEnvMap.GlobalContextMap.lookup_constructor_spec.
    destruct EGlobalEnv.lookup_constructor as [[[]]|] => //. }
  have hm : Forall2 (fo_erel_block C) (map (unbox_fo (EEnvMap.GlobalContextMap.global_decls Σm)) sargs)
    (map (EUnboxing.unbox Σm) args) by exact: Forall2_map_lr.
  have hl : #|map (unbox_fo (EEnvMap.GlobalContextMap.global_decls Σm)) sargs| = #|sargs| by rewrite length_map.
  destruct (PCUICSafeReduce.inspect (EUnboxing.is_unboxable Σm ind c)) as [[] hunb].
  all: have e := eq_trans hunb hu; cbn [unbox_fo]; rewrite -e.
  - destruct args as [|a [|a' args']]; simp unbox.
    + inversion ha; subst. by constructor.
    + inversion hP as [|? ? ? ? h0 h1]; subst. by inversion h1; subst.
    + inversion ha as [|x1 ? s1 ? _ ha1]; subst. inversion ha1 as [|x2 ? s2 ? _ _]; subst.
      cbn. constructor; [by rewrite /= length_map|exact: hm].
  - simp unbox. constructor; rewrite ?hl //.
Qed.

Lemma unbox_fo_ext_erel C Σ Σ' s w :
  (forall ind c, is_unboxable_ctor Σ ind c = is_unboxable_ctor Σ' ind c) ->
  fo_erel_block C s w -> unbox_fo Σ s = unbox_fo Σ' s.
Proof.
  move=> hΣ. move: s w. apply: (fo_erel_block_elim C (fun s _ => unbox_fo Σ s = unbox_fo Σ' s))
    => // ind c sargs args _ _ hP /=.
  have -> : map (unbox_fo Σ) sargs = map (unbox_fo Σ') sargs.
  { clear -hP. elim: hP => //= *; congruence. }
  rewrite hΣ. destruct is_unboxable_ctor => //. destruct sargs as [|a [|]] => //.
  inversion hP; subst. by cbn; congruence.
Qed.

(** Without optimisations, the block of the λ□ optimisations keeps the value *)
Lemma no_optimizations_obseq p pr p' v v' :
  Transform.obseq (Optimizations.optimize_transforms (certirocq_optimizations Optimizations.no_optimizations))
    p pr p' v v' -> v' = v.
Proof.
  rewrite /Optimizations.optimize_transforms. cbv zeta. intros obs.
  repeat (apply ErasureFirstorder.obseq_compose_inv in obs as (? & obs & ?)).
  cbn [Transform.obseq ETransform.optional_self_transform certirocq_optimizations
       Optimizations.no_optimizations
       Optimizations.specialize_instances Optimizations.common_subexpressions
       Optimizations.lambdabox_simplifications Optimizations.lift_constants
       Optimizations.implement_boxes Optimizations.implement_lazy_force
       ELboxOpts.no_lbox_opts ELboxOpts.lbox_iota ELboxOpts.lbox_case_id ELboxOpts.any_lbox_opts
       ELboxOpts.without_case_id ELboxOpts.lbox_fix_eta ELboxOpts.lbox_case_fun
       ELboxOpts.lbox_let_fun orb] in *.
  by subst.
Qed.

(** [post_pipeline_firstorder] for values related to trees with erased fields. *)
Lemma post_pipeline_erel econf (p : eprogram) pr p' C s v v' :
  enable_unsafe econf = no_unsafe_passes ->
  fo_erel_block C s v ->
  Transform.obseq (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) p pr p' v v' ->
  fo_erel_block C (unbox_fo (Transform.transform (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) p pr).1 s) v'.
Proof.
  destruct econf as [unsafe ? ? ? ? ?]. intros hunsafe hrel. cbn in hunsafe. subst unsafe.
  unfold certirocq_post_metarocq_pipeline in pr |- *.
  intros obs.
  repeat (apply ErasureFirstorder.obseq_compose_inv in obs as (? & obs & ?)).
  match goal with H : Transform.obseq (Optimizations.optimize_transforms _) _ _ _ _ _ |- _ =>
    apply no_optimizations_obseq in H end.
  cbn [Transform.obseq RebuildWfEnv.rebuild_wf_env_transform
       CoInductiveToInductive.coinductive_to_inductive_transformation Unboxing.unbox_transformation
       ETransform.optional_self_transform ConstsToValues.consts_to_values_transformation
       ImplementLazyForce.implement_lazy_force_transformation
       ImplementBox.implement_box_transformation Erasure.no_unsafe_passes Erasure.make_unsafe_passes
       Erasure.inductives_extraction Erasure.betared Erasure.enable_unsafe] in *.
  subst.
  match goal with |- context [EUnboxing.unbox ?Σm ?w] => have hu := fo_erel_block_unbox Σm C s w hrel end.
  erewrite unbox_fo_ext_erel; last exact: hrel.
  - apply: fo_erel_block_map; first by move=> *; simp implement_box; rewrite ?map_InP_spec.
    apply: fo_erel_block_map; first by move=> *; simp implement_lazy_force; rewrite ?map_InP_spec.
    apply: fo_erel_block_map; first by move=> *; reflexivity.
    exact: hu.
  - move=> ind c.
    cbn [Transform.transform Transform.compose Transform.run Transform.time fst
         ImplementBox.implement_box_transformation ImplementLazyForce.implement_lazy_force_transformation
         ConstsToValues.consts_to_values_transformation
         Unboxing.unbox_transformation EImplementBox.implement_box_program
         EImplementLazyForce.implement_lazy_force_program
         EConstantsToValues.consts_to_values_program EUnboxing.unbox_program].
    rewrite /EImplementBox.implement_box_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementBox.implement_box_decl); [|by case].
    rewrite /EImplementLazyForce.implement_lazy_force_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementLazyForce.implement_lazy_force_decl); [|by case].
    rewrite ErasureFirstorder.is_unboxable_ctor_consts_to_values.
    rewrite /EUnboxing.unbox_env (ErasureFirstorder.is_unboxable_ctor_map (EUnboxing.unbox_decl _)); [|by case].
    reflexivity.
Qed.

(** ** Trees with erased leaves through the post-passes *)

Inductive bblock (Σ : global_context) : term -> Prop :=
| bblock_box : bblock Σ tBox
| bblock_con i n args : lookup_constructor_pars_args Σ i n = Some (0, #|args|) ->
    Forall (bblock Σ) args -> bblock Σ (tConstruct i n args).

Lemma bblock_elim Σ (P : term -> Prop) :
  P tBox ->
  (forall i n args, lookup_constructor_pars_args Σ i n = Some (0, #|args|) ->
    Forall (bblock Σ) args -> Forall P args -> P (tConstruct i n args)) ->
  forall t, bblock Σ t -> P t.
Proof.
  move=> hb hc. fix F 2. move=> t [|i n args hl ha]; first exact hb.
  apply: hc => //. clear hl. induction ha; constructor; auto.
Qed.

Lemma block_bblock Σ t : EFirstorder.firstorder_evalue_block Σ t -> bblock Σ t.
Proof.
  apply: (EFirstorder.firstorder_evalue_block_elim Σ (P := bblock Σ)) => i n args hl _ hP.
  by constructor.
Qed.

Lemma sorted_gen_bblock Σ sig ind t : sig_declared Σ sig -> fo_sorted_gen sig ind t -> bblock Σ t.
Proof.
  move=> hd. move: ind t. apply: (fo_sorted_gen_elim sig (fun _ t => bblock Σ t))
    => [|{}ind c args fc hc ha hP]; first constructor.
  case: (sig_declared_ctor _ _ _ _ _ hd hc) => [mdecl [idecl [cdecl [hl [hn [_ [_ ha']]]]]]].
  constructor.
  - rewrite (EGlobalEnv.lookup_constructor_pars_args_cstr_arity _ _ _ _ _ _ hl) hn ha'.
    by rewrite (Forall2_length ha).
  - exact: Forall2_Forall_r hP.
Qed.

Lemma bblock_extends Σ Σ0 t : extends Σ Σ0 -> bblock Σ t -> bblock Σ0 t.
Proof.
  move=> ex. move: t. apply: (bblock_elim Σ (bblock Σ0)); first constructor.
  move=> i n args hl _ hP. constructor => //.
  rewrite /lookup_constructor_pars_args (extends_lookup_constructor_inv _ _ _ _ ex) //.
  exact: fo_block_lookup hl.
Qed.

Lemma unbox_fo_bblock Σw Σ t : bblock Σw t -> bblock Σw (unbox_fo Σ t).
Proof.
  move: t. apply: (bblock_elim Σw (fun t => bblock Σw (unbox_fo Σ t))); first by constructor.
  move=> i n args hl _ hP /=.
  have hcstr : bblock Σw (tConstruct i n (map (unbox_fo Σ) args)).
  { constructor; rewrite ?length_map //. clear -hP. induction hP; constructor; auto. }
  case: is_unboxable_ctor => //. case: args hl hP hcstr => [|a [|]] hl hP hcstr //. by inversion hP.
Qed.

Lemma unbox_bblock (Σ : EEnvMap.GlobalContextMap.t) Σw t :
  bblock Σw t -> EUnboxing.unbox Σ t = unbox_fo (EEnvMap.GlobalContextMap.global_decls Σ) t.
Proof.
  move: t. apply: (bblock_elim Σw (fun t => EUnboxing.unbox Σ t =
    unbox_fo (EEnvMap.GlobalContextMap.global_decls Σ) t)); first by simp unbox.
  move=> ind c args _ _ H1. simp unbox.
  have hu : EUnboxing.is_unboxable Σ ind c =
    is_unboxable_ctor (EEnvMap.GlobalContextMap.global_decls Σ) ind c.
  { destruct c; simp is_unboxable => //=. rewrite EEnvMap.GlobalContextMap.lookup_constructor_spec.
    destruct EGlobalEnv.lookup_constructor as [[[]]|] => //. }
  destruct (PCUICSafeReduce.inspect (EUnboxing.is_unboxable Σ ind c)) as [[] hunb].
  all: have e := eq_trans hunb hu; cbn [unbox_fo]; rewrite -e.
  all: have hmap : map (EUnboxing.unbox Σ) args =
    map (unbox_fo (EEnvMap.GlobalContextMap.global_decls Σ)) args
    by (clear -H1; induction H1; cbn; congruence).
  - destruct args as [|a [|a' args]]; simp unbox; rewrite ?hmap //. now inversion H1.
  - simp unbox. now rewrite hmap.
Qed.

Lemma consts_to_values_bblock Σw t : bblock Σw t -> EConstantsToValues.consts_to_values t = t.
Proof.
  move: t. apply: (bblock_elim Σw (fun t => EConstantsToValues.consts_to_values t = t)) => // i n args _ _ hP /=. f_equal. exact: ErasureFirstorder.map_id_tree.
Qed.

Lemma implement_lazy_force_bblock Σw t : bblock Σw t -> EImplementLazyForce.implement_lazy_force t = t.
Proof.
  move: t. apply: (bblock_elim Σw (fun t => EImplementLazyForce.implement_lazy_force t = t));
    first by simp implement_lazy_force.
  move=> i n args _ _ hP. simp implement_lazy_force. rewrite ?map_InP_spec.
  f_equal. exact: ErasureFirstorder.map_id_tree.
Qed.

Lemma implement_box_con i n args :
  EImplementBox.implement_box (tConstruct i n args) = tConstruct i n (map EImplementBox.implement_box args).
Proof. simp implement_box. by rewrite ?map_InP_spec. Qed.

Lemma implement_box_box : EImplementBox.implement_box tBox = EImplementBox.iBox.
Proof. by simp implement_box. Qed.

Lemma unbox_fo_ext_bblock Σ Σ' Σw t :
  (forall ind c, is_unboxable_ctor Σ ind c = is_unboxable_ctor Σ' ind c) ->
  bblock Σw t -> unbox_fo Σ t = unbox_fo Σ' t.
Proof.
  move=> hΣ. move: t. apply: (bblock_elim Σw (fun t => unbox_fo Σ t = unbox_fo Σ' t))
    => // i n args _ _ hP /=. rewrite hΣ.
  have -> : map (unbox_fo Σ) args = map (unbox_fo Σ') args.
  { clear -hP. induction hP; cbn; congruence. }
  case: is_unboxable_ctor => //. case: args hP => [|a [|]] hP //. by inversion hP.
Qed.

Lemma unbox_fo_extends_bblock Σ Σ0 t :
  extends Σ Σ0 -> bblock Σ t -> unbox_fo Σ0 t = unbox_fo Σ t.
Proof.
  move=> ex. move: t. apply: (bblock_elim Σ (fun t => unbox_fo Σ0 t = unbox_fo Σ t)) => // i n args hl _ hP.
  have hu : is_unboxable_ctor Σ0 i n = is_unboxable_ctor Σ i n.
  { case: n hl => [|n] hl //=.
    by rewrite (extends_lookup_constructor_inv _ _ _ _ ex (fo_block_lookup _ _ _ _ hl)). }
  have hm : map (unbox_fo Σ0) args = map (unbox_fo Σ) args.
  { elim: hP => //= x l -> _ ->. done. }
  rewrite /= hu hm. case: is_unboxable_ctor => //. case: args hP {hl hm} => [|x [|y l]] hP //.
  by inversion hP.
Qed.

(** ** The CertiRocq post-passes on an application *)

Lemma extends_map_snd (f : global_decl -> global_decl) Σ Σ0 :
  extends Σ Σ0 -> extends (map (on_snd f) Σ) (map (on_snd f) Σ0).
Proof.
  move=> ex kn d. rewrite !ECoInductiveToInductive.lookup_env_map_snd.
  case h: (lookup_env Σ kn) => [d0|] //= [<-]. by rewrite (ex _ _ h).
Qed.

(** The post-MetaRocq passes map an application [q0.2 u] of a first-order tree [u] to the
    application of the transformed [q0.2] to the unboxed tree, extending the environment. *)
Lemma post_app econf (q q0 : eprogram) pr pr0 u :
  enable_unsafe econf = no_unsafe_passes ->
  q.2 = EAst.tApp q0.2 u -> extends q0.1 q.1 -> bblock q0.1 u ->
  (Transform.transform (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) q pr).2 =
    EAst.tApp (Transform.transform (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) q0 pr0).2
      (EImplementBox.implement_box
        (unbox_fo (Transform.transform (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) q0 pr0).1 u)) /\
  extends (Transform.transform (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) q0 pr0).1
    (Transform.transform (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) q pr).1.
Proof.
  destruct econf as [unsafe ? ? ? ? ?]. move=> hunsafe. cbn in hunsafe. subst unsafe.
  move: pr pr0. rewrite /certirocq_post_metarocq_pipeline => pr pr0.
  destruct q as [Σ t], q0 as [Σ0 t0]; cbn [fst snd] => heq hext hu; subst t.
  move: pr pr0.
  cbn [Transform.transform Transform.compose Transform.run Transform.time fst snd Transform.pre
       RebuildWfEnv.rebuild_wf_env_transform
       ImplementBox.implement_box_transformation ImplementLazyForce.implement_lazy_force_transformation
       ConstsToValues.consts_to_values_transformation
       ETransform.optional_self_transform
       Optimizations.optimize_transforms certirocq_optimizations Optimizations.no_optimizations
       Optimizations.specialize_instances Optimizations.common_subexpressions
       Optimizations.lambdabox_simplifications Optimizations.lift_constants
       Optimizations.implement_boxes Optimizations.implement_lazy_force
       ELboxOpts.no_lbox_opts ELboxOpts.lbox_iota ELboxOpts.lbox_case_id ELboxOpts.any_lbox_opts
       ELboxOpts.without_case_id ELboxOpts.lbox_fix_eta ELboxOpts.lbox_case_fun
       ELboxOpts.lbox_let_fun orb
       Erasure.no_unsafe_passes Erasure.make_unsafe_passes
       Erasure.inductives_extraction Erasure.betared Erasure.enable_unsafe
       Unboxing.unbox_transformation EImplementBox.implement_box_program
       EImplementLazyForce.implement_lazy_force_program
       EConstantsToValues.consts_to_values_program EUnboxing.unbox_program].
  move=> pr pr0.
  set efl := CoInductiveToInductive.efl_coind_to_ind _ in pr pr0 *.
  have w := @EConstantsToValues.wf_consts_to_values efl _ eq_refl
    (@EUnboxing.wf_unboxing efl final_wcbv_flags (RebuildWfEnv.rebuild_wf_env _ (proj1 pr)) eq_refl (proj1 pr)).
  have w0 := @EConstantsToValues.wf_consts_to_values efl _ eq_refl
    (@EUnboxing.wf_unboxing efl final_wcbv_flags (RebuildWfEnv.rebuild_wf_env _ (proj1 pr0)) eq_refl (proj1 pr0)).
  move: w w0. have [[hwf hwft] _] := pr. have [[hwf0 hwft0] _] := pr0.
  cbn [RebuildWfEnv.rebuild_wf_env fst snd EUnboxing.unbox_program
       EConstantsToValues.consts_to_values_program].
  set Σm := EEnvMap.GlobalContextMap.make Σ _. set Σm0 := EEnvMap.GlobalContextMap.make Σ0 _.
  move=> [wfc _] [wfc0 wft0].
  have hextu := EUnboxing.unbox_extends efl final_wcbv_flags Σm0 Σm hwf0 hwf hext.
  have hextc := EConstantsToValues.consts_to_values_extends _ _ hextu.
  have hfob := unbox_fo_bblock _ Σ _ hu.
  have hlf a b : EImplementLazyForce.implement_lazy_force (EAst.tApp a b) =
    EAst.tApp (EImplementLazyForce.implement_lazy_force a) (EImplementLazyForce.implement_lazy_force b)
    by simp implement_lazy_force.
  have hbx a b : EImplementBox.implement_box (EAst.tApp a b) =
    EAst.tApp (EImplementBox.implement_box a) (EImplementBox.implement_box b)
    by simp implement_box.
  have hub a b : EUnboxing.unbox Σm (EAst.tApp a b) =
    EAst.tApp (EUnboxing.unbox Σm a) (EUnboxing.unbox Σm b) by simp unbox.
  split.
  - rewrite hub (EUnboxing.unbox_extends_eq efl final_wcbv_flags Σm0 Σm 0 t0 hwf0 hwf hwft0 hext).
    rewrite (unbox_bblock _ _ _ hu) /=.
    rewrite (consts_to_values_bblock _ _ hfob).
    rewrite hlf hbx (implement_lazy_force_bblock _ _ hfob).
    do 2 f_equal. rewrite (unbox_fo_extends_bblock _ _ _ hext hu).
    apply: (unbox_fo_ext_bblock _ _ Σ0) => // ind c.
    rewrite /EImplementBox.implement_box_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementBox.implement_box_decl); [|by case].
    rewrite /EImplementLazyForce.implement_lazy_force_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementLazyForce.implement_lazy_force_decl); [|by case].
    rewrite ErasureFirstorder.is_unboxable_ctor_consts_to_values.
    rewrite /EUnboxing.unbox_env (ErasureFirstorder.is_unboxable_ctor_map (EUnboxing.unbox_decl _)); [|by case].
    reflexivity.
  - rewrite /EImplementBox.implement_box_env /EImplementLazyForce.implement_lazy_force_env.
    apply: extends_map_snd. apply: extends_map_snd.
    exact: hextc.
Qed.


Definition ind_of (d : global_decl) : option mutual_inductive_body :=
  match d with InductiveDecl m => Some m | _ => None end.

Lemma lcpa_map_snd f Σ i n : (forall d, ind_of (f d) = ind_of d) ->
  lookup_constructor_pars_args (map (on_snd f) Σ) i n = lookup_constructor_pars_args Σ i n.
Proof.
  move=> hf. rewrite /lookup_constructor_pars_args /lookup_constructor /lookup_inductive
    /lookup_minductive ECoInductiveToInductive.lookup_env_map_snd.
  case: (lookup_env Σ _) => [d|] //=. move: (hf d). by case: (f d); case: d => //= ? ? [->].
Qed.

Lemma fob_ext Σ1 Σ2 t :
  (forall i n, lookup_constructor_pars_args Σ1 i n = lookup_constructor_pars_args Σ2 i n) ->
  EFirstorder.firstorder_evalue_block Σ1 t -> EFirstorder.firstorder_evalue_block Σ2 t.
Proof.
  move=> h. apply: EFirstorder.firstorder_evalue_block_elim => i n args hl _ hP.
  constructor => //. by rewrite -h.
Qed.

Lemma bblock_ext Σ1 Σ2 t :
  (forall i n, lookup_constructor_pars_args Σ1 i n = lookup_constructor_pars_args Σ2 i n) ->
  bblock Σ1 t -> bblock Σ2 t.
Proof.
  move=> h. move: t. apply: (bblock_elim Σ1 (bblock Σ2)); first constructor.
  move=> i n args hl _ hP. constructor => //. by rewrite -h.
Qed.

Lemma bblock_wellformed {efl : EEnvFlags} Σ k t :
  has_tConstruct -> cstr_as_blocks -> has_tFix -> has_tLambda -> has_tRel -> bblock Σ t ->
  wellformed Σ k (EImplementBox.implement_box t).
Proof.
  move=> hc hb hf hl hr. move: t.
  apply: (bblock_elim Σ (fun t => wellformed Σ k (EImplementBox.implement_box t))).
  - rewrite implement_box_box /= hf /=. apply/wf_fix_inv. split => //=.
    rewrite andb_true_r /test_def /= hl hr /=. apply/Nat.ltb_spec0. lia.
  - move=> i n args hl' _ hP. rewrite implement_box_con /= hc hb hl' (fo_block_lookup _ _ _ _ hl') /=.
    rewrite length_map eqb_refl /=.
    apply/forallb_forall => x /in_map_iff [y [<- hy]]. by move/Forall_forall: hP; apply.
Qed.

(** The post-MetaRocq passes do not change the inductive declarations. *)
Lemma post_lcpa econf (q : eprogram) pr i n :
  enable_unsafe econf = no_unsafe_passes ->
  lookup_constructor_pars_args (Transform.transform (certirocq_post_metarocq_pipeline econf Optimizations.no_optimizations) q pr).1 i n =
  lookup_constructor_pars_args q.1 i n.
Proof.
  destruct econf as [unsafe ? ? ? ? ?]. move=> hunsafe. cbn in hunsafe. subst unsafe.
  move: pr. rewrite /certirocq_post_metarocq_pipeline => pr.
  cbn [Transform.transform Transform.compose Transform.run Transform.time fst snd
       RebuildWfEnv.rebuild_wf_env_transform
       ImplementBox.implement_box_transformation ImplementLazyForce.implement_lazy_force_transformation
       ConstsToValues.consts_to_values_transformation
       ETransform.optional_self_transform
       Optimizations.optimize_transforms certirocq_optimizations Optimizations.no_optimizations
       Optimizations.specialize_instances Optimizations.common_subexpressions
       Optimizations.lambdabox_simplifications Optimizations.lift_constants
       Optimizations.implement_boxes Optimizations.implement_lazy_force
       ELboxOpts.no_lbox_opts ELboxOpts.lbox_iota ELboxOpts.lbox_case_id ELboxOpts.any_lbox_opts
       ELboxOpts.without_case_id ELboxOpts.lbox_fix_eta ELboxOpts.lbox_case_fun
       ELboxOpts.lbox_let_fun orb
       Erasure.no_unsafe_passes Erasure.make_unsafe_passes
       Erasure.inductives_extraction Erasure.betared Erasure.enable_unsafe
       Unboxing.unbox_transformation EImplementBox.implement_box_program
       EImplementLazyForce.implement_lazy_force_program
       EConstantsToValues.consts_to_values_program EUnboxing.unbox_program].
  rewrite /EImplementBox.implement_box_env lcpa_map_snd; [|by case].
  rewrite /EImplementLazyForce.implement_lazy_force_env lcpa_map_snd; [|by case].
  rewrite /EConstantsToValues.consts_to_values_env /EConstantsToValues.consts_to_values_decl.
  rewrite lcpa_map_snd; [|by case].
  rewrite /EUnboxing.unbox_env lcpa_map_snd; [|by case => // -[]].
  reflexivity.
Qed.

(** Generic in the guard implementation (no [fake_guard_impl_properties]) *)
Section GuardApp.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
#[local] Remove Hints fake_guard_impl : typeclass_instances.

Notation VLE econf := (@verified_lbox_eta_erasure_pipeline guard econf).
Notation PX X := (TemplateToPCUIC.trans_template_program X).

(** Step A: without inductive mapping, MetaRocq's mapping pipeline is the λbox-eta pipeline on
    the PCUIC translation. *)
Lemma mapping_to_lbox econf (l : list (Kernames.inductive * (bytestring.string * list nat))) X pr :
  l = [] ->
  exists pr', Transform.transform (@Erasure.erasure_pipeline_mapping guard econf) (l, X) pr =
    Transform.transform (VLE econf) (PX X) pr'.
Proof.
  move=> hl. subst l. rewrite /Erasure.erasure_pipeline_mapping.
  cbn [Transform.transform Transform.compose]. unfold Transform.run, Transform.time.
  cbn [Transform.transform untyped_pre_erasure_pipeline_mapping template_to_pcuic_noeta_mapping
    PCUICTransform.template_to_pcuic_transform_noeta fst snd].
  match goal with |- context [Transform.transform _ _ ?h] => have h' := proj2 h end.
  exists h'. apply verified_lbox_eta_erasure_pipeline_mapping_transform_g.
Qed.

Lemma trans_app (X : Ast.Env.program) a :
  PX (X.1, Ast.tApp X.2 [a]) = ((PX X).1, PCUICAst.tApp (PX X).2 (PX (X.1, a)).2).
Proof.
  rewrite /TemplateToPCUIC.trans_template_program. cbn [fst snd TemplateToPCUIC.trans].
  reflexivity.
Qed.

(** The usual case: the program is a constant, which is trivially eta-expanded. *)
Lemma const_expanded (X : Ast.Env.program) kn u :
  X.2 = Ast.tConst kn u ->
  PCUICEtaExpand.expanded (PCUICProgram.global_env_ext_map_global_env_ext (PX X).1).1 [] (PX X).2.
Proof.
  move=> h. rewrite /TemplateToPCUIC.trans_template_program /= h /=.
  apply PCUICEtaExpand.expanded_tConst.
Qed.

(** [ErasureFirstorderGen.erasure_pipeline_mapping_firstorder_gen_erel] for an evaluation in
    the PCUIC translation *)
Lemma erasure_pipeline_mapping_fo_gen_erel_pcuic econf (p : Ast.Env.program) pr w :
  ∥ PCUICWcbvEval.eval (pcuic_env p) (pcuic_term p p.2) w ∥ ->
  PCUICFirstorderGen.firstorder_value_gen (pcuic_env p) w ->
  let P := Transform.run (Erasure.erasure_pipeline_mapping econf) ([], p) pr in
  exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) P.1 P.2 v' ∥ /\
    ErasureFirstorderGen.fo_erel_block ErasureFirstorderGen.fo_ctrue
      (ErasureFirstorderGen.compile_value_gen (pcuic_env p) w []) v'.
Proof.
  intros hev fov.
  have hpost := Transform.correctness Erasure.untyped_pre_erasure_pipeline_mapping ([], p) pr.
  destruct hpost as [_ [[[wfΣ1 _]] _]].
  exact (verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen_erel_g _
    wfΣ1 _ _ hev fov econf _).
Qed.

(** ** The erased function applied to an erased first-order input *)

Section ErasureAppFO.
  Context (o : Options) (p : Ast.Env.program) (a : Ast.term).

  (** [p.2] applied to the first-order input [a] *)
  Definition app_fo : Ast.Env.program := (p.1, Ast.tApp p.2 [a]).

  Context (Hwt_p : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥).
  (* keep [cbn] from running the erasure pipeline *)
  #[local] Arguments erased_wt : simpl never.

  Notation Σ' := (erased_wt o p Hwt_p).1.
  Notation g' := (erased_wt o p Hwt_p).2.

  (** The tree of [a] (proof fields become [tBox]) and its erasure *)
  Definition tree_in : EAst.term :=
    ErasureFirstorderGen.compile_value_gen (pcuic_env p) (pcuic_term p a) [].
  Definition a' : EAst.term := EImplementBox.implement_box (unbox_fo Σ' tree_in).
  (** Output trees: proof fields become [tBox] *)
  Definition tree_out (v : Ast.term) : EAst.term :=
    ErasureFirstorderGen.compile_value_gen (pcuic_env p) (pcuic_term p v) [].
  (** Output trees of PCUIC values *)
  Definition tree_outp (w : PCUICAst.term) : EAst.term :=
    ErasureFirstorderGen.compile_value_gen (pcuic_env p) w [].
  (** Evaluation of [app_fo] in the PCUIC translation *)
  Definition eval_app_fo_pcuic (w : PCUICAst.term) : Prop :=
    ∥ PCUICWcbvEval.eval (pcuic_env p) (pcuic_term p (Ast.tApp p.2 [a])) w ∥.

  Context (T_in T_out : Ast.term).
  Notation k_in := (root_key (pcuic_env p) (pcuic_term p T_in)).
  Notation k_out := (root_key (pcuic_env p) (pcuic_term p T_out)).
  (** Assumptions of [CertiRocq_pipeline_firstorder] for [app_fo] *)
  Context
    (Hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags app_fo ∥)
    (Htyped : enable_typed_erasure (erasure_config o) = false)
    (Hunsafe : enable_unsafe (erasure_config o) = Erasure.no_unsafe_passes)
    (Himap : Pipeline_utils.inductives_mapping o = [])
    (Hax : ErasureFirstorder.axiom_free p.1)
    (Hty : ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) []
              (Ast.tApp p.2 [a]) T_out ∥)
    (Hfo : root_ok (pcuic_env p) (pcuic_term p T_out)).
  (** [a] is a well-typed first-order value *)
  Context
    (Hwt_in : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, a) ∥)
    (Hty_in : ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) []
                 a T_in ∥)
    (Hfo_in : root_ok (pcuic_env p) (pcuic_term p T_in))
    (Hval_in : TemplateProgram.eval_template_program (p.1, a) a).
  (** A sub-table [sig] containing the input and output types, declared in [Σ']. *)
  Context (sig : fo_sig)
    (Hsig_sound : sig_sound (pcuic_env p) sig)
    (Hsig_closed : sig_closed_gen sig)
    (Hsig_in : isSome (sig_lookup sig k_in))
    (Hsig_out : isSome (sig_lookup sig k_out))
    (Hsig_decl : sig_declared Σ' sig).
  Context (Hwf : wf_eprogram (certirocq_flags env_flags) (erased_wt o p Hwt_p)).

  (** ** Sortedness of the input and output *)

  Lemma tree_in_sorted : fo_sorted_gen sig k_in tree_in.
  Proof.
    exact: (template_value_sorted_pf (p.1, a) T_in a sig Hwt_in Hty_in Hfo_in Hsig_sound Hsig_closed
      Hsig_in Hval_in).
  Qed.

  Lemma tree_in_bblock : bblock Σ' tree_in.
  Proof. exact: sorted_gen_bblock Hsig_decl tree_in_sorted. Qed.

  Lemma a'_wellformed : @wellformed (certirocq_flags env_flags) Σ' 0 a'.
  Proof. exact: bblock_wellformed (unbox_fo_bblock _ _ _ tree_in_bblock). Qed.

  Lemma tree_outp_sorted w : eval_app_fo_pcuic w -> fo_sorted_gen sig k_out (tree_outp w).
  Proof. exact: (pcuic_value_sorted_pf app_fo T_out w sig Hwt Hty Hfo Hsig_sound Hsig_closed Hsig_out). Qed.

  Lemma eval_app_fo_pcuic_template v :
    TemplateProgram.eval_template_program app_fo v -> eval_app_fo_pcuic (pcuic_term p v).
  Proof. exact: template_eval_pcuic app_fo T_out v Hwt Hty. Qed.

  Lemma tree_out_sorted v :
    TemplateProgram.eval_template_program app_fo v -> fo_sorted_gen sig k_out (tree_out v).
  Proof. move=> hev. exact: tree_outp_sorted (eval_app_fo_pcuic_template v hev). Qed.

  (** The erasure of [app_fo]: the erased function applied to the erased input, in an extension
      of [Σ'] (proved below from [mapping_app] and the post-pass hypotheses). *)
  Definition erased_program_app_fo_statement : Prop :=
    (erased_wt o app_fo Hwt).2 = EAst.tApp g' a' /\ extends Σ' (erased_wt o app_fo Hwt).1.

  Notation M := (@Erasure.erasure_pipeline_mapping guard (erasure_config o)).
  Notation imap := (Pipeline_utils.inductives_mapping o).

  Lemma erased_program_split X
    (hX : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags X ∥) :
    exists prM prE, erased_wt o X hX =
      Transform.transform (certirocq_post_metarocq_pipeline (erasure_config o) Optimizations.no_optimizations)
        (Transform.transform M (imap, X) prM) prE.
  Proof.
    have pr := @certirocq_untyped_pipeline_pre guard (erasure_config o) Optimizations.no_optimizations [] X
      (wf_template_inductives_mapping_nil _) hX.
    rewrite (erased_wt_run _ _ _ pr). move: pr.
    rewrite /certirocq_untyped_pipeline Himap => pr.
    cbn [Transform.transform Transform.compose]. by do 2 eexists.
  Qed.

  Section FromApp.
  Hypothesis erased_program_app_fo : erased_program_app_fo_statement.

  (** λbox evaluation of the erased function on the erased input, to a value that agrees with
      the unboxed output tree of a PCUIC value [w] of [app_fo] outside of erased fields *)
  Theorem erased_app_fo_evalp w :
    eval_app_fo_pcuic w ->
    exists w', ∥ @EWcbvEval.eval final_wcbv_flags Σ' (EAst.tApp g' a') w' ∥ /\
      fo_erel_block fo_ctrue (unbox_fo Σ' (tree_outp w)) w'.
  Proof.
    move=> hev.
    have hfov := pcuic_value_fo_gen app_fo T_out w Hwt Hty Hfo hev.
    have [prM [prE e]] := erased_program_split app_fo Hwt.
    move: prM prE e. rewrite Himap => prM prE e.
    have [vM [hevM hrel]] :=
      erasure_pipeline_mapping_fo_gen_erel_pcuic (erasure_config o) app_fo prM w hev hfov.
    destruct (Transform.preservation (certirocq_post_metarocq_pipeline (erasure_config o) Optimizations.no_optimizations) _ _ prE hevM)
      as (v_er & hev_er & hobs).
    have hrel' := post_pipeline_erel _ _ _ _ _ _ _ _ Hunsafe hrel hobs. rewrite -e in hrel'.
    destruct erased_program_app_fo as [heq hext].
    exists v_er. split; last first.
    { by rewrite -(unbox_fo_extends_sorted _ _ _ _ _ hext Hsig_decl (tree_outp_sorted w hev)). }
    destruct hev_er as [hev_er]. rewrite -e heq in hev_er.
    constructor.
    apply: (@eval_strengthen (certirocq_flags env_flags) _ _ _ _ _ _ _ _ (proj1 Hwf) hext _ hev_er) => //.
    cbn. by rewrite (proj2 Hwf) a'_wellformed.
  Qed.

  (** Template-level version *)
  Theorem erased_app_fo_eval v :
    eval_template_program_mapping (Pipeline_utils.inductives_mapping o, app_fo) v ->
    exists w, ∥ @EWcbvEval.eval final_wcbv_flags Σ' (EAst.tApp g' a') w ∥ /\
      fo_erel_block fo_ctrue (unbox_fo Σ' (tree_out v)) w.
  Proof. move=> hev. exact: erased_app_fo_evalp (eval_app_fo_pcuic_template v hev). Qed.
  End FromApp.
  (** ** From the MetaRocq pipeline to [erased_program_app_fo_statement] *)


  Section FromMapping.
  (** MetaRocq's (mapping) pipeline maps [app_fo] to its output on [p] applied to [tree_in]. *)
  Hypothesis mapping_app : forall prA prP,
    (Transform.transform M (imap, app_fo) prA).2 =
      EAst.tApp (Transform.transform M (imap, p) prP).2 tree_in /\
    extends (Transform.transform M (imap, p) prP).1 (Transform.transform M (imap, app_fo) prA).1.


  Theorem erased_program_app_fo_proof : erased_program_app_fo_statement.
  Proof.
    rewrite /erased_program_app_fo_statement /a'.
    have [prA [prA' ->]] := erased_program_split app_fo Hwt.
    have := Hsig_decl. have := Hwf.
    have [prP [prP' ->]] := erased_program_split p Hwt_p.
    move=> _ hdecl.
    have [heq hext] := mapping_app prA prP.
    have hfob : bblock (Transform.transform M (imap, p) prP).1 tree_in.
    { refine (bblock_ext _ _ _ (fun i n => _) (sorted_gen_bblock _ _ _ _ hdecl tree_in_sorted)).
      exact: post_lcpa Hunsafe. }
    exact: post_app Hunsafe heq hext hfob.
  Qed.
  End FromMapping.

  Section FromLboxEta.
  (** Steps B-D. [Δ] and the PCUIC translations of [p.2] and [a] *)
  Notation Δ := (PX p).1.
  Notation tP := (PX p).2.
  Notation tA := (PX (p.1, a)).2.
  (** Non-erasability of the (let-expanded) application: its type is a first-order inductive;
      needed by [lbox_eta_erasure_pipeline_extends_app_gen]. *)
  Lemma app_not_erasable :
    ~ ∥ Extract.isErasable (PCUICProgram.global_env_ext_map_global_env_ext
        (PCUICExpandLets.expand_lets_program (Δ, PCUICAst.tApp tP tA)).1) []
        (PCUICExpandLets.trans (PCUICAst.tApp tP tA)) ∥.
  Proof.
    have [_ hfo1] := template_root_fo_type_inst app_fo T_out Hwt Hty Hfo.
    move: Hwt Hty => [[wfp _]] [hty].
    have wfp1 := wfp.1.
    set Σ1 := TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1).
    have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfp.
    have hty0 := TemplateToPCUICCorrectness.template_to_pcuic_typing
      (Σ := Ast.Env.empty_ext p.1) [] _ _ wfp1 hty.
    have hax1 := ErasureFirstorder.trans_axiom_free p.1 Hax.
    exact (expand_lets_not_erasable_firstorder_gen Σ1 wfΣ1 hax1 _ _
      (@PCUICSN.normalization _ _ _) hty0 hfo1).
  Qed.
  (** Eta-expandedness of the function; not implied by typing, see [const_expanded]. *)
  Hypothesis fun_expanded :
    PCUICEtaExpand.expanded (PCUICProgram.global_env_ext_map_global_env_ext Δ).1 [] tP.
  (** Step D, syntactically: the λbox-eta pipeline maps the first-order value [a] to its
      [compile_value_gen] tree, proof fields to [tBox]. *)
  Lemma lbox_input pr :
    (Transform.transform (VLE (erasure_config o)) (Δ, tA) pr).2 = tree_in.
  Proof.
    have hfov := template_value_fo_gen (p.1, a) T_in a Hwt_in Hty_in Hfo_in Hval_in.
    have hpv := template_value_pval (p.1, a) T_in a sig Hwt_in Hty_in Hfo_in Hsig_sound Hsig_closed
      Hsig_in Hval_in.
    move: Hwt_in => [[wfp _]].
    have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfp.
    rewrite (erasure_fo_exact.lbox_eta_firstorder_gen_value_exact (erasure_config o) _ wfΣ1 _ hfov hpv pr).
    by apply ErasureFirstorderGen.compile_value_gen_ext.
  Qed.

  Theorem mapping_app_proof : forall prA prP,
    (Transform.transform M (imap, app_fo) prA).2 =
      EAst.tApp (Transform.transform M (imap, p) prP).2 tree_in /\
    extends (Transform.transform M (imap, p) prP).1 (Transform.transform M (imap, app_fo) prA).1.
  Proof.
    move=> prA prP.
    have [qA ->] := mapping_to_lbox _ imap app_fo prA Himap.
    have [qP ->] := mapping_to_lbox _ imap p prP Himap.
    move: qA. rewrite /app_fo trans_app => qA.
    have [pre' [pre'' [[hext _] heq]]] :=
      lbox_eta_erasure_pipeline_extends_app_gen_g Δ tP tA qA (erasure_config o)
        app_not_erasable fun_expanded.
    have e : pre' = qP := ProofIrrelevance.proof_irrelevance _ _ _. subst pre'.
    rewrite heq. split => //. congr EAst.tApp. exact: lbox_input.
  Qed.
  (** Only [fun_expanded] remains. *)
  Theorem erased_app_fo_main v :
    eval_template_program_mapping (imap, app_fo) v ->
    erased_program_app_fo_statement /\
    exists w, ∥ @EWcbvEval.eval final_wcbv_flags Σ' (EAst.tApp g' a') w ∥ /\
      fo_erel_block fo_ctrue (unbox_fo Σ' (tree_out v)) w.
  Proof.
    move=> hev. have happ := erased_program_app_fo_proof mapping_app_proof.
    split => //. exact: erased_app_fo_eval happ v hev.
  Qed.
  End FromLboxEta.
End ErasureAppFO.
End GuardApp.
