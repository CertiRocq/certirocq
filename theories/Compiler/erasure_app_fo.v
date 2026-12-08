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
From MetaRocq.Erasure.Optimizations Require ESpecRel EBetaCorrect.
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

(** β-reduction relates values by [ESpecRel.Gv], which keeps the constructors *)
Lemma fo_erel_block_Gv Σ Σ' C s w w' :
  fo_erel_block C s w -> ESpecRel.Gv Σ Σ' w w' -> fo_erel_block C s w'.
Proof.
  move=> h. move: s w h w'.
  apply: (fo_erel_block_elim C (fun s w => forall w', ESpecRel.Gv Σ Σ' w w' -> fo_erel_block C s w'))
    => [w w' _|i n sargs args hC _ hP w' hv]; first by constructor.
  inversion hv; subst. constructor => //.
  match goal with H : Forall2 (ESpecRel.Gv Σ Σ') args ?a |- _ => rename H into hargs end.
  clear -hP hargs. elim: hP args' hargs => [|x y l l' hxy _ IH] args' hargs;
    inversion hargs; subst; constructor; auto.
Qed.

Lemma betared_env_map Σ : EBeta.betared_env Σ = map (on_snd EBeta.betared_in_decl) Σ.
Proof. rewrite /EBeta.betared_env. apply: map_ext => -[]. reflexivity. Qed.

(** Without optimisations, the block of the λ□ optimisations keeps the value *)
Lemma no_optimizations_obseq p pr p' v v' :
  Transform.obseq (Optimizations.optimize_transforms (certirocq_optimizations no_lbox_optimizations))
    p pr p' v v' -> v' = v.
Proof.
  rewrite /Optimizations.optimize_transforms. cbv zeta. intros obs.
  repeat (apply ErasureFirstorder.obseq_compose_inv in obs as (? & obs & ?)).
  cbn [Transform.obseq ETransform.optional_self_transform certirocq_optimizations
       no_lbox_optimizations metarocq_optimizations Optimizations.no_optimizations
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
  inductives_extraction (enable_unsafe econf) = false ->
  fo_erel_block C s v ->
  Transform.obseq (certirocq_post_metarocq_pipeline econf no_lbox_optimizations) p pr p' v v' ->
  fo_erel_block C (unbox_fo (Transform.transform (certirocq_post_metarocq_pipeline econf no_lbox_optimizations) p pr).1 s) v'.
Proof.
  destruct econf as [[? extr ?] ? ? ? ? ?]. intros hunsafe hrel. cbn in hunsafe. subst extr.
  unfold certirocq_post_metarocq_pipeline in pr |- *.
  intros obs.
  repeat (apply ErasureFirstorder.obseq_compose_inv in obs as (? & obs & ?)).
  match goal with H : Transform.obseq (Optimizations.optimize_transforms _) _ _ _ _ _ |- _ =>
    apply no_optimizations_obseq in H end.
  cbn [Transform.obseq RebuildWfEnv.rebuild_wf_env_transform
       CoInductiveToInductive.coinductive_to_inductive_transformation Unboxing.unbox_transformation
       no_lbox_optimizations inline_recursors
       ETransform.optional_self_transform ConstsToValues.consts_to_values_transformation
       ImplementLazyForce.implement_lazy_force_transformation
       ImplementBox.implement_box_transformation EBetaCorrect.betared_transformation
       EBetaCorrect.betared_rel Erasure.no_unsafe_passes Erasure.make_unsafe_passes
       Erasure.inductives_extraction Erasure.betared Erasure.enable_unsafe] in *.
  subst.
  (* The two β-reductions relate the values by [Gv] *)
  repeat match goal with H : EBetaCorrect.betared_rel _ _ _ _ |- _ =>
    unfold EBetaCorrect.betared_rel in H end.
  match goal with H : ESpecRel.Gv _ _ (EUnboxing.unbox ?Σm ?w) ?w1 |- _ =>
    have hu1 := fo_erel_block_Gv _ _ _ _ _ _ (fo_erel_block_unbox Σm C s w hrel) H;
    match goal with H' : ESpecRel.Gv _ _ w1 _ |- _ =>
      have hu := fo_erel_block_Gv _ _ _ _ _ _ hu1 H' end end.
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
         EConstantsToValues.consts_to_values_program EUnboxing.unbox_program
         EBetaCorrect.betared_transformation EBeta.betared_program].
    rewrite /EImplementBox.implement_box_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementBox.implement_box_decl); [|by case].
    rewrite /EImplementLazyForce.implement_lazy_force_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementLazyForce.implement_lazy_force_decl); [|by case].
    rewrite ErasureFirstorder.is_unboxable_ctor_consts_to_values.
    rewrite /EBeta.betared_program /= !betared_env_map
      !(ErasureFirstorder.is_unboxable_ctor_map EBeta.betared_in_decl); [|by case..].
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

(** The post-MetaRocq passes on an application [q0.2 u] of a function to a first-order tree
    [u] with erased leaves: the transformed function applied to the unboxed tree evaluates to a
    value related to the tree [s] that the value of [q] is related to. The β-reductions may
    reduce the application in the transformed program, so this goes through their simulation
    [ESpecRel.G_simulation], not through the transformed program. *)
Lemma post_app_eval econf (q q0 : eprogram) pr pr0 u C s v :
  inductives_extraction (enable_unsafe econf) = false ->
  q.2 = EAst.tApp q0.2 u -> extends q0.1 q.1 -> bblock q0.1 u ->
  eval_eprogram final_wcbv_flags q v -> fo_erel_block C s v ->
  let P := certirocq_post_metarocq_pipeline econf no_lbox_optimizations in
  extends (Transform.transform P q0 pr0).1 (Transform.transform P q pr).1 /\
  exists v', ∥ @EWcbvEval.eval final_wcbv_flags (Transform.transform P q pr).1
      (EAst.tApp (Transform.transform P q0 pr0).2
        (EImplementBox.implement_box (unbox_fo (Transform.transform P q0 pr0).1 u))) v' ∥ /\
    fo_erel_block C (unbox_fo (Transform.transform P q pr).1 s) v'.
Proof.
  destruct econf as [[? extr ?] ? ? ? ? ?]. move=> hunsafe. cbn in hunsafe. subst extr.
  move=> heq hext hu ev hrel P.
  move: pr pr0 heq hext hu ev. case: q => Σ t. case: q0 => Σ0 t0.
  cbn [fst snd] => pr pr0 heq hext hu ev. subst t.
  pose efl' := CoInductiveToInductive.efl_coind_to_ind (EConstructorsAsBlocks.switch_cstr_as_blocks
    (EInlineProjections.disable_projections_env_flag (ERemoveParams.switch_no_params all_env_flags))).
  pose F := fun p : eprogram_env => EImplementBox.implement_box_program (EImplementLazyForce.implement_lazy_force_program
      (EConstantsToValues.consts_to_values_program (EBeta.betared_program (EBeta.betared_program
        (EUnboxing.unbox_program p))))).
  (* The pipeline, without unfolding it in the goal *)
  have hP : forall Σ1 t1 (pr1 : Transform.pre P (Σ1, t1)), exists h : wf_eprogram efl' (Σ1, t1),
    Transform.transform P (Σ1, t1) pr1 = F (RebuildWfEnv.rebuild_wf_env (Σ1, t1) h).
  { move=> Σ1 t1 pr1. exists (proj1 pr1). reflexivity. }
  have [h hq] := hP _ _ pr. have [h0 hq0] := hP _ _ pr0. rewrite hq hq0.
  clear hq hq0 hP pr pr0 P.
  have [[hwf hwft] _] := (conj h I). have [[hwf0 hwft0] _] := (conj h0 I).
  cbn [RebuildWfEnv.rebuild_wf_env].
  rewrite /RebuildWfEnv.rebuild_wf_env /F.
  cbn [fst snd EUnboxing.unbox_program EBeta.betared_program EConstantsToValues.consts_to_values_program
    EImplementLazyForce.implement_lazy_force_program EImplementBox.implement_box_program] in *.
  set Σm := EEnvMap.GlobalContextMap.make Σ _. set Σm0 := EEnvMap.GlobalContextMap.make Σ0 _.
  have hextu := EUnboxing.unbox_extends efl' final_wcbv_flags Σm0 Σm hwf0 hwf hext.
  split.
  { rewrite /EImplementBox.implement_box_env /EImplementLazyForce.implement_lazy_force_env.
    apply: extends_map_snd. apply: extends_map_snd. apply: EConstantsToValues.consts_to_values_extends.
    apply: EBetaCorrect.extends_betared_env. apply: EBetaCorrect.extends_betared_env. exact: hextu. }
  (* Unboxing *)
  have hevA := EUnboxing.unbox_pres efl' final_wcbv_flags (Σm, tApp t0 u) v eq_refl eq_refl eq_refl eq_refl eq_refl h ev.
  have hwfA := EUnboxing.wf_unboxing efl' final_wcbv_flags (Σm, tApp t0 u) eq_refl h.
  move: hevA hwfA. cbn [EUnboxing.unbox_program fst snd]. move=> hevA hwfA.
  have hub : EUnboxing.unbox Σm (tApp t0 u) = tApp (EUnboxing.unbox Σm t0) (EUnboxing.unbox Σm u) by simp unbox.
  move: hevA hwfA. rewrite /EUnboxing.unbox_program. cbn [fst snd]. rewrite hub => hevA hwfA.
  have huA : EUnboxing.unbox Σm u = unbox_fo Σ u := unbox_bblock Σm Σ0 u hu.
  have htA : EUnboxing.unbox Σm t0 = EUnboxing.unbox Σm0 t0 :=
    EUnboxing.unbox_extends_eq efl' final_wcbv_flags Σm0 Σm 0 t0 hwf0 hwf hwft0 hext.
  rewrite -htA.
  set ΣA := EUnboxing.unbox_env Σm in hevA hwfA *. set tA := EUnboxing.unbox Σm t0 in hevA hwfA *.
  set uA := EUnboxing.unbox Σm u in hevA hwfA huA *.
  (* The β-reductions, twice: they fix the tree [uA], and are simulated by [ESpecRel.G] *)
  have hbr : forall Σw t, bblock Σw t -> EBeta.betared t = t.
  { move=> Σw. apply: (bblock_elim Σw (fun t => EBeta.betared t = t)) => // i n args _ _ hP.
    rewrite /EBeta.betared /=. f_equal. elim: hP => //= x l hx _ IH. rewrite /EBeta.betared in hx.
    by rewrite hx IH. }
  have hbu : bblock Σ0 uA by rewrite huA; exact: unbox_fo_bblock _ Σ _ hu.
  have hbrA := hbr _ _ hbu.
  move: (hwfA) => [hwfΣA]. cbn [fst snd wellformed] => /andP [/andP [_ wtA] wuA].
  have hG : forall Σa Σb (t : term), wellformed (efl := efl') Σa 0 t -> ESpecRel.G Σa Σb t (EBeta.betared t).
  { move=> Σa Σb t ht. apply: EBetaCorrect.G_betared. exact: ESpecRel.wellformed_fix_ok ht. }
  have hwf1 := @EBetaCorrect.betared_program_wf efl' eq_refl _ hwfA.
  have [hc1 hc1' hind1 hcst1 hclo1 _] := @EBetaCorrect.betared_program_gstage efl' eq_refl _ hwfA.
  move: hc1 hc1' hind1 hcst1 hclo1. cbn [fst snd EBeta.betared_program] => hc1 hc1' hind1 hcst1 hclo1.
  have hG1 : ESpecRel.G ΣA (EBeta.betared_env ΣA) (tApp tA uA) (tApp (EBeta.betared tA) uA).
  { apply: ESpecRel.G_s. apply: ESpecRel.Gs_app; first exact: hG wtA.
    rewrite -{2}hbrA. exact: hG wuA. }
  move: hevA => [evA].
  have [v1 [[ev1] hv1]] := ESpecRel.G_simulation _ _ hc1 hc1' hind1 hcst1 _ _ _ hclo1 hG1 evA.
  have hbwf : forall Σa t, wf_glob (efl := efl') Σa -> wellformed (efl := efl') Σa 0 t ->
    wf_glob (efl := efl') (EBeta.betared_env Σa) /\ wellformed (efl := efl') (EBeta.betared_env Σa) 0 (EBeta.betared t).
  { move=> Σa t hg ht. have [] := @EBetaCorrect.betared_program_wf efl' eq_refl (Σa, t) (conj hg ht). by split. }
  have [hwfΣ1 wtA1] := hbwf _ _ hwfΣA wtA.
  have [_ wuA1] := hbwf _ _ hwfΣA wuA. rewrite hbrA in wuA1.
  have hwfp1 : wf_eprogram efl' (EBeta.betared_env ΣA, tApp (EBeta.betared tA) uA).
  { split; [exact: hwfΣ1|]. exact: EBetaCorrect.wf_tApp. }
  have [hc2 hc2' hind2 hcst2 hclo2 _] := @EBetaCorrect.betared_program_gstage efl' eq_refl _ hwfp1.
  move: hc2 hc2' hind2 hcst2 hclo2. cbn [fst snd EBeta.betared_program] => hc2 hc2' hind2 hcst2 hclo2.
  have hG2 : ESpecRel.G (EBeta.betared_env ΣA) (EBeta.betared_env (EBeta.betared_env ΣA))
    (tApp (EBeta.betared tA) uA) (tApp (EBeta.betared (EBeta.betared tA)) uA).
  { apply: ESpecRel.G_s. apply: ESpecRel.Gs_app; first exact: hG wtA1.
    rewrite -{2}hbrA. exact: hG wuA1. }
  have [v2 [[ev2] hv2]] := ESpecRel.G_simulation _ _ hc2 hc2' hind2 hcst2 _ _ _ hclo2 hG2 ev1.
  have [hwfΣ2 wtA2] := hbwf _ _ hwfΣ1 wtA1.
  have [_ wuA2] := hbwf _ _ hwfΣ1 wuA1. rewrite hbrA in wuA2.
  have hwfS : wf_eprogram efl' (EBeta.betared_env (EBeta.betared_env ΣA), tApp (EBeta.betared (EBeta.betared tA)) uA).
  { split; [exact: hwfΣ2|]. exact: EBetaCorrect.wf_tApp. }
  (* The constants to values, the implementation of lazy/force and of boxes: their values are
     the images of the values *)
  set pS := (_, tApp (EBeta.betared (EBeta.betared tA)) uA) in hwfS.
  pose Ct := ConstsToValues.consts_to_values_transformation efl' final_wcbv_flags eq_refl eq_refl eq_refl.
  pose Lt := ImplementLazyForce.implement_lazy_force_transformation efl' eq_refl eq_refl eq_refl eq_refl eq_refl true.
  pose Bt := ImplementBox.implement_box_transformation (EImplementLazyForce.switch_off_thunk efl')
    eq_refl eq_refl eq_refl eq_refl eq_refl true.
  have [v3 [ev3 e3]] := Transform.preservation Ct pS v2 hwfS (sq ev2).
  have hL := Transform.correctness Ct pS hwfS.
  have [v4 [ev4 e4]] := Transform.preservation Lt _ v3 hL ev3.
  have hB := Transform.correctness Lt _ hL.
  have [v5 [ev5 e5]] := Transform.preservation Bt _ v4 hB ev4.
  have {}e3 : v3 = EConstantsToValues.consts_to_values v2 := e3.
  have {}e4 : v4 = EImplementLazyForce.implement_lazy_force v3 := e4.
  have {}e5 : v5 = EImplementBox.implement_box v4 := e5.
  subst v3 v4 v5.
  exists (EImplementBox.implement_box (EImplementLazyForce.implement_lazy_force (EConstantsToValues.consts_to_values v2))).
  split.
  - move: ev5 => [ev5].
    have {}ev5 : EWcbvEval.eval (wfl := final_wcbv_flags)
      (EImplementBox.implement_box_env (EImplementLazyForce.implement_lazy_force_env
        (EConstantsToValues.consts_to_values_env (EBeta.betared_env (EBeta.betared_env ΣA)))))
      (EImplementBox.implement_box (EImplementLazyForce.implement_lazy_force
        (EConstantsToValues.consts_to_values (tApp (EBeta.betared (EBeta.betared tA)) uA))))
      (EImplementBox.implement_box (EImplementLazyForce.implement_lazy_force
        (EConstantsToValues.consts_to_values v2))) := ev5.
    constructor.
    have hlf a b : EImplementLazyForce.implement_lazy_force (EAst.tApp a b) =
      EAst.tApp (EImplementLazyForce.implement_lazy_force a) (EImplementLazyForce.implement_lazy_force b)
      by simp implement_lazy_force.
    have hbx a b : EImplementBox.implement_box (EAst.tApp a b) =
      EAst.tApp (EImplementBox.implement_box a) (EImplementBox.implement_box b)
      by simp implement_box.
    have hct a b : EConstantsToValues.consts_to_values (EAst.tApp a b) =
      EAst.tApp (EConstantsToValues.consts_to_values a) (EConstantsToValues.consts_to_values b) by [].
    rewrite hct hlf hbx in ev5.
    rewrite (consts_to_values_bblock _ _ hbu) (implement_lazy_force_bblock _ _ hbu) huA in ev5.
    rewrite (unbox_fo_extends_bblock _ _ _ hext hu) in ev5.
    move: ev5. congr (EWcbvEval.eval _ (tApp _ (EImplementBox.implement_box _)) _).
    apply: (unbox_fo_ext_bblock _ _ Σ0) => // ind c.
    rewrite /EImplementBox.implement_box_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementBox.implement_box_decl); [|by case].
    rewrite /EImplementLazyForce.implement_lazy_force_env
      (ErasureFirstorder.is_unboxable_ctor_map EImplementLazyForce.implement_lazy_force_decl); [|by case].
    rewrite ErasureFirstorder.is_unboxable_ctor_consts_to_values.
    rewrite !betared_env_map !(ErasureFirstorder.is_unboxable_ctor_map EBeta.betared_in_decl); [|by case..].
    rewrite /EUnboxing.unbox_env (ErasureFirstorder.is_unboxable_ctor_map (EUnboxing.unbox_decl _)); [|by case].
    reflexivity.
  - have hu1 := fo_erel_block_Gv _ _ _ _ _ _ (fo_erel_block_unbox Σm C s v hrel) hv1.
    have hu2 := fo_erel_block_Gv _ _ _ _ _ _ hu1 hv2.
    erewrite unbox_fo_ext_erel; last exact: hrel.
    + apply: fo_erel_block_map; first by move=> *; simp implement_box; rewrite ?map_InP_spec.
      apply: fo_erel_block_map; first by move=> *; simp implement_lazy_force; rewrite ?map_InP_spec.
      apply: fo_erel_block_map; first by move=> *; reflexivity.
      exact: hu2.
    + move=> ind c.
      rewrite /EImplementBox.implement_box_env
        (ErasureFirstorder.is_unboxable_ctor_map EImplementBox.implement_box_decl); [|by case].
      rewrite /EImplementLazyForce.implement_lazy_force_env
        (ErasureFirstorder.is_unboxable_ctor_map EImplementLazyForce.implement_lazy_force_decl); [|by case].
      rewrite ErasureFirstorder.is_unboxable_ctor_consts_to_values.
      rewrite !betared_env_map !(ErasureFirstorder.is_unboxable_ctor_map EBeta.betared_in_decl); [|by case..].
      rewrite /ΣA /EUnboxing.unbox_env (ErasureFirstorder.is_unboxable_ctor_map (EUnboxing.unbox_decl _)); [|by case].
      reflexivity.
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
  inductives_extraction (enable_unsafe econf) = false ->
  lookup_constructor_pars_args (Transform.transform (certirocq_post_metarocq_pipeline econf no_lbox_optimizations) q pr).1 i n =
  lookup_constructor_pars_args q.1 i n.
Proof.
  destruct econf as [[? extr ?] ? ? ? ? ?]. move=> hunsafe. cbn in hunsafe. subst extr.
  move: pr. rewrite /certirocq_post_metarocq_pipeline => pr.
  cbn [Transform.transform Transform.compose Transform.run Transform.time fst snd
       RebuildWfEnv.rebuild_wf_env_transform
       ImplementBox.implement_box_transformation ImplementLazyForce.implement_lazy_force_transformation
       ConstsToValues.consts_to_values_transformation
       ETransform.optional_self_transform
       Optimizations.optimize_transforms certirocq_optimizations no_lbox_optimizations
       metarocq_optimizations inline_recursors Optimizations.no_optimizations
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
       EConstantsToValues.consts_to_values_program EUnboxing.unbox_program
       EBetaCorrect.betared_transformation EBeta.betared_program].
  rewrite /EImplementBox.implement_box_env lcpa_map_snd; [|by case].
  rewrite /EImplementLazyForce.implement_lazy_force_env lcpa_map_snd; [|by case].
  rewrite /EConstantsToValues.consts_to_values_env /EConstantsToValues.consts_to_values_decl.
  rewrite lcpa_map_snd; [|by case].
  rewrite /EBeta.betared_program /= !betared_env_map lcpa_map_snd; [|by case].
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
    (Hunsafe : inductives_extraction (enable_unsafe (erasure_config o)) = false)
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

  Notation M := (@Erasure.erasure_pipeline_mapping guard (erasure_config o)).
  Notation imap := (Pipeline_utils.inductives_mapping o).

  (** The erasure of [app_fo] by MetaRocq's pipeline, when it evaluates to a value related to a
      tree [s], is simulated by the erased function applied to the erased input, in an extension
      of [Σ'] (proved below from [mapping_app] and the post-pass hypotheses). It is not
      syntactically that application: the β-reductions of the post-passes reduce it when the
      erased function is a λ-abstraction. *)
  Definition erased_program_app_fo_statement : Prop :=
    forall prM vM C s,
      eval_eprogram final_wcbv_flags (Transform.transform M (imap, app_fo) prM) vM ->
      fo_erel_block C s vM ->
      exists Σa v', extends Σ' Σa /\
        ∥ @EWcbvEval.eval final_wcbv_flags Σa (EAst.tApp g' a') v' ∥ /\
        fo_erel_block C (unbox_fo Σa s) v'.

  Lemma erased_program_split X
    (hX : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags X ∥) :
    exists prM prE, erased_wt o X hX =
      Transform.transform (certirocq_post_metarocq_pipeline (erasure_config o) no_lbox_optimizations)
        (Transform.transform M (imap, X) prM) prE.
  Proof.
    have pr := @certirocq_untyped_pipeline_pre guard (erasure_config o) no_lbox_optimizations [] X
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
    have happ := erased_program_app_fo.
    move: prM prE e happ. rewrite /erased_program_app_fo_statement Himap => prM prE e happ.
    have [vM [hevM hrel]] :=
      erasure_pipeline_mapping_fo_gen_erel_pcuic (erasure_config o) app_fo prM w hev hfov.
    have [Σa [v_er [hext [[hev_er] hrel']]]] := happ prM vM _ _ hevM hrel.
    exists v_er. split; last first.
    { by rewrite -(unbox_fo_extends_sorted _ _ _ _ _ hext Hsig_decl (tree_outp_sorted w hev)). }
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
    move=> prA vM C s hevM hrel.
    have [prA0 [prE _]] := erased_program_split app_fo Hwt.
    have e : prA0 = prA := ProofIrrelevance.proof_irrelevance _ _ _. subst prA0.
    have := Hsig_decl. have := Hwf.
    have [prP [prP' ->]] := erased_program_split p Hwt_p.
    move=> _ hdecl.
    have [heq hext] := mapping_app prA prP.
    have hfob : bblock (Transform.transform M (imap, p) prP).1 tree_in.
    { refine (bblock_ext _ _ _ (fun i n => _) (sorted_gen_bblock _ _ _ _ hdecl tree_in_sorted)).
      exact: post_lcpa Hunsafe. }
    have [hext' [v' [hev' hrel']]] := post_app_eval _ _ _ prE prP' _ _ _ _ Hunsafe heq hext hfob hevM hrel.
    by exists (Transform.transform (certirocq_post_metarocq_pipeline (erasure_config o)
      no_lbox_optimizations) _ prE).1, v'.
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
