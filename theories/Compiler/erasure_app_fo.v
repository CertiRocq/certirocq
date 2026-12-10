(** * Erasure of a function applied to a closed first-order value *)

From Stdlib Require Import ssreflect ssrbool List NArith ProofIrrelevance Lia.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Transform.
From MetaRocq.Template Require Ast WcbvEval Typing TemplateProgram.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram EGlobalEnv.
From Equations Require Import Equations.
From MetaRocq.Erasure Require EAstUtils ELiftSubst ECSubst EWcbvEval EFirstorder EInduction
  EUnboxing EConstantsToValues EImplementLazyForce EImplementBox ECoInductiveToInductive EInlining.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder ErasureFirstorderGen.
From MetaRocq.PCUIC Require PCUICFirstorderGen.
From MetaRocq.PCUIC Require PCUICAst PCUICEtaExpand.
From MetaRocq.PCUIC Require PCUICProgram.
Import PCUICProgram (global_env_ext_map_global_env_ext, global_env_ext_map_global_env_map).
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC TemplateToPCUICCorrectness
  TemplateToPCUICWcbvEval.
From MetaRocq.Template Require TypingWf.
From MetaRocq.Erasure Require Extract.
From MetaRocq.Erasure.Optimizations Require ESpecRel EBetaCorrect EOptimizationsFirstorder
  EOptimizationsShape EOptimizationsApp EInstanceSpecialize ECommonSubexpr ELboxOpts ELboxOptsWf
  ELboxOptsSimStatic ELiftConstants.
From MetaRocq.ErasurePlugin Require Import Erasure.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env anf_correct
  anf_toplevel.
From CertiRocq.Compiler Require Import erasure_guard.
From CertiRocq.Compiler Require Import metarocq_pipeline pipeline correctness pipeline_correctness
  erasure_app fo_sig fo_table fo_sorted_gen erasure_fo_syntactic recursor_inlining
  erasure_gen_mapping fo_sig_reorder.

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

(** ** Lookups in mapped environments *)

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

(** ** The λ□ optimisations on an application *)

Section AppOpts.

(** Environments with the same inductive types *)
Definition same_minds (Σ Σ' : global_context) : Prop :=
  forall kn, lookup_minductive Σ' kn = lookup_minductive Σ kn.

Lemma same_minds_refl Σ : same_minds Σ Σ.
Proof. by move=> kn. Qed.

Lemma same_minds_trans Σ Σ' Σ'' : same_minds Σ Σ' -> same_minds Σ' Σ'' -> same_minds Σ Σ''.
Proof. move=> h h' kn. by rewrite h' h. Qed.

Lemma same_minds_lcpa Σ Σ' i n : same_minds Σ Σ' ->
  lookup_constructor_pars_args Σ' i n = lookup_constructor_pars_args Σ i n.
Proof. move=> h. by rewrite /lookup_constructor_pars_args /lookup_constructor /lookup_inductive h. Qed.

Lemma same_minds_unboxable Σ Σ' ind c : same_minds Σ Σ' ->
  is_unboxable_ctor Σ' ind c = is_unboxable_ctor Σ ind c.
Proof. move=> h. case: c => [|c] //=. by rewrite /lookup_constructor /lookup_inductive h. Qed.

Lemma same_minds_map_snd (f : global_decl -> global_decl) Σ :
  (forall d, ind_of (f d) = ind_of d) -> same_minds Σ (map (on_snd f) Σ).
Proof.
  move=> hf kn. rewrite /lookup_minductive ECoInductiveToInductive.lookup_env_map_snd.
  case: (lookup_env Σ kn) => [d|] //=. move: (hf d). by case: (f d); case: d => //= ? ? [->].
Qed.

Lemma bblock_same_minds Σ Σ' t : same_minds Σ Σ' -> bblock Σ t -> bblock Σ' t.
Proof.
  move=> hs. apply: bblock_ext => i n. by rewrite (same_minds_lcpa _ _ _ _ hs).
Qed.

Lemma bblock_wf {efl : EEnvFlags} Σ k t :
  has_tBox -> has_tConstruct -> cstr_as_blocks -> bblock Σ t -> wellformed Σ k t.
Proof.
  move=> hb hc hbl. move: t. apply: (bblock_elim Σ (fun t => wellformed Σ k t)).
  - by rewrite /= hb.
  - move=> i n args hl' _ hP. rewrite /= hc hbl hl' (fo_block_lookup _ _ _ _ hl') /= eqb_refl /=.
    apply/forallb_forall => x hx. by move/Forall_forall: hP; apply.
Qed.

Lemma bblock_wf_extra Σ t : bblock Σ t -> wellformed (efl := EExtraFlags.extra_env_flags) Σ 0 t.
Proof. exact: bblock_wf. Qed.

Lemma wf_app_bblock {efl : EEnvFlags} (p : eprogram) u :
  has_tApp -> has_tBox -> has_tConstruct -> cstr_as_blocks ->
  wf_eprogram efl p -> bblock p.1 u -> wf_eprogram efl (p.1, tApp p.2 u).
Proof.
  move=> ha hb hc hbl [hΣ ht] hu. split => //=. by rewrite ha ht (bblock_wf _ _ _ hb hc hbl hu).
Qed.

(** The shapes of values keep the constructors *)
Lemma fo_erel_block_vshape C s w w' :
  fo_erel_block C s w -> EOptimizationsShape.vshape w w' -> fo_erel_block C s w'.
Proof.
  move=> h. move: s w h w'.
  apply: (fo_erel_block_elim C
    (fun s w => forall w', EOptimizationsShape.vshape w w' -> fo_erel_block C s w'))
    => [w w' _|i n sargs args hC hrel hP w' hv]; first by constructor.
  inversion hv; subst; first by constructor.
  - constructor => //.
    match goal with H : Forall2 _ args ?a |- _ => move: H; generalize a end.
    clear -hP. elim: hP => [|x y l l' hxy _ IH] a' hargs; inversion hargs; subst; constructor; auto.
  - match goal with H : context [EOptimizationsShape.same_head_kind] |- _ =>
      cbn in H; discriminate H end.
Qed.

(** The specialization of instances relates values by chains of [Gv] steps *)
Lemma fo_erel_block_gchain C s p p' w w' :
  ESpecRel.gchain p p' w w' -> fo_erel_block C s w -> fo_erel_block C s w'.
Proof.
  induction 1 as [|p p' p'' v v' v'' _ hv _ IH]; [done|].
  move=> h. apply: IH. exact: fo_erel_block_Gv h hv.
Qed.

(** A pass on a function [p.2] that keeps the inductive types and, applied to a tree [u] with
    erased leaves, the constructors of the value *)
Definition app_pres {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.t global_context global_context term term term term
         (eval_eprogram wfl) (eval_eprogram wfl)) : Prop :=
  forall p (pr : Transform.pre o p),
    same_minds p.1 (Transform.transform o p pr).1 /\
    forall u v C s, bblock p.1 u ->
      @EWcbvEval.eval wfl p.1 (tApp p.2 u) v -> fo_erel_block C s v ->
      exists v', ∥ @EWcbvEval.eval wfl (Transform.transform o p pr).1
                     (tApp (Transform.transform o p pr).2 u) v' ∥ /\ fo_erel_block C s v'.

Lemma app_pres_compose {wfl : EWcbvEval.WcbvFlags} o o' hpp :
  @app_pres wfl o -> @app_pres wfl o' -> @app_pres wfl (Transform.compose o o' hpp).
Proof.
  move=> h h' p pr. have [hs hp] := h p pr.
  have [hs' hp'] := h' _ (hpp _ (Transform.correctness o p pr)).
  split; first exact: same_minds_trans hs hs'.
  move=> u v C s hu ev hrel.
  have [v1 [[ev1] hrel1]] := hp u v C s hu ev hrel.
  exact: hp' u v1 C s (bblock_same_minds _ _ _ hs hu) ev1 hrel1.
Qed.

Lemma app_pres_optional {wfl : EWcbvEval.WcbvFlags} b tr :
  (b = true -> @app_pres wfl tr) ->
  @app_pres wfl (@ETransform.optional_self_transform global_context term (eval_eprogram wfl) b tr).
Proof.
  case: b => [h|_]; first exact: h.
  move=> p pr. split; first exact: same_minds_refl.
  move=> u v C s _ ev hrel. exists v. by split => //; sq.
Qed.

Lemma app_pres_specialize : @app_pres EExtraFlags.extra_wcbv_flags
  Optimizations.specialize_instances_rebuild_transformation.
Proof.
  move=> p pr. rewrite Optimizations.specialize_instances_rebuild_transformation_spec.
  have pr' : Transform.pre EInstanceSpecialize.specialize_instances_transformation p
    by exact (proj1 pr).
  split.
  - move=> kn. exact: EOptimizationsApp.lookup_minductive_specialize p kn pr'.
  - move=> u v C s hu ev hrel.
    have [v' [ev' hch]] := EOptimizationsApp.specialize_instances_program_app p u v pr'
      (bblock_wf_extra _ _ hu) ev.
    exists v'. split; first exact: ev'.
    exact: fo_erel_block_gchain hch hrel.
Qed.

Lemma app_pres_cse efl :
  @app_pres EImplementBox.block_wcbv_flags
    (ECommonSubexpr.cse_transformation efl EImplementBox.block_wcbv_flags).
Proof.
  move=> p pr. cbn [Transform.transform ECommonSubexpr.cse_transformation
    ECommonSubexpr.cse_program fst snd].
  split; first by move=> kn; exact: ECommonSubexpr.lookup_minductive_cse.
  move=> u v C s _ ev hrel. exists v. split => //.
  move: pr => [hΣ ht]. exact: EOptimizationsApp.cse_program_app hΣ ht ev.
Qed.

Lemma lbox_app_core (o : ELboxOpts.lbox_opts) :
  (forall t, ELboxOptsSimStatic.chain (wfl := EExtraFlags.extra_wcbv_flags) t
     (ELboxOpts.rewrite_node o t)) ->
  forall p, wf_eprogram EExtraFlags.extra_env_flags p ->
  wf_eprogram EExtraFlags.extra_env_flags (ELboxOpts.lbox_opts_program o p) ->
  same_minds p.1 (ELboxOpts.lbox_opts_program o p).1 /\
  forall u v C s, bblock p.1 u ->
    @EWcbvEval.eval EExtraFlags.extra_wcbv_flags p.1 (tApp p.2 u) v -> fo_erel_block C s v ->
    exists v', ∥ @EWcbvEval.eval EExtraFlags.extra_wcbv_flags (ELboxOpts.lbox_opts_program o p).1
                   (tApp (ELboxOpts.lbox_opts_program o p).2 u) v' ∥ /\ fo_erel_block C s v'.
Proof.
  move=> hnode p pr hcor.
  have hs : same_minds p.1 (ELboxOpts.lbox_opts_program o p).1 :=
    ELboxOptsWf.lookup_minductive_optimize_env o p.1.
  split; first exact: hs.
  move=> u v C s hu ev hrel.
  have [v' [ev' hsh]] := EOptimizationsApp.lbox_opts_program_app o hnode p u v pr hcor
    (bblock_wf_extra _ _ hu) (bblock_wf_extra _ _ (bblock_same_minds _ _ _ hs hu)) ev.
  exists v'. split; first exact: ev'.
  exact: fo_erel_block_vshape hrel hsh.
Qed.

Lemma app_pres_lbox_opts lbox : @app_pres EExtraFlags.extra_wcbv_flags
  (ELboxOptsWf.lbox_opts_transformation lbox).
Proof.
  move=> p pr. exact: (lbox_app_core (ELboxOpts.without_case_id lbox)
    (fun t => ELboxOptsSimStatic.lbox_node _ t) p pr
    (Transform.correctness (ELboxOptsWf.lbox_opts_transformation lbox) p pr)).
Qed.

Lemma app_pres_case_id : @app_pres EExtraFlags.extra_wcbv_flags ELboxOptsWf.case_id_transformation.
Proof.
  move=> p pr. exact: (lbox_app_core ELboxOpts.case_id_opts ELboxOptsSimStatic.case_id_node p pr
    (Transform.correctness ELboxOptsWf.case_id_transformation p pr)).
Qed.

Lemma app_pres_iota : @app_pres EExtraFlags.extra_wcbv_flags ELboxOptsWf.iota_transformation.
Proof.
  move=> p pr. exact: (lbox_app_core ELboxOpts.iota_opts (fun t => ELboxOptsSimStatic.lbox_node _ t)
    p pr (Transform.correctness ELboxOptsWf.iota_transformation p pr)).
Qed.

Lemma app_pres_lift : @app_pres EExtraFlags.extra_wcbv_flags
  (ELiftConstants.lift_constants_transformation EExtraFlags.extra_env_flags
     EImplementBox.block_wcbv_flags).
Proof.
  move=> p pr. cbn [Transform.transform ELiftConstants.lift_constants_transformation].
  have hs : same_minds p.1 (ELiftConstants.lift_program EExtraFlags.extra_env_flags p).1 :=
    fun kn => EOptimizationsApp.lookup_minductive_lift_program p kn pr.
  split; first exact: hs.
  move=> u v C s hu ev hrel.
  have [v' [ev' hsh]] := EOptimizationsApp.lift_program_app p u v pr
    (bblock_wf_extra _ _ (bblock_same_minds _ _ _ hs hu)) ev.
  exists v'. split; first exact: ev'.
  exact: fo_erel_block_vshape hrel hsh.
Qed.

(** The optimisations of CertiRocq (MetaRocq's, without the implementation of boxes and
    lazy values) *)
Lemma app_pres_optimizations opts :
  @app_pres EExtraFlags.extra_wcbv_flags
    (Optimizations.optimize_transforms (certirocq_optimizations opts)).
Proof.
  rewrite /Optimizations.optimize_transforms. cbv zeta.
  cbn [certirocq_optimizations Optimizations.implement_boxes Optimizations.implement_lazy_force].
  (* Boxes and lazy values are implemented later *)
  apply: app_pres_compose; last by apply: app_pres_optional.
  apply: app_pres_compose; last by apply: app_pres_optional.
  apply: app_pres_compose; last by apply: app_pres_optional => _; apply: app_pres_lift.
  apply: app_pres_compose; last by apply: app_pres_optional => _; apply: app_pres_lbox_opts.
  apply: app_pres_compose; last by apply: app_pres_optional => _; apply: app_pres_case_id.
  apply: app_pres_compose; last by apply: app_pres_optional => _; apply: app_pres_iota.
  apply: app_pres_compose; last by apply: app_pres_optional => _; apply: app_pres_cse.
  apply: app_pres_optional => _. exact: app_pres_specialize.
Qed.
End AppOpts.

(** ** The other post-MetaRocq passes on an application *)

(** The flags of the post-MetaRocq passes *)
Notation post_efl := (CoInductiveToInductive.efl_coind_to_ind
  (EConstructorsAsBlocks.switch_cstr_as_blocks
    (EInlineProjections.disable_projections_env_flag (ERemoveParams.switch_no_params all_env_flags)))).

Lemma inline_bblock inls Σw t : bblock Σw t -> EInlining.inline inls t = t.
Proof.
  move: t. apply: (bblock_elim Σw (fun t => EInlining.inline inls t = t)) => [|i n args _ _ hP].
  - by simp inline.
  - simp inline. f_equal. rewrite ?map_InP_spec. elim: hP => //= x l hx _ IH. by rewrite hx IH.
Qed.

Lemma betared_bblock Σw t : bblock Σw t -> EBeta.betared t = t.
Proof.
  move: t. apply: (bblock_elim Σw (fun t => EBeta.betared t = t)) => // i n args _ _ hP.
  rewrite /EBeta.betared /=. f_equal. elim: hP => //= x l hx _ IH. rewrite /EBeta.betared in hx.
  by rewrite hx IH.
Qed.

(** The inlining of the recursors: their set depends on the environment only *)
Lemma app_pres_recursors {efl : EEnvFlags} excluded hApp hBox :
  has_tBox -> has_tConstruct -> cstr_as_blocks ->
  @app_pres final_wcbv_flags (recursor_inlining_transformation efl final_wcbv_flags excluded hApp hBox).
Proof.
  move=> hb hc hbl p pr. split.
  { move=> kn. exact: recursor_inlining_minductive. }
  move=> u v C s hu ev hrel.
  have pra := wf_app_bblock p u hApp hb hc hbl pr hu.
  have [v' [ev' hobs]] := Transform.preservation
    (recursor_inlining_transformation efl final_wcbv_flags excluded hApp hBox) _ v pra (sq ev).
  move: ev' hobs. cbn [Transform.transform Transform.obseq recursor_inlining_transformation fst].
  rewrite /inline_recursors_program /EInlining.inline_program /=.
  case: (EInlining.inline_env _ p.1) => Σ' inls /= [ev'] hv. subst v'.
  exists (EInlining.inline inls v). split.
  - constructor. have e : EInlining.inline inls (tApp p.2 u) = tApp (EInlining.inline inls p.2) u.
    { simp inline. by rewrite (inline_bblock inls p.1 u hu). }
    by rewrite -e.
  - apply: fo_erel_block_map; last exact: hrel.
    by move=> *; simp inline; rewrite ?map_InP_spec.
Qed.

(** β-reduction: it does not reduce the tree, and is simulated by [ESpecRel.G] *)
Lemma app_pres_betared {efl : EEnvFlags} hasapp :
  has_tBox -> has_tConstruct -> cstr_as_blocks ->
  @app_pres final_wcbv_flags (@EBetaCorrect.betared_transformation efl hasapp).
Proof.
  move=> hb hc hbl p pr. split.
  { move=> kn. cbn [Transform.transform EBetaCorrect.betared_transformation EBeta.betared_program fst].
    rewrite /lookup_minductive EBetaCorrect.lookup_env_betared. by case: lookup_env => [[]|]. }
  move=> u v C s hu ev hrel.
  have pra := wf_app_bblock p u hasapp hb hc hbl pr hu.
  have [hc1 hc1' hind1 hcst1 hclo1 _] := @EBetaCorrect.betared_program_gstage efl hasapp _ pra.
  move: hc1 hc1' hind1 hcst1 hclo1. cbn [fst snd EBeta.betared_program] => hc1 hc1' hind1 hcst1 hclo1.
  have [_ ht] := pr. have wu := bblock_wf (efl := efl) p.1 0 u hb hc hbl hu.
  have hG : ESpecRel.G p.1 (EBeta.betared_env p.1) (tApp p.2 u) (tApp (EBeta.betared p.2) u).
  { apply: ESpecRel.G_s. apply: ESpecRel.Gs_app.
    - apply: EBetaCorrect.G_betared. exact: ESpecRel.wellformed_fix_ok ht.
    - rewrite -{2}(betared_bblock _ _ hu). apply: EBetaCorrect.G_betared.
      exact: ESpecRel.wellformed_fix_ok wu. }
  have [v1 [[ev1] hv1]] := ESpecRel.G_simulation _ _ hc1 hc1' hind1 hcst1 _ _ _ hclo1 hG ev.
  exists v1. split; first by constructor.
  exact: fo_erel_block_Gv hrel hv1.
Qed.

(** Constants to values: the tree has no constants *)
Lemma app_pres_consts {efl : EEnvFlags} h1 h2 h3 :
  has_tBox -> has_tConstruct -> cstr_as_blocks ->
  @app_pres final_wcbv_flags (ConstsToValues.consts_to_values_transformation efl final_wcbv_flags h1 h2 h3).
Proof.
  move=> hb hc hbl p pr. split.
  { cbn [Transform.transform ConstsToValues.consts_to_values_transformation
      EConstantsToValues.consts_to_values_program fst].
    rewrite /EConstantsToValues.consts_to_values_env /EConstantsToValues.consts_to_values_decl.
    apply: same_minds_map_snd. by case. }
  move=> u v C s hu ev hrel.
  have pra := wf_app_bblock p u h1 hb hc hbl pr hu.
  have [v' [[ev'] hobs]] := Transform.preservation
    (ConstsToValues.consts_to_values_transformation efl final_wcbv_flags h1 h2 h3) _ v pra (sq ev).
  cbn [Transform.obseq ConstsToValues.consts_to_values_transformation] in hobs. subst v'.
  exists (EConstantsToValues.consts_to_values v). split.
  - constructor. move: ev'. cbn [Transform.transform ConstsToValues.consts_to_values_transformation
      EConstantsToValues.consts_to_values_program fst snd].
    have e : EConstantsToValues.consts_to_values (tApp p.2 u) =
      tApp (EConstantsToValues.consts_to_values p.2) u.
    { rewrite -{2}(consts_to_values_bblock _ _ hu). reflexivity. }
    by rewrite e.
  - apply: fo_erel_block_map; last exact: hrel. by move=> *.
Qed.

(** The implementation of lazy values: the tree has none *)
Lemma app_pres_lazy {efl : EEnvFlags} h1 h2 h3 h4 h5 :
  has_tConstruct -> cstr_as_blocks ->
  @app_pres final_wcbv_flags
    (@ImplementLazyForce.implement_lazy_force_transformation efl h1 h2 h3 h4 h5 true).
Proof.
  move=> hc hbl p [pr hl]. split.
  { cbn [Transform.transform ImplementLazyForce.implement_lazy_force_transformation
      EImplementLazyForce.implement_lazy_force_program fst].
    rewrite /EImplementLazyForce.implement_lazy_force_env. apply: same_minds_map_snd. by case. }
  move=> u v C s hu ev hrel.
  have pra : Transform.pre
      (@ImplementLazyForce.implement_lazy_force_transformation efl h1 h2 h3 h4 h5 true)
      (p.1, tApp p.2 u) := conj (wf_app_bblock p u h1 h3 hc hbl pr hu) hl.
  have [v' [[ev'] hobs]] := Transform.preservation
    (@ImplementLazyForce.implement_lazy_force_transformation efl h1 h2 h3 h4 h5 true) _ v pra (sq ev).
  cbn [Transform.obseq ImplementLazyForce.implement_lazy_force_transformation] in hobs. subst v'.
  exists (EImplementLazyForce.implement_lazy_force v). split.
  - constructor. move: ev'. cbn [Transform.transform ImplementLazyForce.implement_lazy_force_transformation
      EImplementLazyForce.implement_lazy_force_program fst snd].
    have e : EImplementLazyForce.implement_lazy_force (tApp p.2 u) =
      tApp (EImplementLazyForce.implement_lazy_force p.2) u.
    { simp implement_lazy_force. by rewrite (implement_lazy_force_bblock _ _ hu). }
    by rewrite e.
  - apply: fo_erel_block_map; last exact: hrel.
    by move=> *; simp implement_lazy_force; rewrite ?map_InP_spec.
Qed.

(** *** Composition

    A pass on a function [p.2] whose application to a tree [u] evaluates to [v] satisfying [P],
    such that the transformed function, applied to some [u'], evaluates to [v'] satisfying
    [Q]. *)
Definition app_triple {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.t global_context global_context term term term term
         (eval_eprogram wfl) (eval_eprogram wfl))
  (P Q : eprogram -> term -> term -> Prop) : Prop :=
  forall p (pr : Transform.pre o p) u v, @EWcbvEval.eval wfl p.1 (tApp p.2 u) v -> P p u v ->
    exists u' v', ∥ @EWcbvEval.eval wfl (Transform.transform o p pr).1
                     (tApp (Transform.transform o p pr).2 u') v' ∥ /\
      Q (Transform.transform o p pr) u' v'.

Lemma app_triple_compose {wfl : EWcbvEval.WcbvFlags} o o' hpp (P Q R : eprogram -> term -> term -> Prop) :
  @app_triple wfl o P Q -> @app_triple wfl o' Q R -> @app_triple wfl (Transform.compose o o' hpp) P R.
Proof.
  move=> h h' p pr u v ev hp.
  have [u1 [v1 [[ev1] hq]]] := h p pr u v ev hp.
  exact: (h' (Transform.transform o p pr) (hpp _ (Transform.correctness o p pr)) u1 v1 ev1 hq).
Qed.

Lemma app_triple_optional_off {wfl : EWcbvEval.WcbvFlags} b tr P :
  b = false ->
  @app_triple wfl (@ETransform.optional_self_transform global_context term (eval_eprogram wfl) b tr) P P.
Proof. move=> -> p pr u v ev hp. exists u, v. by split => //; sq. Qed.

(** The input: the tree [u0] in the environment [Σ0] of the function *)
Definition app_input (Σ0 : global_context) (u0 : term) C s (p : eprogram) (u v : term) : Prop :=
  p.1 = Σ0 /\ u = u0 /\ bblock Σ0 u0 /\ fo_erel_block C s v.

(** After unboxing, the unboxed trees *)
Definition app_unboxed (Σ0 : global_context) (u0 : term) C s (p : eprogram) (u v : term) : Prop :=
  u = unbox_fo Σ0 u0 /\ bblock p.1 u /\ fo_erel_block C (unbox_fo Σ0 s) v /\
  forall ind c, is_unboxable_ctor p.1 ind c = is_unboxable_ctor Σ0 ind c.

(** After the implementation of boxes *)
Definition app_boxed (Σ0 : global_context) (u0 : term) C s (p : eprogram) (u v : term) : Prop :=
  u = EImplementBox.implement_box (unbox_fo Σ0 u0) /\ fo_erel_block C (unbox_fo Σ0 s) v /\
  forall ind c, is_unboxable_ctor p.1 ind c = is_unboxable_ctor Σ0 ind c.

Lemma app_triple_pres {wfl : EWcbvEval.WcbvFlags} o Σ0 u0 C s :
  @app_pres wfl o -> @app_triple wfl o (app_unboxed Σ0 u0 C s) (app_unboxed Σ0 u0 C s).
Proof.
  move=> h p pr u v ev [hu [hb [hrel hiu]]].
  have [hs hp] := h p pr.
  have [v' [ev' hrel']] := hp u v C _ hb ev hrel.
  exists u, v'. split => //. split => //. split; first exact: bblock_same_minds hs hb.
  split => // ind c. by rewrite (same_minds_unboxable _ _ _ _ hs).
Qed.

Lemma app_triple_box {efl : EEnvFlags} h1 h2 h3 h4 h5 Σ0 u0 C s :
  has_tBox -> has_tConstruct -> cstr_as_blocks ->
  @app_triple final_wcbv_flags (@ImplementBox.implement_box_transformation efl h1 h2 h3 h4 h5 true)
    (app_unboxed Σ0 u0 C s) (app_boxed Σ0 u0 C s).
Proof.
  move=> hb hc hbl p [pr hl] u v ev [hu [hbu [hrel hiu]]].
  have pra : Transform.pre (@ImplementBox.implement_box_transformation efl h1 h2 h3 h4 h5 true)
    (p.1, tApp p.2 u) := conj (wf_app_bblock p u h1 hb hc hbl pr hbu) hl.
  have [v' [[ev'] hobs]] := Transform.preservation
    (@ImplementBox.implement_box_transformation efl h1 h2 h3 h4 h5 true) _ v pra (sq ev).
  cbn [Transform.obseq ImplementBox.implement_box_transformation] in hobs. subst v'.
  exists (EImplementBox.implement_box u), (EImplementBox.implement_box v). split.
  - constructor. move: ev'. cbn [Transform.transform ImplementBox.implement_box_transformation
      EImplementBox.implement_box_program fst snd].
    have e : EImplementBox.implement_box (tApp p.2 u) =
      tApp (EImplementBox.implement_box p.2) (EImplementBox.implement_box u) by simp implement_box.
    by rewrite e.
  - split; first by rewrite hu.
    split.
    + apply: fo_erel_block_map; last exact: hrel.
      by move=> *; simp implement_box; rewrite ?map_InP_spec.
    + move=> ind c. cbn [Transform.transform ImplementBox.implement_box_transformation
        EImplementBox.implement_box_program fst].
      rewrite /EImplementBox.implement_box_env
        (ErasureFirstorder.is_unboxable_ctor_map EImplementBox.implement_box_decl); [|by case].
      exact: hiu.
Qed.

(** *** The post-MetaRocq passes on an application *)

(** The post-MetaRocq passes on the application [q0.2 u] of a function to a first-order tree [u]
    with erased leaves: the transformed function applied to the unboxed tree evaluates to a
    value related to the tree [s] that the value of the application is related to. The
    β-reductions may reduce the application in the transformed program, so this goes through
    their simulation [ESpecRel.G_simulation], not through the transformed program; the λ□
    optimisations through [app_pres_optimizations]. *)
Lemma post_app_eval econf opts (q0 : eprogram) pr0 u C s v :
  inductives_extraction (enable_unsafe econf) = false -> bblock q0.1 u ->
  @EWcbvEval.eval final_wcbv_flags q0.1 (EAst.tApp q0.2 u) v -> fo_erel_block C s v ->
  let P := certirocq_post_metarocq_pipeline econf opts in
  exists v', ∥ @EWcbvEval.eval final_wcbv_flags (Transform.transform P q0 pr0).1
      (EAst.tApp (Transform.transform P q0 pr0).2
        (EImplementBox.implement_box (unbox_fo (Transform.transform P q0 pr0).1 u))) v' ∥ /\
    fo_erel_block C (unbox_fo (Transform.transform P q0 pr0).1 s) v'.
Proof.
  move=> hunsafe hu ev hrel P.
  have htr : @app_triple final_wcbv_flags P (app_input q0.1 u C s) (app_boxed q0.1 u C s).
  { rewrite /P /certirocq_post_metarocq_pipeline. cbv zeta.
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s)); [|exact: app_triple_box].
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s));
      [|apply: app_triple_pres; exact: app_pres_lazy].
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s));
      [|apply: app_triple_pres; exact: app_pres_consts].
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s));
      [|apply: app_triple_pres; exact: app_pres_optimizations].
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s));
      [|apply: app_triple_pres; exact: app_pres_betared].
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s));
      [|apply: app_triple_pres; exact: app_pres_betared].
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s));
      [|apply: app_triple_pres; apply: app_pres_optional => _; exact: app_pres_recursors].
    eapply (app_triple_compose _ _ _ _ (app_unboxed q0.1 u C s));
      [|exact: app_triple_optional_off hunsafe].
    (* The rebuilding of the environment and the unboxing *)
    move=> [Σ t] pr u1 v1 ev1 [/= hΣ [hu1 [hb1 hrel1]]]. subst Σ u1.
    have pra : wf_eprogram post_efl (q0.1, tApp t u) :=
      @wf_app_bblock post_efl (q0.1, t) u eq_refl eq_refl eq_refl eq_refl (proj1 pr) hb1.
    cbn [Transform.transform Transform.compose Transform.run Transform.time
      RebuildWfEnv.rebuild_wf_env_transform Unboxing.unbox_transformation].
    rewrite /RebuildWfEnv.rebuild_wf_env /EUnboxing.unbox_program /=.
    set Σm := EEnvMap.GlobalContextMap.make q0.1 _.
    have hevA := EUnboxing.unbox_pres post_efl final_wcbv_flags (Σm, tApp t u) v1
      eq_refl eq_refl eq_refl eq_refl eq_refl pra (sq ev1).
    have hub : EUnboxing.unbox Σm (tApp t u) = tApp (EUnboxing.unbox Σm t) (EUnboxing.unbox Σm u)
      by simp unbox.
    move: hevA. rewrite /EUnboxing.unbox_program. cbn [fst snd]. rewrite hub => -[evA].
    have huA : EUnboxing.unbox Σm u = unbox_fo q0.1 u := unbox_bblock Σm q0.1 u hb1.
    exists (unbox_fo q0.1 u), (EUnboxing.unbox Σm v1). split; first by constructor; rewrite -huA.
    split; first done. split.
    { apply: (bblock_ext q0.1); last exact: unbox_fo_bblock _ q0.1 _ hb1.
      move=> i n. rewrite /EUnboxing.unbox_env lcpa_map_snd; [|by case => // -[]]. reflexivity. }
    split; first exact: fo_erel_block_unbox Σm C s v1 hrel1.
    move=> ind c. rewrite /EUnboxing.unbox_env
      (ErasureFirstorder.is_unboxable_ctor_map (EUnboxing.unbox_decl _)); [|by case].
    reflexivity. }
  have [u' [v' [ev' [hu' [hrel' hiu]]]]] :=
    htr q0 pr0 u v ev (conj eq_refl (conj eq_refl (conj hu hrel))).
  subst u'. exists v'.
  rewrite (unbox_fo_ext_bblock _ _ _ _ hiu hu) (unbox_fo_ext_erel C _ _ _ _ hiu hrel).
  by split.
Qed.

(** The post-MetaRocq passes do not change the inductive declarations. *)
Definition lcpa_pres {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.t global_context global_context term term term term
         (eval_eprogram wfl) (eval_eprogram wfl)) : Prop :=
  forall p (pr : Transform.pre o p) i n,
    lookup_constructor_pars_args (Transform.transform o p pr).1 i n = lookup_constructor_pars_args p.1 i n.

Lemma lcpa_pres_compose {wfl : EWcbvEval.WcbvFlags} o o' hpp :
  @lcpa_pres wfl o -> @lcpa_pres wfl o' -> @lcpa_pres wfl (Transform.compose o o' hpp).
Proof.
  move=> h h' p pr i n. rewrite -(h p pr i n).
  exact: (h' (Transform.transform o p pr) (hpp _ (Transform.correctness o p pr)) i n).
Qed.

Lemma lcpa_pres_app {wfl : EWcbvEval.WcbvFlags} o : @app_pres wfl o -> @lcpa_pres wfl o.
Proof. move=> h p pr i n. exact: same_minds_lcpa (proj1 (h p pr)). Qed.

Lemma post_lcpa econf opts (q : eprogram) pr i n :
  inductives_extraction (enable_unsafe econf) = false ->
  lookup_constructor_pars_args (Transform.transform (certirocq_post_metarocq_pipeline econf opts) q pr).1 i n =
  lookup_constructor_pars_args q.1 i n.
Proof.
  move=> hunsafe.
  suff h : @lcpa_pres final_wcbv_flags (certirocq_post_metarocq_pipeline econf opts) by exact: h.
  clear q pr i n.
  rewrite /certirocq_post_metarocq_pipeline. cbv zeta.
  apply: lcpa_pres_compose.
  - apply: lcpa_pres_compose; [|apply: lcpa_pres_app; exact: app_pres_lazy].
    apply: lcpa_pres_compose; [|apply: lcpa_pres_app; exact: app_pres_consts].
    apply: lcpa_pres_compose; [|apply: lcpa_pres_app; exact: app_pres_optimizations].
    apply: lcpa_pres_compose; [|apply: lcpa_pres_app; exact: app_pres_betared].
    apply: lcpa_pres_compose; [|apply: lcpa_pres_app; exact: app_pres_betared].
    apply: lcpa_pres_compose;
      [|apply: lcpa_pres_app; apply: app_pres_optional => _; exact: app_pres_recursors].
    apply: lcpa_pres_compose.
    2:{ move=> p pr i n. move: pr. rewrite hunsafe => pr. reflexivity. }
    move=> [Σ t] pr i n.
    cbn [Transform.transform Transform.compose Transform.run Transform.time
      RebuildWfEnv.rebuild_wf_env_transform Unboxing.unbox_transformation].
    rewrite /RebuildWfEnv.rebuild_wf_env /EUnboxing.unbox_program /=.
    rewrite /EUnboxing.unbox_env lcpa_map_snd; [|by case => // -[]]. reflexivity.
  - move=> p pr i n.
    cbn [Transform.transform ImplementBox.implement_box_transformation
      EImplementBox.implement_box_program fst].
    rewrite /EImplementBox.implement_box_env lcpa_map_snd; [|by case]. reflexivity.
Qed.

(** Generic in the guard implementation (no [fake_guard_impl_properties]) *)
Section GuardApp.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
#[local] Remove Hints fake_guard_impl : typeclass_instances.

Notation VLE econf := (@verified_lbox_eta_erasure_pipeline guard econf).
Notation PX X := (TemplateToPCUIC.trans_template_program X).

Notation VLEM econf := (@verified_lbox_eta_erasure_pipeline_mapping guard econf).

(** Step A: MetaRocq's mapping pipeline is the λbox-eta mapping pipeline on the PCUIC
    translation. *)
Lemma mapping_to_lbox econf (l : EProgram.inductives_mapping) X pr :
  exists pr', Transform.transform (@Erasure.erasure_pipeline_mapping guard econf) (l, X) pr =
    Transform.transform (VLEM econf) (l, PX X) pr'.
Proof.
  rewrite /Erasure.erasure_pipeline_mapping.
  cbn [Transform.transform Transform.compose]. unfold Transform.run, Transform.time.
  by eexists.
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
    the PCUIC translation, with the inductive mapping [m]: the tree is reordered by [m]. *)
Lemma erasure_pipeline_mapping_fo_gen_erel_pcuic econf m (p : Ast.Env.program) pr w :
  ∥ PCUICWcbvEval.eval (pcuic_env p) (pcuic_term p p.2) w ∥ ->
  PCUICFirstorderGen.firstorder_value_gen (pcuic_env p) w ->
  let P := Transform.run (Erasure.erasure_pipeline_mapping econf) (m, p) pr in
  exists v', ∥ EWcbvEval.eval (wfl := EWcbvEvalNamed.extraction_wcbv_flags) P.1 P.2 v' ∥ /\
    ErasureFirstorderGen.fo_erel_block ErasureFirstorderGen.fo_ctrue
      (EReorderCstrs.reorder m (ErasureFirstorderGen.compile_value_gen (pcuic_env p) w [])) v'.
Proof.
  intros hev fov.
  have hpost := Transform.correctness Erasure.untyped_pre_erasure_pipeline_mapping (m, p) pr.
  destruct hpost as [_ [[[wfΣ1 _]] _]].
  exact (verified_lbox_eta_erasure_pipeline_mapping_firstorder_gen_erel_m _
    wfΣ1 _ _ hev fov econf m _).
Qed.

(** The tags of the inductives mapping are well-formed for the entries of a table computed by
    [entry_of] *)
Lemma sig_mapping_wf_wt (p : Ast.Env.program) m sig :
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
  wf_template_inductives_mapping p.1 m -> sig_sound_all (pcuic_env p) sig ->
  sig_mapping_wf m sig.
Proof.
  move=> [[wfe _]] hmap hsig.
  have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfe.
  exact: (sig_mapping_wf_template p m sig wfe.1 wfΣ1.1 hmap hsig).
Qed.

(** ** The erased function applied to an erased first-order input *)

Section ErasureAppFO.
  Context (o : Options) (p : Ast.Env.program) (a : Ast.term).
  Notation imap := (Pipeline_utils.inductives_mapping o).

  (** [p.2] applied to the first-order input [a] *)
  Definition app_fo : Ast.Env.program := (p.1, Ast.tApp p.2 [a]).

  Context (Hwt_p : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
    (Hmap : wf_template_inductives_mapping p.1 imap).
  (* keep [cbn] from running the erasure pipeline *)
  #[local] Arguments erased_wt : simpl never.

  Notation Σ' := (erased_wt o p Hwt_p Hmap).1.
  Notation g' := (erased_wt o p Hwt_p Hmap).2.

  (** The tree of [a] (proof fields become [tBox]), reordered by the inductives mapping, and its
      erasure *)
  Definition tree_in : EAst.term :=
    ErasureFirstorderGen.compile_value_gen (pcuic_env p) (pcuic_term p a) [].
  Definition tree_in_m : EAst.term := EReorderCstrs.reorder imap tree_in.
  Definition a' : EAst.term := EImplementBox.implement_box (unbox_fo Σ' tree_in_m).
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
  (** A sub-table [sig] containing the input and output types, computed from the source; its
      reordering by the inductives mapping is declared in [Σ']. *)
  Context (sig : fo_sig)
    (Hsig_sound : sig_sound (pcuic_env p) sig)
    (Hsig_all : sig_sound_all (pcuic_env p) sig).
  Notation sig' := (reorder_sig imap sig).
  Context
    (Hsig_closed : sig_closed_gen sig')
    (Hsig_in : isSome (sig_lookup sig' k_in))
    (Hsig_out : isSome (sig_lookup sig' k_out))
    (Hsig_decl : sig_declared Σ' sig').
  Context (Hwf : wf_eprogram (certirocq_flags env_flags) (erased_wt o p Hwt_p Hmap)).

  (** ** Sortedness of the input and output *)

  Lemma sig_wf : sig_mapping_wf imap sig.
  Proof. exact: sig_mapping_wf_wt Hwt_p Hmap Hsig_all. Qed.

  Lemma sig_closed : sig_closed_gen sig.
  Proof. exact: sig_closed_gen_reorder sig_wf Hsig_closed. Qed.

  Lemma tree_in_sorted : fo_sorted_gen sig' k_in tree_in_m.
  Proof.
    apply: fo_sorted_gen_reorder sig_wf _.
    have hin : ssrbool.isSome (sig_lookup sig k_in).
    { rewrite -(isSome_sig_lookup_reorder imap). exact: Hsig_in. }
    exact: (template_value_sorted_pf (p.1, a) T_in a sig Hwt_in Hty_in Hfo_in Hsig_sound sig_closed
      hin Hval_in).
  Qed.

  Lemma tree_in_bblock : bblock Σ' tree_in_m.
  Proof. exact: sorted_gen_bblock Hsig_decl tree_in_sorted. Qed.

  Lemma a'_wellformed : @wellformed (certirocq_flags env_flags) Σ' 0 a'.
  Proof. exact: bblock_wellformed (unbox_fo_bblock _ _ _ tree_in_bblock). Qed.

  Lemma tree_outp_sorted w : eval_app_fo_pcuic w ->
    fo_sorted_gen sig' k_out (EReorderCstrs.reorder imap (tree_outp w)).
  Proof.
    move=> hev. apply: fo_sorted_gen_reorder sig_wf _.
    have hout : ssrbool.isSome (sig_lookup sig k_out).
    { rewrite -(isSome_sig_lookup_reorder imap). exact: Hsig_out. }
    exact: (pcuic_value_sorted_pf app_fo T_out w sig Hwt Hty Hfo Hsig_sound sig_closed hout hev).
  Qed.

  Lemma eval_app_fo_pcuic_template v :
    TemplateProgram.eval_template_program app_fo v -> eval_app_fo_pcuic (pcuic_term p v).
  Proof. exact: template_eval_pcuic app_fo T_out v Hwt Hty. Qed.

  Lemma tree_out_sorted v :
    TemplateProgram.eval_template_program app_fo v ->
    fo_sorted_gen sig' k_out (EReorderCstrs.reorder imap (tree_out v)).
  Proof. move=> hev. exact: tree_outp_sorted (eval_app_fo_pcuic_template v hev). Qed.

  Notation M := (@Erasure.erasure_pipeline_mapping guard (erasure_config o)).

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
    (hX : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags X ∥)
    (hmX : wf_template_inductives_mapping X.1 imap) :
    exists prM prE, erased_wt o X hX hmX =
      Transform.transform (certirocq_post_metarocq_pipeline (erasure_config o) (lbox_optimizations o))
        (Transform.transform M (imap, X) prM) prE.
  Proof.
    have pr := @certirocq_untyped_pipeline_pre guard (erasure_config o) (lbox_optimizations o) imap X
      hmX hX.
    rewrite (erased_wt_run _ _ _ _ pr). move: pr.
    rewrite /certirocq_untyped_pipeline => pr.
    cbn [Transform.transform Transform.compose]. by do 2 eexists.
  Qed.

  Section FromApp.
  Hypothesis erased_program_app_fo : erased_program_app_fo_statement.

  (** λbox evaluation of the erased function on the erased input, to a value that agrees with
      the unboxed reordered output tree of a PCUIC value [w] of [app_fo] outside of erased
      fields *)
  Theorem erased_app_fo_evalp w :
    eval_app_fo_pcuic w ->
    exists w', ∥ @EWcbvEval.eval final_wcbv_flags Σ' (EAst.tApp g' a') w' ∥ /\
      fo_erel_block fo_ctrue (unbox_fo Σ' (EReorderCstrs.reorder imap (tree_outp w))) w'.
  Proof.
    move=> hev.
    have hfov := pcuic_value_fo_gen app_fo T_out w Hwt Hty Hfo hev.
    have [prM [prE e]] := erased_program_split app_fo Hwt Hmap.
    have happ := erased_program_app_fo.
    move: prM prE e happ. rewrite /erased_program_app_fo_statement => prM prE e happ.
    have [vM [hevM hrel]] :=
      erasure_pipeline_mapping_fo_gen_erel_pcuic (erasure_config o) imap app_fo prM w hev hfov.
    have [Σa [v_er [hext [[hev_er] hrel']]]] := happ prM vM _ _ hevM hrel.
    exists v_er. split; last first.
    { by rewrite -(unbox_fo_extends_sorted _ _ _ _ _ hext Hsig_decl (tree_outp_sorted w hev)). }
    constructor.
    apply: (@eval_strengthen (certirocq_flags env_flags) _ _ _ _ _ _ _ (proj1 Hwf) hext _ hev_er) => //.
    cbn. by rewrite (proj2 Hwf) a'_wellformed.
  Qed.

  (** Template-level version *)
  Theorem erased_app_fo_eval v :
    eval_template_program_mapping (imap, app_fo) v ->
    exists w, ∥ @EWcbvEval.eval final_wcbv_flags Σ' (EAst.tApp g' a') w ∥ /\
      fo_erel_block fo_ctrue (unbox_fo Σ' (EReorderCstrs.reorder imap (tree_out v))) w.
  Proof. move=> hev. exact: erased_app_fo_evalp (eval_app_fo_pcuic_template v hev). Qed.
  End FromApp.
  (** ** From the MetaRocq pipeline to [erased_program_app_fo_statement] *)

  Section FromMapping.
  (** MetaRocq's (mapping) pipeline maps [app_fo] to its output on [p] applied to [tree_in_m]. *)
  Hypothesis mapping_app : forall prA prP,
    (Transform.transform M (imap, app_fo) prA).2 =
      EAst.tApp (Transform.transform M (imap, p) prP).2 tree_in_m /\
    extends (Transform.transform M (imap, p) prP).1 (Transform.transform M (imap, app_fo) prA).1.

  (** The evaluation of the application, in the erasure of [app_fo], also takes place in the
      erasure of [p]; there, the post-passes simulate the application *)
  Theorem erased_program_app_fo_proof : erased_program_app_fo_statement.
  Proof.
    rewrite /erased_program_app_fo_statement /a'.
    move=> prA vM C s [hevM] hrel.
    have := Hsig_decl. have := Hwf.
    have [prP [prP' ->]] := erased_program_split p Hwt_p Hmap.
    move=> _ hdecl.
    have [heq hext] := mapping_app prA prP.
    set q0 := Transform.transform M (imap, p) prP in prP' heq hext hdecl |- *.
    have hfob : bblock q0.1 tree_in_m.
    { refine (bblock_ext _ _ _ (fun i n => _) (sorted_gen_bblock _ _ _ _ hdecl tree_in_sorted)).
      exact: post_lcpa Hunsafe. }
    have [hwf0 _] := prP'.
    have wapp := @wf_app_bblock post_efl q0 tree_in_m eq_refl eq_refl eq_refl eq_refl hwf0 hfob.
    rewrite heq in hevM.
    have hev0 := @eval_strengthen post_efl q0.1 _ _ _ eq_refl eq_refl eq_refl
      (proj1 hwf0) hext (proj2 wapp) hevM.
    have [v' [hev' hrel']] := post_app_eval _ _ q0 prP' _ _ _ _ Hunsafe hfob hev0 hrel.
    exists (Transform.transform (certirocq_post_metarocq_pipeline (erasure_config o)
      (lbox_optimizations o)) q0 prP').1, v'.
    split; [by move=> ? ?|by split].
  Qed.
  End FromMapping.

  Section FromLboxEta.
  (** Steps B-D. [Δ] and the PCUIC translations of [p.2] and [a] *)
  Notation Δ := (PX p).1.
  Notation tP := (PX p).2.
  Notation tA := (PX (p.1, a)).2.
  (** Non-erasability of the (let-expanded) application: its type is a first-order inductive;
      needed by [lbox_eta_erasure_pipeline_mapping_extends_app_gen_m]. *)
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
      [compile_value_gen] tree, proof fields to [tBox], reordered by the mapping. *)
  Lemma lbox_input pr :
    (Transform.transform (VLEM (erasure_config o)) (imap, (Δ, tA)) pr).2 = tree_in_m.
  Proof.
    have hfov := template_value_fo_gen (p.1, a) T_in a Hwt_in Hty_in Hfo_in Hval_in.
    have hin : ssrbool.isSome (sig_lookup sig k_in).
    { rewrite -(isSome_sig_lookup_reorder imap). exact: Hsig_in. }
    have hpv := template_value_pval (p.1, a) T_in a sig Hwt_in Hty_in Hfo_in Hsig_sound sig_closed
      hin Hval_in.
    move: Hwt_in => [[wfp _]].
    have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfp.
    rewrite (lbox_eta_firstorder_gen_value_exact_m (erasure_config o) _ wfΣ1 _ hfov hpv imap pr).
    rewrite /tree_in_m /tree_in. by f_equal; apply ErasureFirstorderGen.compile_value_gen_ext.
  Qed.

  Theorem mapping_app_proof : forall prA prP,
    (Transform.transform M (imap, app_fo) prA).2 =
      EAst.tApp (Transform.transform M (imap, p) prP).2 tree_in_m /\
    extends (Transform.transform M (imap, p) prP).1 (Transform.transform M (imap, app_fo) prA).1.
  Proof.
    move=> prA prP.
    have [qA ->] := mapping_to_lbox _ imap app_fo prA.
    have [qP ->] := mapping_to_lbox _ imap p prP.
    move: qA. rewrite /app_fo trans_app => qA.
    have [pre' [pre'' [[hext _] heq]]] :=
      lbox_eta_erasure_pipeline_mapping_extends_app_gen_m Δ tP tA imap qA (erasure_config o)
        app_not_erasable fun_expanded.
    have e : pre' = qP := ProofIrrelevance.proof_irrelevance _ _ _. subst pre'.
    rewrite heq. split => //. congr EAst.tApp. exact: lbox_input.
  Qed.
  (** Only [fun_expanded] remains. *)
  Theorem erased_app_fo_main v :
    eval_template_program_mapping (imap, app_fo) v ->
    erased_program_app_fo_statement /\
    exists w, ∥ @EWcbvEval.eval final_wcbv_flags Σ' (EAst.tApp g' a') w ∥ /\
      fo_erel_block fo_ctrue (unbox_fo Σ' (EReorderCstrs.reorder imap (tree_out v))) w.
  Proof.
    move=> hev. have happ := erased_program_app_fo_proof mapping_app_proof.
    split => //. exact: erased_app_fo_eval happ v hev.
  Qed.
  End FromLboxEta.
End ErasureAppFO.
End GuardApp.
