(** * CertiRocq's passes after MetaRocq's erasure pipeline on first-order values

    [certirocq_post_metarocq_pipeline] maps a first-order value to its unboxing, for any choice
    of the λ□ optimisations of MetaRocq ([certirocq_optimizations]), without the unsafe passes.
    The optimisations change the value only up to relations that are the identity on
    first-order values (MetaRocq's [EOptimizationsFirstorder]), and they keep the inductive
    types ([same_inductives]), which decide the unboxing of the constructors.

    The proof follows the value through the passes with MetaRocq's triples
    ([OptimizationsFirstorder.fo_triple]): its representation after unboxing, a tree of
    constructors, is then left unchanged by the later passes. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames BasicAst Transform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram EGlobalEnv EFirstorder.
From MetaRocq.Erasure Require EWcbvEval EUnboxing EEnvMap EConstantsToValues EImplementBox
  EImplementLazyForce ECoInductiveToInductive.
From MetaRocq.Erasure.Optimizations Require Import EExtraFlags EInstanceSpecialize ECommonSubexpr
  ELboxOpts ELboxOptsWf ELiftConstants EOptimizationsFirstorder.
From MetaRocq.Erasure.Optimizations Require EBetaCorrect.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From MetaRocq.ErasurePlugin.transforms Require Import Optimizations OptimizationsFirstorder.
From MetaRocq.ErasurePlugin.transforms Require RebuildWfEnv Unboxing ConstsToValues
  ImplementLazyForce ImplementBox.
From CertiRocq Require Import metarocq_pipeline recursor_inlining.


Import ErasureFirstorder (unbox_fo, is_unboxable_ctor).

(** ** Unboxing in environments with the same inductive types *)

Lemma is_unboxable_ctor_same_inductives Σ Σ' ind c mdecl :
  same_inductives Σ Σ' -> lookup_minductive Σ (inductive_mind ind) = Some mdecl ->
  is_unboxable_ctor Σ ind c = is_unboxable_ctor Σ' ind c.
Proof.
  intros hs hl. destruct c as [|c] => //=.
  rewrite /lookup_constructor /lookup_inductive hl (hs _ _ hl). reflexivity.
Qed.

Lemma unbox_fo_same_inductives Σ Σ' t :
  same_inductives Σ Σ' -> firstorder_evalue_block Σ t -> unbox_fo Σ t = unbox_fo Σ' t.
Proof.
  intros hs. induction 1 using firstorder_evalue_block_elim. rename H into hl, H1 into IH.
  destruct (lookup_constructor_pars_args_minductive _ _ _ _ hl) as [m hm].
  cbn. rewrite (is_unboxable_ctor_same_inductives _ _ i n m hs hm).
  have -> : map (unbox_fo Σ) args = map (unbox_fo Σ') args.
  { clear -IH. induction IH; cbn; congruence. }
  destruct is_unboxable_ctor => //. destruct args as [|a [|]] => //. now inversion IH.
Qed.

Lemma lookup_minductive_map_snd (f : global_decl -> global_decl) Σ kn :
  (forall d, match d, f d with
    | InductiveDecl m, InductiveDecl m' => m' = m
    | ConstantDecl _, ConstantDecl _ => True
    | _, _ => False
    end) ->
  lookup_minductive (map (on_snd f) Σ) kn = lookup_minductive Σ kn.
Proof.
  intros hf. rewrite /lookup_minductive ECoInductiveToInductive.lookup_env_map_snd.
  destruct (lookup_env Σ kn) as [d|] => //=. move: (hf d).
  case: d => [c|m] /=; case: (f _) => //= ? -> //.
Qed.

(** ** The value through the passes *)

(** The value [w] in a program, first-order in its environment, which has the inductive types
    of [Σ0] *)
Definition fo_si (Σ0 : global_declarations) (w : term) (p : eprogram) (v : term) : Prop :=
  v = w /\ fo_block_value p.1 w /\ same_inductives Σ0 p.1.

(** A pass that keeps first-order values and inductive types *)
Lemma fo_triple_si {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.self_transform _ _ (eval_eprogram wfl) (eval_eprogram wfl)) Σ0 w :
  (forall p (pr : Transform.pre o p) v v', eval_eprogram wfl p v -> fo_block_value p.1 v ->
     eval_eprogram wfl (Transform.transform o p pr) v' ->
     Transform.obseq o p pr (Transform.transform o p pr) v v' ->
     v' = v /\ same_inductives p.1 (Transform.transform o p pr).1) ->
  fo_triple o (fo_si Σ0 w) (fo_si Σ0 w).
Proof.
  intros H. apply fo_triple_obseq.
  intros p pr v v' ev [-> [Hfo Hsi]] ev' Hobs.
  destruct (H p pr w v' ev Hfo ev' Hobs) as [-> Hsame].
  split; [reflexivity|split].
  - now eapply fo_block_value_same_inductives.
  - now eapply same_inductives_trans.
Qed.

Section Passes.
  Context (Σ0 : global_declarations) (w : term).

  (** The optimisations (see [OptimizationsFirstorder], which forgets the inductive types) *)

  Lemma si_specialize_instances :
    fo_triple specialize_instances_rebuild_transformation (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    eapply (fo_triple_compose _ _ _ _
      (fun p v => fo_si Σ0 w (EEnvMap.GlobalContextMap.global_decls p.1, p.2) v)).
    - apply fo_triple_obseq. cbn. now intros [Σ t] pr v v' _ Hv _ <-.
    - apply fo_triple_obseq. intros p pr v v' _ [-> [Hfo Hsi]] _ Hobs.
      cbn in Hobs. unfold spec_rel in Hobs.
      have [-> hsame] : v' = w /\ same_inductives (EEnvMap.GlobalContextMap.global_decls p.1)
        (Transform.transform specialize_instances_env_transformation p pr).1.
      { destruct Hfo as [Hfo' _]. split; [now eapply firstorder_gchain|].
        exact (same_inductives_gchain _ _ _ _ Hobs). }
      split; [reflexivity|split].
      + now eapply fo_block_value_same_inductives.
      + now eapply same_inductives_trans.
  Qed.

  Lemma si_cse efl wfl : fo_triple (cse_transformation efl wfl) (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. cbn. intros p pr v v' _ _ _ ->.
    split; auto. apply same_inductives_cse.
  Qed.

  Lemma si_iota : fo_triple iota_transformation (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. intros p pr v v' ev [Hfo _] ev' _. split.
    - exact (iota_fo _ _ _ _ pr (Transform.correctness iota_transformation p pr) Hfo ev ev').
    - apply same_inductives_optimize_env.
  Qed.

  Lemma si_case_id : fo_triple case_id_transformation (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. intros p pr v v' ev [Hfo _] ev' _. split.
    - exact (case_id_fo _ _ _ _ pr (Transform.correctness case_id_transformation p pr) Hfo ev ev').
    - apply same_inductives_optimize_env.
  Qed.

  Lemma si_lbox_opts o : fo_triple (lbox_opts_transformation o) (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. intros p pr v v' ev [Hfo _] ev' _. split.
    - exact (lbox_opts_fo o _ _ _ _ pr (Transform.correctness (lbox_opts_transformation o) p pr) Hfo ev ev').
    - apply same_inductives_optimize_env.
  Qed.

  Lemma si_lift_constants efl wfl :
    fo_triple (lift_constants_transformation efl wfl) (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. cbn. intros p pr v v' _ [Hfo _] [ev'] Hobs. split.
    - eapply firstorder_lift_rel; tea. now eapply EWcbvEval.eval_to_value.
    - now apply same_inductives_lift_program.
  Qed.

  Lemma si_optimize opts :
    fo_triple (optimize_transforms (certirocq_optimizations opts)) (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    unfold optimize_transforms. cbv zeta.
    repeat match goal with
    | |- fo_triple (Transform.compose _ _ _) _ _ => eapply (fo_triple_compose _ _ _ _ (fo_si Σ0 w))
    end.
    all: first
      [ apply fo_triple_optional_off; reflexivity
      | apply fo_triple_optional; [now auto|];
        first [ apply si_specialize_instances | apply si_cse | apply si_iota | apply si_case_id
              | apply si_lbox_opts | apply si_lift_constants ] ].
  Qed.

  (** CertiRocq's passes *)

  Lemma si_consts efl wfl h1 h2 h3 :
    fo_triple (@ConstsToValues.consts_to_values_transformation efl wfl h1 h2 h3)
      (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. cbn. intros p pr v v' _ [Hfo _] _ ->. split.
    - now eapply ErasureFirstorder.consts_to_values_tree.
    - apply same_inductives_eq => kn.
      rewrite /EConstantsToValues.consts_to_values_env /EConstantsToValues.consts_to_values_decl.
      apply lookup_minductive_map_snd. by case.
  Qed.

  Lemma si_lazy efl h1 h2 h3 h4 h5 b :
    fo_triple (@ImplementLazyForce.implement_lazy_force_transformation efl h1 h2 h3 h4 h5 b)
      (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. cbn. intros p pr v v' _ [Hfo _] _ ->. split.
    - now eapply ErasureFirstorder.implement_lazy_force_tree.
    - apply same_inductives_implement_lazy_force.
  Qed.

  Lemma si_box efl h1 h2 h3 h4 h5 b :
    fo_triple (@ImplementBox.implement_box_transformation efl h1 h2 h3 h4 h5 b)
      (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. cbn. intros p pr v v' _ [Hfo _] _ ->. split.
    - now eapply ErasureFirstorder.implement_box_tree.
    - apply same_inductives_implement_box.
  Qed.

  (** β-reduction keeps first-order values, by [firstorder_Gv], and the inductive types *)
  Lemma si_betared efl hasapp :
    fo_triple (@EBetaCorrect.betared_transformation efl hasapp) (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. cbn. intros p pr v v' _ [Hfo _] _ Hobs. split.
    - exact (firstorder_Gv _ _ _ _ _ Hfo Hobs).
    - apply same_inductives_eq => kn.
      rewrite /lookup_minductive EBetaCorrect.lookup_env_betared.
      by case: lookup_env => [[]|].
  Qed.

  (** The inlining of the recursors keeps first-order values, which have no constants, and the
      inductive types *)
  Lemma si_recursors efl wfl excluded hApp hBox :
    fo_triple (recursor_inlining_transformation efl wfl excluded hApp hBox)
      (fo_si Σ0 w) (fo_si Σ0 w).
  Proof.
    apply fo_triple_si. intros p pr v v' _ [Hfo _] _ Hobs. cbn [Transform.obseq
      recursor_inlining_transformation] in Hobs. subst v'. split.
    - exact (recursor_inlining_firstorder excluded p v Hfo).
    - apply same_inductives_eq => kn. apply recursor_inlining_minductive.
  Qed.
End Passes.

(** ** Unboxing *)

(** The first-order value [w] of the input *)
Definition fo_in (w : term) (p : eprogram) (v : term) : Prop := v = w /\ fo_block_value p.1 w.

Definition fo_in_env (w : term) (p : eprogram_env) (v : term) : Prop :=
  v = w /\ fo_block_value (EEnvMap.GlobalContextMap.global_decls p.1) w.

(** After unboxing: [w] unboxed in an environment [Σu] whose inductive types are kept *)
Definition fo_unboxed (w : term) (p : eprogram) (v : term) : Prop :=
  exists Σu, firstorder_evalue_block Σu w /\ fo_si Σu (unbox_fo Σu w) p v.

Lemma fo_unboxed_value w p v : fo_unboxed w p v -> v = unbox_fo p.1 w.
Proof.
  intros (Σu & hfo & -> & _ & hs). exact (unbox_fo_same_inductives _ _ _ hs hfo).
Qed.

Lemma fo_triple_unboxed {wfl : EWcbvEval.WcbvFlags}
  (o : Transform.self_transform _ _ (eval_eprogram wfl) (eval_eprogram wfl)) w :
  (forall Σ0 w', fo_triple o (fo_si Σ0 w') (fo_si Σ0 w')) ->
  fo_triple o (fo_unboxed w) (fo_unboxed w).
Proof.
  intros H p pr v ev (Σu & hfo & hsi).
  destruct (H Σu _ p pr v ev hsi) as (v' & ev' & hsi').
  exists v'. split; [exact ev'|]. exists Σu. now split.
Qed.

Lemma si_rebuild {wfl : EWcbvEval.WcbvFlags} {efl : EEnvFlags} b b' w :
  fo_triple (RebuildWfEnv.rebuild_wf_env_transform (fl := wfl) (efl := efl) b b')
    (fo_in w) (fo_in_env w).
Proof. apply fo_triple_obseq. cbn. intros p pr v v' _ Hv _ <-. exact Hv. Qed.

Lemma si_unbox efl wfl ha hc hp hl hcp hcb w :
  fo_triple (@Unboxing.unbox_transformation efl wfl ha hc hp hl hcp hcb)
    (fo_in_env w) (fo_unboxed w).
Proof.
  apply fo_triple_obseq. cbn. intros p pr v v' _ [-> [Hfo Hind]] _ ->.
  have hs := same_inductives_unbox_env p.1.
  exists (EEnvMap.GlobalContextMap.global_decls p.1). split; [exact Hfo|].
  rewrite (ErasureFirstorder.unbox_tree p.1 _ w Hfo).
  split; [reflexivity|split; [|exact hs]].
  apply fo_block_value_same_inductives with (EEnvMap.GlobalContextMap.global_decls p.1);
    [exact hs|].
  split; [now apply ErasureFirstorder.unbox_fo_tree|]. sq. now apply unbox_fo_ind_value.
Qed.

(** ** The post-erasure pipeline *)

Lemma post_pipeline_fo_triple econf opts w :
  inductives_extraction (enable_unsafe econf) = false ->
  fo_triple (certirocq_post_metarocq_pipeline econf opts) (fo_in w) (fo_unboxed w).
Proof.
  destruct econf as [[? extr ?] ? ? ? ? ?]. intros hunsafe. cbn in hunsafe. subst extr.
  rewrite /certirocq_post_metarocq_pipeline. cbv zeta.
  eapply fo_triple_compose; [|apply fo_triple_unboxed => Σ0 w'; apply si_box].
  eapply fo_triple_compose; [|apply fo_triple_unboxed => Σ0 w'; apply si_lazy].
  eapply fo_triple_compose; [|apply fo_triple_unboxed => Σ0 w'; apply si_consts].
  eapply fo_triple_compose; [|apply fo_triple_unboxed => Σ0 w'; apply si_optimize].
  eapply fo_triple_compose; [|apply fo_triple_unboxed => Σ0 w'; apply si_betared].
  eapply fo_triple_compose; [|apply fo_triple_unboxed => Σ0 w'; apply si_betared].
  eapply fo_triple_compose;
    [|apply fo_triple_unboxed => Σ0 w'; apply fo_triple_optional; [now auto|apply si_recursors]].
  eapply fo_triple_compose; [|apply fo_triple_optional_off; reflexivity].
  eapply fo_triple_compose; [|apply si_unbox].
  apply si_rebuild.
Qed.

(** Without unsafe passes, and for any λ□ optimisations, [certirocq_post_metarocq_pipeline]
    maps a first-order value to its unboxing. *)
Lemma post_pipeline_firstorder econf opts (p : eprogram) pr v :
  inductives_extraction (enable_unsafe econf) = false ->
  eval_eprogram final_wcbv_flags p v ->
  fo_block_value p.1 v ->
  exists v',
    eval_eprogram final_wcbv_flags (Transform.transform (certirocq_post_metarocq_pipeline econf opts) p pr) v' /\
    v' = unbox_fo (Transform.transform (certirocq_post_metarocq_pipeline econf opts) p pr).1 v.
Proof.
  intros hu ev hfo.
  destruct (post_pipeline_fo_triple econf opts v hu p pr v ev (conj eq_refl hfo))
    as (v' & ev' & hv').
  exists v'. split; [exact ev'|]. exact (fo_unboxed_value _ _ _ hv').
Qed.
