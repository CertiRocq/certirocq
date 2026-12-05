(** * Proof fields of the first-order values of [fo_table.v] are erasable proofs

    [fo_den_pval], stated with [erasure_fo_exact.fo_pval]: apart from [fo_table.v], so that
    the table (used by the compiler) does not depend on [erasure_fo_exact.v]. *)

From Stdlib Require Import Program ssreflect ssrbool List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.Utils Require Import MRRelations.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive
  PCUICReduction PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICClosed PCUICClosedTyp
  PCUICReflect PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICTyping PCUICGlobalEnv PCUICInversion PCUICGeneration
  PCUICConfluence PCUICConversion PCUICContextSubst PCUICSubstitution
  PCUICCumulativity PCUICSR PCUICSafeLemmata
  PCUICValidity PCUICPrincipality PCUICElimination
  PCUICOnFreeVars PCUICWellScopedCumulativity PCUICSN PCUICClassification
  PCUICArities PCUICSpine PCUICInductives PCUICInductiveInversion PCUICFirstorder PCUICFirstorderGen.
From MetaRocq.PCUIC Require PCUICWcbvEval PCUICContexts.
From MetaRocq.ErasurePlugin Require ErasureCorrectness.
From MetaRocq.ErasurePlugin Require Import ErasureFirstorderGen.
From CertiRocq.Compiler Require Import fo_sig fo_table.
From CertiRocq.Compiler Require erasure_fo_exact.

Import ListNotations.

Section SpecMain.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

  (** Proof fields of such values are erasable proofs. *)
  Theorem fo_den_pval {wfe : wf_ext Σ} sig :
    sig_sound Σ sig -> sig_closed_gen sig ->
    forall t, firstorder_value_gen Σ t -> PCUICWcbvEval.value Σ t ->
    forall T k, Σ ;;; [] |- t : T -> fo_den Σ T k ->
    isSome (sig_lookup sig k) ->
    erasure_fo_exact.fo_pval Σ t.
  Proof.
    move=> hsound hcl t hv. pattern t. apply: (firstorder_value_gen_inds Σ _ _ t hv) => {t hv}.
    move=> i0 n ui args mdecl0 idecl0 cdecl0 hd0 hlen _ IH hprop _ hval T k hty hden hk.
    have hvals : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) args.
    { have hall : All (PCUICWcbvEval.value Σ) args by exact: PCUICWcbvEval.value_mkApps_values hval _.
      elim: hall => [|x l hx _ IHl]; constructor => //; by sq. }
    destruct (fo_den_inv _ _ _ hty hden) as [i [u [targs [mdecl [pars [-> [[hty'] [hfo [hl hpars]]]]]]]]].
    move: hk. case hcs: sig_lookup => [cs|] // _.
    have he := hsound _ _ hcs.
    have hok := entry_of_ok _ _ _ _ _ he hl.
    destruct (fo_den_construct _ _ _ _ _ _ _ _ _ hty' hfo hl hpars hok) as [idecl [cdecl [<- [hd hF]]]].
    have hnp : ErasureCorrectness.pcuic_lookup_inductive_pars Σ i0 = Some (ind_npars mdecl).
    { by rewrite /ErasureCorrectness.pcuic_lookup_inductive_pars hl. }
    unshelve epose proof (hd0' := declared_constructor_to_gen hd0); eauto.
    destruct hd0' as [[d01 _] _]. red in d01.
    move: (hl). rewrite d01 => [[e0]]. subst mdecl0.
    apply: (erasure_fo_exact.fo_pval_C _ i0 n ui args (ind_npars mdecl)) => //; first lia.
    unshelve epose proof (hd' := declared_constructor_to_gen hd); eauto.
    destruct hd' as [[_ d2] d3].
    move: he. rewrite /entry_of hl d2 (hok _ d2) => [[ecs]].
    set fc := mk_fo_ctor (cstr_name cdecl)
      (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0 (List.rev (cstr_args cdecl))).
    have hctor : sig_ctor sig (FoTy i0 pars) n = Some fc.
    { by rewrite /sig_ctor hcs -ecs nth_error_map d3. }
    have hin : forall J, In J (fc_args fc) -> J = FoErased \/ exists cs, sig_lookup sig J = Some cs.
    { move=> J hJ. exact: (sig_closed_gen_spec _ _ _ _ _ hcl hctor hJ). }
    have hvs : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) (skipn (ind_npars mdecl) args).
    { exact: Forall_skipn hvals. }
    rewrite /fc /= in hin. move: hF IH hin hvs.
    generalize (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0
      (List.rev (cstr_args cdecl))) => ks.
    generalize (skipn (ind_npars mdecl) args) => xs hF.
    elim: hF => [|J a l l' [F [[htF] hdF]] _ IHl] hP hin hvs /=; constructor.
    - case: hdF => [hdF|[_ [s' [[hs'] hps]]]].
      + move/Forall_cons_iff: hP => [[herased|ha] _]; move/Forall_cons_iff: hvs => [[hva] _].
        * exfalso. have hg := firstorder_value_gen_spec (wfΣ := wfΣ) (wfe := wfe) a F htF hva
            (fo_den_type_inst _ _ hdF).
          by rewrite (firstorder_value_gen_not_erased _ hg) in herased.
        * right. apply: (ha hva _ _ htF hdF).
          case: (hin J (or_introl eq_refl)) => [eJ|[cs' ->]] //.
          by case: (fo_den_not_erased _ _ hdF eJ).
      + left. split; last exact: (proof_fo_erased (wfΣ := wfΣ) (wfe := wfe) _ _ _ htF hs' hps).
        constructor. exists F. split; [exact htF|]. right. exists s'. split; [exact hs'|exact hps].
    - move/Forall_cons_iff: hP => [_ hP]; move/Forall_cons_iff: hvs => [_ hvs].
      apply: IHl => // J' h. apply: hin. by right.
  Qed.
End SpecMain.
