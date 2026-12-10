(** * Readback of the values of CertiRocq's pipeline

    [certirocq_readback] reads back the LambdaANF value computed by the program that
    [CertiRocq_pipeline] produces, as a PCUIC term of the expected type [T]: it decodes the
    constructor tags ([readback_val]), then puts back the parameters and the constructors
    unboxed by the pipeline ([readback_unboxed_at]).

    [CertiRocq_pipeline_readback] shows that, for programs computing values of first-order
    inductive types, it gives back the value of the source program, as
    [CertiRocq_pipeline_firstorder] does for [fo_value_ref], with the same restrictions:
    the verified passes of the untyped erasure. The readback puts back the constructors
    that the inductive mapping of the options reorders ([erased_readback_mapping_ok]). The
    value must have its expected type syntactically ([fo_value_unbox]), as in MetaRocq's
    [verified_erasure_pipeline_readback]. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Transform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram EFirstorder.
From MetaRocq.Erasure Require EGlobalEnv EReorderCstrs.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.Template Require Typing AstUtils.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.bounds.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness readback
  readback_unbox readback_raw erasure_inductives template_reorder.
From CertiRocq Require Export readback_defs.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.

(** [certirocq_readback] reads back the LambdaANF value computed by the compilation of [p]
    ([readback_defs.v]) *)

(** The map of constructor tags is injective *)
Lemma erased_tag_map_inj (o : Options) (p : Ast.Env.program) hwt hmap :
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  inj_conIdMap (erased_tag_map o p hwt hmap).
Proof.
  intros [hwfg _]. exact (convert_env_inj _ _ _ (wf_env_inductive _ hwfg)).
Qed.

(** ** The inductive mapping *)

(** The readback inverts the reordering of the constructors by the inductive mapping:
    the mapping is invertible on the constructors of the source, since it is well-formed,
    and the inductive types whose constructors are unboxed have one constructor, which
    does not move. The shapes of the inductive types ([erased_program_shape]) relate the
    erased program to the source. *)

Lemma pcuic_shape_constructor Σ ind n mdecl idecl cdecl :
  PCUICAst.lookup_constructor Σ ind n = Some (mdecl, idecl, cdecl) ->
  exists sh l, pcuic_shape Σ (inductive_mind ind) = Some sh /\
    nth_error sh (inductive_ind ind) = Some l /\ n < #|l|.
Proof.
  rewrite /PCUICAst.lookup_constructor /PCUICAst.PCUICLookup.lookup_constructor_gen
    /PCUICAst.PCUICLookup.lookup_inductive_gen
    /PCUICAst.PCUICLookup.lookup_minductive_gen /pcuic_shape.
  destruct PCUICAst.PCUICEnvironment.lookup_env as [[|mib]|] => //=.
  destruct nth_error as [oib|] eqn:hi => //=.
  destruct (nth_error (PCUICAst.PCUICEnvironment.ind_ctors oib) n) eqn:hc => //= _.
  eexists _, _. split; [reflexivity|]. rewrite nth_error_map hi /=. split; [reflexivity|].
  rewrite length_map. exact (nth_error_Some_length hc).
Qed.

Lemma erased_shape_constructor Σ ind c mdecl idecl cdecl :
  EGlobalEnv.lookup_constructor Σ ind c = Some (mdecl, idecl, cdecl) ->
  exists sh, erased_shape Σ (inductive_mind ind) = Some sh /\
    nth_error sh (inductive_ind ind) = Some (map EAst.cstr_nargs (EAst.ind_ctors idecl)).
Proof.
  move=> /OptimizeCorrectness.lookup_ctor_lookup_env [hl hi].
  rewrite /erased_shape hl. eexists. split; [reflexivity|]. by rewrite nth_error_map hi.
Qed.

Lemma template_shape_inductive Σ ind sh l :
  template_shape Σ (inductive_mind ind) = Some sh ->
  nth_error sh (inductive_ind ind) = Some l ->
  exists mib oib, Ast.lookup_inductive Σ ind = Some (mib, oib) /\
    #|Ast.Env.ind_ctors oib| = #|l|.
Proof.
  rewrite /template_shape /Ast.lookup_inductive /Ast.lookup_inductive_gen
    /Ast.lookup_minductive_gen.
  destruct Ast.Env.lookup_env as [[|mib]|] => //= [= <-].
  rewrite nth_error_map. destruct nth_error as [oib|] => //= [= <-].
  exists mib, oib. by rewrite length_map.
Qed.

Lemma original_ordinal_ordinal Σ m ind n mib oib :
  wf_template_inductives_mapping Σ m ->
  Ast.lookup_inductive Σ ind = Some (mib, oib) ->
  n < #|Ast.Env.ind_ctors oib| ->
  original_ordinal m ind (EReorderCstrs.lookup_constructor_ordinal m ind n) = n.
Proof.
  intros hwf hl hn.
  rewrite /original_ordinal /EReorderCstrs.lookup_constructor_ordinal.
  destruct (EReorderCstrs.lookup_inductive_assoc m ind) as [[na tags]|] eqn:ha.
  2:{ have -> : EReorderCstrs.lookup_constructor_mapping m ind n = None
        by rewrite /EReorderCstrs.lookup_constructor_mapping ha.
      reflexivity. }
  have -> : EReorderCstrs.lookup_constructor_mapping m ind n = EReorderCstrs.new_tag tags n
    by rewrite /EReorderCstrs.lookup_constructor_mapping ha.
  have /andP [hlen hwft] := lookup_inductive_assoc_wf_template _ _ _ _ _ _ _ hwf ha hl.
  have hlen' := eqb_eq _ _ hlen.
  destruct (EReorderCstrs.new_tag tags n) as [k|] eqn:hk.
  - by rewrite (EReorderCstrs.new_tag_spec _ _ _ hk).
  - have := EReorderCstrs.find_tag_wf _ _ hwft hk. lia.
Qed.

Lemma ordinal_single_constructor m ind na t :
  EReorderCstrs.lookup_inductive_assoc m ind = Some (na, [t]) ->
  EReorderCstrs.lookup_constructor_ordinal m ind 0 = 0.
Proof.
  move=> ha. rewrite /EReorderCstrs.lookup_constructor_ordinal.
  have -> : EReorderCstrs.lookup_constructor_mapping m ind 0 = EReorderCstrs.new_tag [t] 0
    by rewrite /EReorderCstrs.lookup_constructor_mapping ha.
  rewrite /EReorderCstrs.new_tag /=. by case: eqb.
Qed.

Lemma ordinal_unmapped m ind c :
  EReorderCstrs.lookup_inductive_assoc m ind = None ->
  EReorderCstrs.lookup_constructor_ordinal m ind c = c.
Proof.
  move=> ha. rewrite /EReorderCstrs.lookup_constructor_ordinal.
  have -> : EReorderCstrs.lookup_constructor_mapping m ind c = None
    by rewrite /EReorderCstrs.lookup_constructor_mapping ha.
  reflexivity.
Qed.

Lemma erased_readback_mapping_ok (o : Options) (p : Ast.Env.program) hwt hmap :
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  readback_mapping_ok (pcuic_env p) (erased_program o p hwt hmap).1
    (Pipeline_utils.inductives_mapping o).
Proof.
  intros htyped hunsafe. split.
  - intros ind n mdecl idecl cdecl hl.
    destruct (pcuic_shape_constructor _ _ _ _ _ _ hl) as (sh & l & hsh & hi & hn).
    destruct (template_shape_inductive p.1 ind sh l (pcuic_shape_trans _ _ _ hsh) hi)
      as (mib & oib & hli & hlen).
    apply (original_ordinal_ordinal p.1 _ _ _ mib oib hmap hli). lia.
  - (* the unboxed inductive has one constructor in the erased program, so in the source *)
    intros ind. rewrite /ErasureFirstorder.is_unboxable_ctor.
    destruct EGlobalEnv.lookup_constructor as [[[mdecl idecl] cdecl]|] eqn:hc => //.
    move=> /andP [h1 _]. have h1' := eqb_eq _ _ h1.
    destruct (erased_shape_constructor _ _ _ _ _ _ hc) as (sh & hsh & hi).
    have := erased_program_shape o p hwt hmap _ _ htyped hunsafe hsh.
    rewrite template_shape_reorder.
    destruct (template_shape p.1 (inductive_mind ind)) as [sh0|] eqn:hsh0 => //= [= hsh'].
    subst sh. move: hi. rewrite /reorder_shape nth_error_mapi.
    destruct (nth_error sh0 (inductive_ind ind)) as [l0|] eqn:hl0 => //= [= hl].
    destruct (template_shape_inductive p.1 ind sh0 l0 hsh0 hl0) as (mib & oib & hli & hlen).
    move: hl. rewrite /reorder_brs. destruct ind as [kn i]. cbn [inductive_mind inductive_ind] in *.
    destruct (EReorderCstrs.lookup_inductive_assoc _ _) as [[na tags]|] eqn:ha.
    + have /andP [htags _] := lookup_inductive_assoc_wf_template _ _ _ _ _ _ _ hmap ha hli.
      have htags' := eqb_eq _ _ htags.
      move=> hl. have := f_equal (@length _) hl.
      rewrite EReorderCstrs.reorder_list_length; [|lia]. rewrite length_map h1' => htl.
      have ht1 : #|tags| = 1 by lia.
      destruct tags as [|t [|]] => //=.
      exact (ordinal_single_constructor _ _ _ _ ha).
    + intros _. exact (ordinal_unmapped _ _ _ ha).
Qed.

(** ** The readback *)

(** The program compiled by [CertiRocq_pipeline] computes a value that reads back to the
    value of the source program *)
Theorem CertiRocq_pipeline_readback (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w i u args
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o))
  (T : PCUICAst.term) :
  (* We use the ANF translation, and do not register primitives *)
  direct o = true ->
  (* The erased program has no axioms nor primitive arrays *)
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  (* Only the verified erasure passes are used *)
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  (* The source program computes a value of a first-order inductive type *)
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.mkApps (Ast.tInd i u) args) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
  exists r w',
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') /\
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      (* The value has the expected type [T] *)
      fo_value_unbox (pcuic_env p) (erased_program o p hwt hmap).1 T (pcuic_term p v) ->
      exists v_tgt c t,
        @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
          (Res v_tgt) t /\
        (* The readback succeeds with enough fuel, and gives the value of the source *)
        (exists fuel, certirocq_readback o p hwt hmap T fuel v_tgt = Some (pcuic_term p v)) /\
        (forall fuel x, certirocq_readback o p hwt hmap T fuel v_tgt = Some x ->
          x = pcuic_term p v).
Proof.
  intros hdirect hwf htyped hunsafe hax hty hfo.
  destruct (CertiRocq_pipeline_total_correct next_id dbg o p w hwt hmap hdirect hwf)
    as (r & w' & hrun & hcorr).
  exists r, w'. split => // v hev hat.
  destruct (hcorr v hev) as (v_er & v_tgt & c & t & _ & hev_er & hev_tgt & hv).
  destruct (erasure_obseq_firstorder o p hwt hmap i u args v v_er htyped hunsafe hax hty hfo
              hev hev_er)
    as [[Σw htree] ->].
  exists v_tgt, c, t. split => //.
  (* The tags *)
  have hrb := readback_val_obs_val _ (erased_tag_map_inj o p hwt hmap hwf) _ _
    (ErasureFirstorder.unbox_fo_tree _ _ _ htree) _ hv.
  rewrite /certirocq_readback hrb.
  (* The parameters and the unboxed constructors *)
  have hm := erased_readback_mapping_ok o p hwt hmap htyped hunsafe.
  split.
  - destruct (readback_unboxed_at_compile _ _ _ hm _ _ hat) as [n hn].
    exists n. exact (hn n (le_n n)).
  - intros fuel x. exact (readback_unboxed_at_sound _ _ _ hm _ _ _ _ hat).
Qed.

(** ** Readback of the values in memory *)

(** [certirocq_readback_raw] reads back the value in the memory of the compiled program,
    with the table of constructors [erased_cenv] ([readback_defs.v]) *)

(** The program compiled by [CertiRocq_pipeline] computes a value whose representations in
    memory read back to the value of the source program *)
Theorem CertiRocq_pipeline_readback_raw (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w i u args
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o))
  (T : PCUICAst.term) :
  direct o = true ->
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.mkApps (Ast.tInd i u) args) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
  exists r w',
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') /\
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      fo_value_unbox (pcuic_env p) (erased_program o p hwt hmap).1 T (pcuic_term p v) ->
      exists v_tgt c t,
        @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
          (Res v_tgt) t /\
        forall rv, raw_rep (erased_cenv o p hwt hmap) v_tgt rv ->
          (exists fuel, certirocq_readback_raw o p hwt hmap T fuel rv = Some (pcuic_term p v)) /\
          (forall fuel x, certirocq_readback_raw o p hwt hmap T fuel rv = Some x ->
            x = pcuic_term p v).
Proof.
  intros hdirect hwf htyped hunsafe hax hty hfo.
  destruct (CertiRocq_pipeline_total_correct next_id dbg o p w hwt hmap hdirect hwf)
    as (r & w' & hrun & hcorr).
  exists r, w'. split => // v hev hat.
  destruct (hcorr v hev) as (v_er & v_tgt & c & t & _ & hev_er & hev_tgt & hv).
  destruct (erasure_obseq_firstorder o p hwt hmap i u args v v_er htyped hunsafe hax hty hfo
              hev hev_er)
    as [[Σw htree] ->].
  exists v_tgt, c, t. split => // rv hrep.
  have hwf_east : wf_env_east (erased_ienv o p hwt hmap)
    by destruct hwf as [hwfg _]; exact (wf_env_inductive _ hwfg).
  have hraw := raw_of_obs_val _ _ _ _ _ hwf_east (ErasureFirstorder.unbox_fo_tree _ _ _ htree)
    _ _ hv hrep.
  have hm := erased_readback_mapping_ok o p hwt hmap htyped hunsafe.
  destruct (readback_raw_at_correct _ _ _ _ hm _ _ _ hat hraw) as [[n hn] hsound].
  split; [exists n; exact (hn n (le_n n))|exact hsound].
Qed.

(** ** For the plugins *)

(** [firstorder_value_type], [readback_retry] and [certirocq_readback_template]: see
    [readback_defs.v] *)

Lemma readback_retry_spec {A} (f : nat -> option A) fuel tries x :
  readback_retry f fuel tries = Some x -> exists fuel', f fuel' = Some x.
Proof.
  induction tries in fuel |- *; cbn; destruct (f fuel) eqn:hf; intros h;
    try (injection h as <-; now exists fuel); try discriminate.
  now apply IHtries in h.
Qed.

(** [certirocq_readback_template] gives, when it succeeds, the value of the source program *)
Corollary certirocq_readback_template_sound o p hwt hmap (T : Ast.term) r v_tgt v x :
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  fo_value_unbox (pcuic_env p) (erased_program o p hwt hmap).1 (pcuic_term p T) (pcuic_term p v) ->
  let im := Pipeline_utils.inductives_mapping o in
  obs_val (erased_tag_map o p hwt hmap)
    (compile_unboxed (pcuic_env p) (erased_program o p hwt hmap).1 im (pcuic_term p v)) v_tgt ->
  firstorder_evalue_block (erased_program o p hwt hmap).1
    (compile_unboxed (pcuic_env p) (erased_program o p hwt hmap).1 im (pcuic_term p v)) ->
  raw_rep (erased_cenv o p hwt hmap) v_tgt r ->
  certirocq_readback_template o p hwt hmap T r = Some x ->
  x = PCUICToTemplate.trans (pcuic_term p v).
Proof.
  intros htyped hunsafe hwf hat im hv hfo hrep.
  have hm := erased_readback_mapping_ok o p hwt hmap htyped hunsafe.
  rewrite /certirocq_readback_template.
  destruct readback_retry eqn:hr => //= [= <-].
  apply readback_retry_spec in hr as [fuel hr].
  have hwf_east : wf_env_east (erased_ienv o p hwt hmap)
    by destruct hwf as [hwfg _]; exact (wf_env_inductive _ hwfg).
  have hraw := raw_of_obs_val _ _ _ _ _ hwf_east hfo _ _ hv hrep.
  by rewrite (proj2 (readback_raw_at_correct _ _ _ _ hm _ _ _ hat hraw) _ _ hr).
Qed.
