(** * End-to-end correctness of [CertiRocq_pipeline]

    This file states and proves the correctness of [CertiRocq_pipeline] (see [pipeline.v]), the
    part of CertiRocq's compiler going from a MetaRocq Template program to LambdaANF, in its
    direct-style (ANF) configuration. It composes:

    - the correctness of MetaRocq's erasure pipeline followed by CertiRocq's post-processing
      ([certirocq_erasure_pipeline], via MetaRocq's [Transform] framework);
    - the correspondence between MetaRocq's substitution-based evaluation of erased programs
      and CertiRocq's environment-based semantics [fuel_sem] ([eval_to_fuel_sem], through
      MetaRocq's step-indexed evaluation and [eval_SI_to_fuel_sem.v]);
    - the correctness of the ANF conversion ([metarocq_to_anf_correct] in [correctness.v]);
    - the correctness of the LambdaANF optimization pipeline ([anf_pipeline_whole_program_correct]
      and, when the apply pass runs, [anf_pipeline_whole_program_correct_apply] in
      [LambdaANF/toplevel_theorems.v]).

    The main theorem is [CertiRocq_pipeline_correct]: if a well-typed Template program [p]
    evaluates to a value [v], and [CertiRocq_pipeline] successfully compiles it to a LambdaANF
    program, then this program evaluates to a value [v_tgt] that has the same observable
    structure as the value computed by the erased program, which is related to [v] by the
    observational relation of MetaRocq's erasure pipeline.

    The programs must not use axioms nor primitive arrays: this is ensured by the [check_axioms]
    and [check_wellformed] passes of the pipeline, so it follows from the pipeline's success.
    Conversely, the pipeline succeeds on well-typed programs whose erasure has no axioms nor
    primitive arrays ([CertiRocq_pipeline_total]); [CertiRocq_pipeline_total_correct] combines
    both results.

    For programs computing a value of a first-order inductive type,
    [CertiRocq_pipeline_firstorder] describes the value computed by the LambdaANF program: it is
    the source value, with parameters erased, constructors reordered by the inductive mapping,
    singleton constructors unboxed and constructors mapped to their LambdaANF tags. It builds on
    MetaRocq's [ErasureFirstorder], and only covers the verified passes of the untyped erasure
    pipeline.

    [erase_program] ([pipeline.v]) takes the precondition of erasure as two proofs: the program
    is well-typed and the inductive mapping is well-formed. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From Stdlib Require Import ZArith NArith List ProofIrrelevance.
Require Import Common.Common Common.compM Common.Pipeline_utils.
Require Import ExtLib.Structures.Monad.
From MetaRocq.Common Require Import Transform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram.
From MetaRocq.Erasure Require EFirstorder.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.Utils Require Import utils.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env anf_correct
  anf_toplevel anf_scoping anf_cenv.
Require Import LambdaANF.term LambdaANF.state LambdaANF.eval LambdaANF.identifiers
  LambdaANF.term_util LambdaANF.rel_comp LambdaANF.bounds LambdaANF.apply_link.
From CertiRocq Require Import metarocq_pipeline pipeline correctness.
From CertiRocq.Compiler Require Export post_pipeline_fo.
From CertiRocq.Compiler Require Export pipeline_defs.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC.
From MetaRocq.PCUIC Require PCUICTyping PCUICClassification PCUICFirstorder.
From MetaRocq.ErasurePlugin Require ErasureCorrectness.
From MetaRocq.ErasurePlugin.transforms Require RebuildWfEnv CoInductiveToInductive Unboxing
  ConstsToValues ImplementBox ImplementLazyForce.
From MetaRocq.Template Require Typing.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From MetaRocq.ErasurePlugin.transforms Require Optimizations OptimizationsFirstorder.
From MetaRocq.ErasurePlugin Require Import CheckWellformed.
From MetaRocq.Erasure Require StepIndex.Values StepIndex.EvalStepIndex StepIndex.EvalToEvalSI.
From CertiRocq.LambdaBox_to_LambdaANF Require eval_SI_to_fuel_sem.

Import Monads.
Import MonadNotation.
Import ListNotations.
Import Transform.
Import EFirstorder (firstorder_evalue_block).
Import ErasureFirstorder (is_unboxable_ctor, unbox_fo, unbox_fo_constr, unbox_fo_tree, unbox_fo_ext, unbox_tree,
  is_unboxable_ctor_map, is_unboxable_ctor_consts_to_values, consts_to_values_tree,
  implement_lazy_force_tree, implement_box_tree, obseq_compose_inv).

(** ** Constructor environments *)

(** [cenv_extends], [fresh_ctor_tags]: see [anf_cenv.v] *)

Lemma caseConsistent_extends cenv cenv' cl t :
  cenv_extends cenv cenv' -> caseConsistent cenv cl t -> caseConsistent cenv' cl t.
Proof.
  intros hext h. induction h; econstructor; eauto.
Qed.

(** LambdaANF evaluation is preserved by extension of the constructor environment, and does not
    depend on the trace resource. *)
Lemma bstep_fuel_transfer {cenv cenv' : ctor_env} {fuel trace trace' : Type}
  {Hf : @fuel_resource fuel} {Ht : @trace_resource trace} {Ht' : @trace_resource trace'} :
  cenv_extends cenv cenv' ->
  forall rho e c r t,
    @bstep_fuel cenv fuel Hf trace Ht rho e c r t ->
    exists t', @bstep_fuel cenv' fuel Hf trace' Ht' rho e c r t'.
Proof.
  intros hext rho e c r t hev.
  set (P := fun rho e c r (_ : trace) => exists t', @bstep cenv' fuel Hf trace' Ht' rho e c r t').
  set (Q := fun rho e c r (_ : trace) => exists t', @bstep_fuel cenv' fuel Hf trace' Ht' rho e c r t').
  revert rho e c r t hev.
  apply (@bstep_fuel_ind' cenv fuel Hf trace Ht P Q); unfold P, Q; clear P Q; intros;
    repeat match goal with H : exists _, _ |- _ => destruct H end;
    try solve [eexists; econstructor; eauto using caseConsistent_extends].
Qed.

(** ** Observations *)

(** Erased values, as computed by MetaRocq's substitution-based evaluation, can be read back from
    CertiRocq's environment-based values ([fs_value_to_term]): this is the composition of
    MetaRocq's [StepIndex.Values.term_of_val] and of the inverse of
    [eval_SI_to_fuel_sem.convert_vals] (see [fs_value_to_term_convert]). *)

(** [prim_val_of_primitive_value], [fs_value_to_term]: see [pipeline_defs.v] *)

Definition is_function_value (t : EAst.term) : Prop :=
  match t with
  | EAst.tLambda _ _ | EAst.tFix _ _ => True
  | _ => False
  end.

(** The observable structure of a (closure-converted) LambdaANF value [v] with respect to an
    erased value [t]: constructors are mapped to their tags, functions to closures, and
    primitive values are preserved. *)
Inductive obs_val (tgm : conId_map) : EAst.term -> val -> Prop :=
| obs_constr ind c args tag vs :
    dcon_to_tag (dcon_of_con ind c) tgm = Some tag ->
    Forall2 (obs_val tgm) args vs ->
    obs_val tgm (EAst.tConstruct ind c args) (Vconstr tag vs)
| obs_fun t clo_tag rho fds f env :
    is_function_value t ->
    obs_val tgm t (Vconstr clo_tag [Vfun rho fds f; env])
(* a closure whose function got a second entry from the apply pass *)
| obs_fun2 t clo_tag rho fds f env g :
    is_function_value t ->
    obs_val tgm t (Vconstr clo_tag [Vfun rho fds f; env; g])
| obs_prim p :
    obs_val tgm (EAst.tPrim (prim_val_of_primitive_value p)) (Vprim p)
(* an array: the block of its default value and its elements *)
| obs_array d vs d' vs' :
    obs_val tgm d d' ->
    Forall2 (obs_val tgm) vs vs' ->
    obs_val tgm (EAst.tPrim (EPrimitive.prim_array
                               {| EPrimitive.array_default := d; EPrimitive.array_value := vs |}))
                (Vconstr array_ctor_tag (d' :: vs')).

Lemma fs_value_to_term_prim p :
  fs_value_to_term (Prim_v (prim_of_primitive_value p)) =
  EAst.tPrim (prim_val_of_primitive_value p).
Proof. now destruct p as [[] ?]. Qed.

Lemma substl_lambda l na b :
  is_function_value (ECSubst.substl l (EAst.tLambda na b)).
Proof.
  induction l in b |- *; cbn => //; apply IHl.
Qed.

Lemma substl_fix l mfix idx :
  is_function_value (ECSubst.substl l (EAst.tFix mfix idx)).
Proof.
  induction l in mfix |- *; cbn => //; apply IHl.
Qed.

Lemma obs_val_compose tgm v_src v_anf v_tgt :
  anf_toplevel.value_ref tgm v_src v_anf ->
  value_ref_cc v_anf v_tgt ->
  obs_val tgm (fs_value_to_term v_src) v_tgt.
Proof.
  induction v_src using value_ind' in v_anf, v_tgt |- *; intros h1 h2.
  - destruct dc as [ind c]. destruct v_anf; cbn in h1; try contradiction.
    destruct h1 as [htag hvs]. destruct v_tgt; cbn in h2; try contradiction.
    destruct h2 as [<- hvs']. cbn.
    constructor.
    { unfold dcon_of_con. now rewrite Nnat.N2Nat.id. }
    clear htag. revert l l0 hvs hvs'.
    induction H as [|v vs hv _ IH]; intros l1 l2 h1 h2.
    + inversion h1; subst. inversion h2; subst. apply Forall2_nil.
    + inversion h1 as [|? a ? l1' ha hl1]; subst.
      inversion h2 as [|? b ? l2' hb hl2]; subst. cbn.
      apply Forall2_cons; [|now eauto].
      eapply hv; [now apply anf_toplevel.value_ref_eq | now apply value_ref_cc_eq].
  - destruct v_anf; cbn in h1; try contradiction.
    destruct v_tgt; cbn in h2; try contradiction.
    repeat (match type of h2 with context [match ?x with _ => _ end] => destruct x end;
            try contradiction).
    constructor. apply substl_lambda.
  - destruct v_anf; cbn in h1; try contradiction.
    destruct v_tgt; cbn in h2; try contradiction.
    repeat (match type of h2 with context [match ?x with _ => _ end] => destruct x end;
            try contradiction).
    constructor. apply substl_fix.
  - destruct v_anf; cbn in h1; try contradiction.
    + destruct p as [[] ?]; cbn in h1; destruct h1; contradiction.
    + apply prim_of_primitive_value_inj in h1. subst.
      destruct v_tgt; cbn in h2; try contradiction. subst.
      rewrite fs_value_to_term_prim. constructor.
  - destruct v_anf; cbn in h1; try contradiction.
    2:{ exfalso. now apply (prim_array_neq_prim_of_primitive_value _ _ h1). }
    destruct h1 as [-> h1].
    destruct v_tgt; cbn in h2; try contradiction. destruct h2 as [<- h2].
    inversion h1 as [|? a ? l1' ha hl1]; subst. inversion h2 as [|? b ? l2' hb hl2]; subst.
    rewrite /= /EPrimitive.map_array_model /=. apply obs_array.
    { eapply IHv_src; [now apply anf_toplevel.value_ref_eq | now apply value_ref_cc_eq]. }
    clear -H hl1 hl2. revert l1' l2' hl1 hl2.
    induction H as [|v vs hv _ IH]; intros l1 l2 h1 h2.
    + inversion h1; subst. inversion h2; subst. apply Forall2_nil.
    + inversion h1 as [|? a ? l1' ha hl1]; subst.
      inversion h2 as [|? b ? l2' hb hl2]; subst. cbn.
      apply Forall2_cons; [|now eauto].
      eapply hv; [now apply anf_toplevel.value_ref_eq | now apply value_ref_cc_eq].
Qed.

(** The same with the value relation of the pipeline with the apply pass *)
Lemma obs_val_compose_ap tgm v_src v_anf v_tgt :
  anf_toplevel.value_ref tgm v_src v_anf ->
  value_ref_ap v_anf v_tgt ->
  obs_val tgm (fs_value_to_term v_src) v_tgt.
Proof.
  induction v_src using value_ind' in v_anf, v_tgt |- *; intros h1 h2.
  - destruct dc as [ind c]. destruct v_anf; cbn in h1; try contradiction.
    destruct h1 as [htag hvs]. inversion h2 as [? ? vs2 hvs'| | | |]; subst. cbn.
    constructor.
    { unfold dcon_of_con. now rewrite Nnat.N2Nat.id. }
    clear htag h2. revert l vs2 hvs hvs'.
    induction H as [|v vs hv _ IH]; intros l1 l2 h1 h2.
    + inversion h1; subst. inversion h2; subst. apply Forall2_nil.
    + inversion h1 as [|? a ? l1' ha hl1]; subst.
      inversion h2 as [|? b ? l2' hb hl2]; subst. cbn.
      apply Forall2_cons; [|now eauto].
      eapply hv; [now apply anf_toplevel.value_ref_eq | exact hb].
  - destruct v_anf; cbn in h1; try contradiction.
    inversion h2; subst; constructor; apply substl_lambda.
  - destruct v_anf; cbn in h1; try contradiction.
    inversion h2; subst; constructor; apply substl_fix.
  - destruct v_anf; cbn in h1; try contradiction.
    + destruct p as [[] ?]; cbn in h1; destruct h1; contradiction.
    + apply prim_of_primitive_value_inj in h1. subst.
      inversion h2; subst. rewrite fs_value_to_term_prim. constructor.
  - destruct v_anf; cbn in h1; try contradiction.
    2:{ exfalso. now apply (prim_array_neq_prim_of_primitive_value _ _ h1). }
    destruct h1 as [-> h1].
    inversion h2 as [? ? vs2 h2'| | | |]; subst. clear h2.
    inversion h1 as [|? a ? l1' ha hl1]; subst. inversion h2' as [|? b ? l2' hb hl2]; subst.
    rewrite /= /EPrimitive.map_array_model /=. apply obs_array.
    { eapply IHv_src; [now apply anf_toplevel.value_ref_eq | exact hb]. }
    clear -H hl1 hl2. revert l1' l2' hl1 hl2.
    induction H as [|v vs hv _ IH]; intros l1 l2 h1 h2.
    + inversion h1; subst. inversion h2; subst. apply Forall2_nil.
    + inversion h1 as [|? a ? l1' ha hl1]; subst.
      inversion h2 as [|? b ? l2' hb hl2]; subst. cbn.
      apply Forall2_cons; [|now eauto].
      eapply hv; [now apply anf_toplevel.value_ref_eq | exact hb].
Qed.

(** ** From MetaRocq's evaluation to [fuel_sem] *)

(** [fs_value_to_term] mirrors MetaRocq's [term_of_val] on the values produced by the conversion
    of step-indexed values to [fuel_sem] values. *)
Lemma fs_value_to_term_convert {efl : EEnvFlags} hBox hCofix hLazy Σ
  (w : StepIndex.Values.value) h :
  fs_value_to_term
    (@eval_SI_to_fuel_sem.convert_vals efl hBox hCofix hLazy Σ w h) =
  StepIndex.Values.term_of_val w.
Proof.
  have hlist : forall (l : list StepIndex.Values.value),
    All_Forall.All (fun w => forall h,
      fs_value_to_term (@eval_SI_to_fuel_sem.convert_vals efl hBox hCofix hLazy Σ w h) =
      StepIndex.Values.term_of_val w) l ->
    forall h, map fs_value_to_term (eval_SI_to_fuel_sem.convert_list' Σ
      (@eval_SI_to_fuel_sem.convert_vals efl hBox hCofix hLazy Σ) l h) =
      map StepIndex.Values.term_of_val l.
  { induction 1 as [|x l hx hl IH]; intros h'; cbn; [reflexivity|]. f_equal; [apply hx|apply IH]. }
  induction w using StepIndex.Values.value_rect in h |- *; cbn.
  - exfalso. move: h => /=. rewrite hBox. discriminate.
  - rewrite Nat2N.id. f_equal. now apply hlist.
  - rewrite (hlist _ X). reflexivity.
  - rewrite (hlist _ X). reflexivity.
  - exfalso. move: h => /=. rewrite hCofix. discriminate.
  - destruct p as [t m]; destruct m as [| | |a]; cbn; try reflexivity.
    (* Arrays: their default value and their elements *)
    destruct (primProp_array_inv X) as [hd hvs].
    rewrite /EPrimitive.map_array_model /= hd (hlist _ hvs). reflexivity.
  - exfalso. move: h => /=. rewrite hLazy. discriminate.
Qed.

(** Correspondence between MetaRocq's substitution-based call-by-value evaluation of erased
    programs, and CertiRocq's environment-based semantics [fuel_sem], for the erased programs
    produced by MetaRocq's pipeline. This is the composition of:
    - [eval_eval_SI] (EWcbvEval to MetaRocq's step-indexed, environment-based evaluation
      relation), and
    - [evalSI_to_fuel_sem] (the step-indexed evaluation to [fuel_sem]). *)
Lemma eval_to_fuel_sem (Σ : EAst.global_context) (t v : EAst.term) :
    @wf_glob (certirocq_flags env_flags) Σ ->
    @wellformed (certirocq_flags env_flags) Σ 0 t ->
    @EWcbvEval.eval final_wcbv_flags Σ t v ->
    exists (v' : fuel_sem.value) (f tr : nat),
      @eval_env_step nat LambdaBox_resource_fuel LambdaBox_resource_trace Σ [] t (Val v') f tr /\
      v = fs_value_to_term v'.
Proof.
  intros hwfΣ hwft hev.
  destruct (@StepIndex.EvalToEvalSI.eval_eval_SI (certirocq_flags env_flags) final_wcbv_flags
    Σ [] t v t eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hwfΣ hwft eq_refl hev
    eq_refl) as (n & w & heq & hsi).
  have hwfw : @StepIndex.Values.wellformed_val (certirocq_flags env_flags) Σ w = true.
  { exact (@StepIndex.EvalStepIndex.eval_SI_wellformed_val (certirocq_flags env_flags) Σ [] t w n
      eq_refl eq_refl eq_refl
      hwfΣ eq_refl hwft hsi). }
  have [f [tr hstep]] := @eval_SI_to_fuel_sem.evalSI_to_fuel_sem (certirocq_flags env_flags)
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Σ hwfΣ nat
    LambdaBox_resource_fuel LambdaBox_resource_trace [] t w n eq_refl hwfw eq_refl hwft hsi.
  eexists _, f, tr. split; [exact hstep|].
  by rewrite fs_value_to_term_convert heq.
Qed.

(** The program produced by ANF conversion is closed and has unique bindings *)
Lemma convert_top_anf_closed_unique_bindings func_tag default_tag default_itag next_id
  (Σ : EAst.global_context) e e_tgt comp_d :
  wf_eprogram (certirocq_flags env_flags) (Σ, e) ->
  let ie := inductive_env_east Σ in
  anf.convert_top_anf func_tag default_tag (M.empty _) default_itag next_id []
    (fun _ => None) ie (List.rev Σ) e = (compM.Ret e_tgt, comp_d) ->
  closed_exp e_tgt /\ unique_bindings e_tgt.
Proof.
  intros wf ie hcvt.
  destruct (anf_corresp.convert_top_anf_corresp func_tag default_tag default_itag ie Σ
    (efl := certirocq_flags env_flags) eq_refl (M.empty _) [] (proj1 wf)
    eq_refl eq_refl eq_refl eq_refl eq_refl (fun _ => eq_refl) (convert_env_reg _ _ _)
    next_id e e_tgt comp_d (proj2 wf) hcvt)
    as (cm & Sg & S' & C_env & C & r & hglob & hmain & ->).
  exact: anf_cvt_program_scoping hglob hmain.
Qed.

(** ** Inversion of the pipeline *)

(** [anf_cenv], [anf_ctag], [anf_env], [anf_exp], [anf_program_of]: see [pipeline_defs.v] *)

Lemma CertiRocq_pipeline_inv nid dbg p o hwt hmap w r w' :
  direct o = true ->
  runState (CertiRocq_pipeline nid [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  let p_er := erase_program [] (erasure_config o) (lbox_optimizations o) (Pipeline_utils.inductives_mapping o) p hwt hmap in
  let ie := inductive_env_east p_er.1 in
  find_axioms [] (program_deps p_er) [] p_er.1 = [] /\
  check_wf_eprogram (certirocq_check_flags false) p_er /\
  exists e_anf data log,
    anf.convert_top_anf fun_fun_tag default_ctor_tag (M.empty _) default_ind_tag nid []
      (fun _ => None) ie (List.rev p_er.1) p_er.2 = (compM.Ret e_anf, data) /\
    run_anf_pipeline nid (make_anf_options o) (anf_program_of e_anf data) = (compM.Ret r, log).
Proof.
  intros hdirect heq.
  unfold CertiRocq_pipeline, compile_LambdaBoxEAst, check_axioms, check_wellformed,
    Pipeline_utils.LiftCertiRocqTrans, Pipeline_utils.debug_msg, Pipeline_utils.get_options,
    compile_LambdaANF_ANF, compile_LambdaANF_debug, compile_LambdaANF,
    Pipeline_utils.LiftErrorCertiRocqTrans, Pipeline_utils.LiftErrorLogCertiRocqTrans,
    Pipeline_utils.timePhase_opt, AstCommon.timePhase in heq.
  set (p_er := erase_program _ _ _ _ _ _ _) in *.
  set (ie := inductive_env_east p_er.1).
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put compM.failwith Pipeline_utils.ret compM.runState compM.compM compM.errorT
    debug_msg get_options] in heq.
  rewrite hdirect in heq. destruct w.
  repeat (cbv beta iota zeta in heq; fold p_er ie in heq;
    match type of heq with
    | context [if dbg then _ else _] => destruct dbg
    | context [debug o] => destruct (debug o)
    | context [Pipeline_utils.time o] => destruct (Pipeline_utils.time o)
    | context [find_axioms ?a ?b ?c ?d] => destruct (find_axioms a b c d) eqn:hax; [|discriminate heq]
    | context [check_wf_eprogram ?f ?p] =>
      destruct (check_wf_eprogram f p) eqn:hwf; [|discriminate heq]
    | context [anf.convert_top_anf ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j] =>
      destruct (anf.convert_top_anf a b c d e f g h i j) as [[|e_anf] []] eqn:hcvt;
        [discriminate heq|]
    | context [run_anf_pipeline ?a ?b ?c] =>
      destruct (run_anf_pipeline a b c) as [[|r'] log'] eqn:hrun; [discriminate heq|]
    end).
  all:cbv beta iota zeta in heq; injection heq as h1 _; subst r.
  all:split; [exact hax|split; [exact hwf|]].
  all:do 3 eexists; split; [exact hcvt|exact hrun].
Qed.

Lemma run_anf_pipeline_inv nid opts t r log :
  run_anf_pipeline nid opts t = (compM.Ret r, log) ->
  exists c e' c',
    state.next_var c = (max_var (anf_exp t) 1 + 1)%positive /\
    state.cenv c = anf_cenv t /\ nect_ctor_tag c = anf_ctag t /\
    anf_pipeline nid opts (anf_exp t) c = (compM.Ret e', c') /\
    anf_cenv r = state.cenv c' /\ anf_env r = M.empty _ /\ anf_exp r = e'.
Proof.
  destruct t as [[[[[[[[pr penv] cenv] ctag] itag] nenv] fenv] rho] e].
  unfold run_anf_pipeline.
  set (c := pack_data _ _ _ _ _ _ _ _ _).
  destruct (anf_pipeline nid opts e c) as [[|e'] [? ? ? ? ? ? ? ? ?]] eqn:hrun => //.
  intros [= <-]. exists c. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [exact hrun|]. now repeat split.
Qed.

(** ** Erasure *)

Notation erasure_pipeline econf opts := (@certirocq_erasure_pipeline fake_guard_impl econf opts).

Lemma erase_program_run econf opts imap p hwt hmap
  (pr : Transform.pre (erasure_pipeline econf opts) (imap, p)) :
  erase_program [] econf opts imap p hwt hmap =
    Transform.transform (erasure_pipeline econf opts) (imap, p) pr.
Proof.
  unfold erase_program, run_erase_program, Transform.run, Transform.time. cbn [map].
  f_equal. apply proof_irrelevance.
Qed.

Lemma erasure_pipeline_post econf opts p :
  Transform.post (erasure_pipeline econf opts) p ->
  Transform.post (certirocq_post_metarocq_pipeline econf opts) p.
Proof.
  unfold certirocq_erasure_pipeline. now destruct enable_typed_erasure.
Qed.

(** The precondition of the erasure pipeline: the program is well-typed. Normalization is
    a standard assumption of MetaRocq ([PCUICSN.normalization]). *)
Lemma erasure_pipeline_pre econf opts imap p :
  wf_template_inductives_mapping p.1 imap ->
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
  Transform.pre (erasure_pipeline econf opts) (imap, p).
Proof.
  intros hmap hwt. apply certirocq_erasure_pipeline_pre. unfold run_erase_program_pre.
  destruct enable_typed_erasure;
  (split; [exact hmap|]; split; [exact hwt|];
   cbv [PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn untyped_normalization_pre];
   pose proof @PCUICSN.normalization;
   split; typeclasses eauto).
Qed.

(** ** The end-to-end theorem *)

(** [erased_program] on the untyped route, for any guard ([erase_program_wt], [erased_wt]: see
    [pipeline_defs.v]) *)
Section ErasedWt.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.

Lemma erased_wt_run o p hwt hmap
  (pr : Transform.pre (@certirocq_untyped_pipeline guard (erasure_config o)
    (lbox_optimizations o)) (Pipeline_utils.inductives_mapping o, p)) :
  erased_wt o p hwt hmap = Transform.transform (@certirocq_untyped_pipeline guard (erasure_config o)
    (lbox_optimizations o)) (Pipeline_utils.inductives_mapping o, p) pr.
Proof.
  unfold erased_wt, erase_program_wt, Transform.run, Transform.time.
  f_equal. apply proof_irrelevance.
Qed.

Lemma erased_wt_post o p hwt hmap :
  Transform.post (certirocq_post_metarocq_pipeline (erasure_config o)
    (lbox_optimizations o)) (erased_wt o p hwt hmap).
Proof.
  unfold erased_wt, erase_program_wt, Transform.run, Transform.time.
  exact (Transform.correctness (@certirocq_untyped_pipeline guard (erasure_config o)
    (lbox_optimizations o)) _ _).
Qed.
End ErasedWt.

(** The observational relation of the erasure pipeline, relating the values of the source
    and erased programs *)
Definition erasure_obseq (o : Options) (p : Ast.Env.program) hwt hmap (v : Ast.term)
  (v' : EAst.term) :=
  exists pr, Transform.obseq (erasure_pipeline (erasure_config o) (lbox_optimizations o))
    (Pipeline_utils.inductives_mapping o, p) pr (erased_program o p hwt hmap) v v'.

Theorem CertiRocq_pipeline_correct (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w w' r
  (* The source program is well-typed *)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)) :
  (* We use the ANF translation, and do not register primitives *)
  direct o = true ->
  (* The pipeline succeeds *)
  runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  forall v,
    eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
    exists v_er v_tgt c t,
      erasure_obseq o p hwt hmap v v_er /\
      eval_eprogram final_wcbv_flags (erased_program o p hwt hmap) v_er /\
      @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
        (Res v_tgt) t /\
      obs_val (erased_tag_map o p hwt hmap) v_er v_tgt.
Proof.
  intros hdirect hrun v hev.
  have pre := erasure_pipeline_pre (erasure_config o) (lbox_optimizations o) _ _ hmap hwt.
  (* Inversion of the pipeline *)
  move: (CertiRocq_pipeline_inv _ _ _ _ _ _ _ _ _ hdirect hrun).
  rewrite -/(erased_program o p hwt hmap).
  set (p_er := erased_program o p hwt hmap). set (tgm := erased_tag_map o p hwt hmap).
  intros (_ & hwf & e_anf & data & log & hcvt & hrun').
  apply check_wf_eprogram_spec in hwf. rewrite certirocq_check_flags_false in hwf.
  (* Erasure *)
  have hpost : Transform.post (certirocq_post_metarocq_pipeline (erasure_config o) (lbox_optimizations o)) p_er.
  { apply erasure_pipeline_post. rewrite /p_er /erased_program (erase_program_run _ _ _ _ _ _ pre).
    apply Transform.correctness. }
  destruct (Transform.preservation (erasure_pipeline (erasure_config o) (lbox_optimizations o)) _ v pre hev)
    as (v_er & hev_er & hobs).
  rewrite -(erase_program_run _ _ _ _ hwt hmap pre) -/(erased_program o p hwt hmap) -/p_er
    in hev_er hobs.
  exists v_er.
  (* From MetaRocq's semantics to fuel_sem *)
  have [hev_er'] := hev_er.
  destruct (eval_to_fuel_sem p_er.1 p_er.2 v_er (proj1 hwf) (proj2 hwf) hev_er')
    as (v_src & f & tr & hev_src & ->).
  apply fuel_sem.eval_step in hev_src.
  (* ANF conversion *)
  destruct (metarocq_to_anf_correct fun_fun_tag kon_fun_tag default_ctor_tag default_ind_tag
              next_id (erasure_config o) (lbox_optimizations o) p_er hpost hwf _ _ hcvt) as [M href].
  destruct (href _ _ _ hev_src) as (v_anf & c_anf & hev_anf & _ & hv_anf).
  destruct (convert_top_anf_closed_unique_bindings _ _ _ _ p_er.1 p_er.2 _ _ hwf hcvt)
    as [hclosed huniq].
  (* LambdaANF pipeline *)
  apply run_anf_pipeline_inv in hrun'
    as (c & e' & c' & hnv & hc & hctag & hanf & -> & -> & ->).
  cbn in hnv, hc, hctag, hanf.
  destruct (convert_top_anf_cenv _ _ _ _ _ _ _ _ _ _ _ _ hcvt) as (hcenv0 & htags & hlt).
  rewrite -hc -hctag in htags hlt. rewrite -hc in hcenv0.
  have hok := cenv_ok_init c htags hlt.
  have hws : identifiers.well_scoped e_anf.
  { split => //. eapply Ensembles_util.Disjoint_Included_r; [apply hclosed|].
    apply Ensembles_util.Disjoint_Empty_set_r. }
  have hmax : (max_var e_anf 1 < state.next_var c)%positive.
  { rewrite hnv. apply Pos.lt_add_r. }
  apply (@bstep_fuel_transfer _ _ _ _ (nat * nat) _ _ trace_res (fun _ _ h => h)) in hev_anf
    as [t_anf hev_anf].
  have hext : cenv_extends (top_cenv default_ctor_tag default_ind_tag (inductive_env_east p_er.1))
    (state.cenv c').
  { rewrite -hcenv0. exact (anf_pipeline_cenv_extends _ _ _ _ _ _ hok hanf). }
  destruct (apply_on (make_anf_options o)) eqn:hap.
  - (* With the apply pass: the target runs with the final table, which has the two closure
       constructors in one type; the table of the source has none of them *)
    have hclo : M.get clo_tag (top_cenv default_ctor_tag default_ind_tag
                                 (inductive_env_east p_er.1)) = None.
    { rewrite -hcenv0. destruct (M.get clo_tag (state.cenv c)) eqn:h => //.
      apply htags in h. rewrite /clo_tag /default_ctor_tag in h. lia. }
    have [hc1 hc2] := anf_pipeline_closure_ctors _ _ _ _ _ _ hok hap hanf.
    destruct (anf_pipeline_whole_program_correct_apply _ _ hext hclo
                (ex_intro _ _ (ex_intro _ _ (conj hc1 (conj hc2 eq_refl))))
                next_id (make_anf_options o) e_anf c hap hclosed hws hmax)
      as (e'' & c'' & hanf' & [hterm _] & _).
    rewrite hanf in hanf'. injection hanf' as <- <-.
    destruct (hterm _ _ _ hev_anf) as (v_tgt & c_tgt & t_tgt & hev_tgt & hv_tgt).
    exists v_tgt, c_tgt, t_tgt. split; [now exists pre|]. split => //. split => //.
    eapply obs_val_compose_ap; eauto.
  - destruct (anf_pipeline_whole_program_correct (top_cenv default_ctor_tag default_ind_tag
                (inductive_env_east p_er.1)) next_id (make_anf_options o) e_anf c hap hclosed hws
                hmax)
      as (e'' & c'' & hanf' & [hterm _] & _).
    rewrite hanf in hanf'. injection hanf' as <- <-.
    destruct (hterm _ _ _ hev_anf) as (v_tgt & c_tgt & t_tgt & hev_tgt & hv_tgt).
    apply (bstep_fuel_transfer (trace' := nat * nat) hext) in hev_tgt as [t' hev_tgt].
    exists v_tgt, c_tgt, t'. split; [now exists pre|]. split => //. split => //.
    eapply obs_val_compose; eauto.
Qed.

(** The constructor table of the LambdaANF program extends the one built from the inductive
    types of the erased program *)
Lemma CertiRocq_pipeline_cenv (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) hwt hmap w w' r :
  direct o = true ->
  runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  cenv_extends
    (top_cenv default_ctor_tag default_ind_tag (inductive_env_east (erased_program o p hwt hmap).1))
    (anf_cenv r).
Proof.
  intros hdirect hrun.
  move: (CertiRocq_pipeline_inv _ _ _ _ _ _ _ _ _ hdirect hrun).
  rewrite -/(erased_program o p hwt hmap).
  intros (_ & _ & e_anf & data & log & hcvt & hrun').
  apply run_anf_pipeline_inv in hrun' as (c & e' & c' & hnv & hc & hctag & hanf & -> & _ & _).
  cbn in hc, hctag, hanf.
  destruct (convert_top_anf_cenv _ _ _ _ _ _ _ _ _ _ _ _ hcvt) as (hcenv0 & htags & hlt).
  rewrite -hc -hctag in htags hlt. rewrite -hc in hcenv0.
  have hok := cenv_ok_init c htags hlt.
  rewrite -hcenv0. exact (anf_pipeline_cenv_extends _ _ _ _ _ _ hok hanf).
Qed.

(** The constructor of primitive arrays is not in the final constructor environment: the C
    code builds array literals as blocks of ordinal 0 ([ctor_rep_at]) *)
Lemma CertiRocq_pipeline_array_tag (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) hwt hmap w w' r :
  direct o = true ->
  runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  M.get array_ctor_tag (anf_cenv r) = None.
Proof.
  intros hdirect hrun.
  move: (CertiRocq_pipeline_inv _ _ _ _ _ _ _ _ _ hdirect hrun).
  rewrite -/(erased_program o p hwt hmap).
  intros (_ & _ & e_anf & data & log & hcvt & hrun').
  apply run_anf_pipeline_inv in hrun' as (c & e' & c' & hnv & hc & hctag & hanf & -> & _ & _).
  cbn in hc, hctag, hanf.
  destruct (convert_top_anf_cenv _ _ _ _ _ _ _ _ _ _ _ _ hcvt) as (hcenv0 & htags & hlt).
  rewrite -hc -hctag in htags hlt.
  have hok := cenv_ok_init c htags hlt.
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (anf_pipeline_cenv_ok _ _ _ _ _ _ hok hanf))))))).
Qed.

(** The erased program is well-formed: the pipeline checks it *)
Lemma CertiRocq_pipeline_wf (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) hwt hmap w w' r :
  direct o = true ->
  runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap).
Proof.
  intros hdirect hrun.
  move: (CertiRocq_pipeline_inv _ _ _ _ _ _ _ _ _ hdirect hrun).
  rewrite -/(erased_program o p hwt hmap).
  intros (_ & hwf & _).
  apply check_wf_eprogram_spec in hwf. now rewrite certirocq_check_flags_false in hwf.
Qed.

(** The LambdaANF program that the pipeline produces runs in the empty environment. It is
    closed, binds each variable once, and its bound variables are above [next_id]. The code
    generators need these facts. *)
Lemma CertiRocq_pipeline_scoping (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) hwt hmap w w' r :
  direct o = true ->
  runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  anf_env r = M.empty _ /\
  closed_exp (anf_exp r) /\
  unique_bindings (anf_exp r) /\
  (forall x, bound_var (anf_exp r) x -> (next_id < x)%positive).
Proof.
  intros hdirect hrun.
  move: (CertiRocq_pipeline_inv _ _ _ _ _ _ _ _ _ hdirect hrun).
  rewrite -/(erased_program o p hwt hmap). set (p_er := erased_program o p hwt hmap).
  intros (_ & hwf & e_anf & data & log & hcvt & hrun').
  apply check_wf_eprogram_spec in hwf. rewrite certirocq_check_flags_false in hwf.
  destruct (convert_top_anf_closed_unique_bindings _ _ _ _ p_er.1 p_er.2 _ _ hwf hcvt)
    as [hclosed huniq].
  apply run_anf_pipeline_inv in hrun'
    as (c & e' & c' & hnv & _ & _ & hanf & _ & henv & hexp).
  cbn in hnv, hanf.
  have hws : identifiers.well_scoped e_anf.
  { split => //. eapply Ensembles_util.Disjoint_Included_r; [apply hclosed|].
    apply Ensembles_util.Disjoint_Empty_set_r. }
  destruct (anf_pipeline_scoping next_id (make_anf_options o) e_anf c hclosed hws)
    as (e'' & c'' & hanf' & hcl & hub & habove).
  { rewrite hnv. apply Pos.lt_add_r. }
  rewrite hanf in hanf'. injection hanf' as <- <-.
  rewrite henv hexp. split; [reflexivity|]. split; [exact hcl|]. split; [exact hub|exact habove].
Qed.

(** ** Totality: the pipeline does not fail on programs without axioms nor primitive arrays *)

Lemma find_axioms_no_axioms {efl : EEnvFlags} (Σ : EAst.global_context) used acc :
  has_axioms = false -> wf_glob Σ -> find_axioms [] used acc Σ = acc.
Proof.
  intros hax wfΣ. induction wfΣ as [|kn d Σ _ IH hd _] in acc |- *; cbn => //.
  destruct d as [[[]]|]; cbn in hd |- * => //. now rewrite hax in hd.
Qed.

Lemma run_anf_pipeline_total nid opts t :
  closed_exp (anf_exp t) -> unique_bindings (anf_exp t) ->
  exists r log, run_anf_pipeline nid opts t = (compM.Ret r, log).
Proof.
  destruct t as [[[[[[[[pr penv] cenv] ctag] itag] nenv] fenv] rho] e].
  rewrite /anf_exp /=. intros hclosed huniq.
  have hws : identifiers.well_scoped e.
  { split => //. eapply Ensembles_util.Disjoint_Included_r; [apply hclosed|].
    apply Ensembles_util.Disjoint_Empty_set_r. }
  unfold run_anf_pipeline.
  set (c := pack_data _ _ _ _ _ _ _ _ _).
  destruct (anf_pipeline_scoping nid opts e c hclosed hws)
    as (e' & c' & -> & _).
  { apply Pos.lt_add_r. }
  destruct c'. now do 2 eexists.
Qed.

(** If all the checks and translations succeed, so does the pipeline *)
Lemma CertiRocq_pipeline_succeeds nid dbg p o hwt hmap w :
  direct o = true ->
  let p_er := erase_program [] (erasure_config o) (lbox_optimizations o) (Pipeline_utils.inductives_mapping o) p hwt hmap in
  let ie := inductive_env_east p_er.1 in
  find_axioms [] (program_deps p_er) [] p_er.1 = [] ->
  check_wf_eprogram (certirocq_check_flags false) p_er ->
  forall e_anf data,
    anf.convert_top_anf fun_fun_tag default_ctor_tag (M.empty _) default_ind_tag nid []
      (fun _ => None) ie (List.rev p_er.1) p_er.2 = (compM.Ret e_anf, data) ->
  forall r log,
    run_anf_pipeline nid (make_anf_options o) (anf_program_of e_anf data) = (compM.Ret r, log) ->
    exists w', runState (CertiRocq_pipeline nid [] dbg o p hwt hmap) o w = (compM.Ret r, w').
Proof.
  intros hdirect p_er ie hax hwf e_anf data hcvt r log hrun.
  destruct data. unfold anf_program_of in hrun; cbn -[run_anf_pipeline] in hrun.
  unfold CertiRocq_pipeline, compile_LambdaBoxEAst, check_axioms, check_wellformed,
    Pipeline_utils.LiftCertiRocqTrans, Pipeline_utils.debug_msg, Pipeline_utils.get_options,
    compile_LambdaANF_ANF, compile_LambdaANF_debug, compile_LambdaANF,
    Pipeline_utils.LiftErrorCertiRocqTrans, Pipeline_utils.LiftErrorLogCertiRocqTrans,
    Pipeline_utils.timePhase_opt, AstCommon.timePhase.
  fold p_er. fold ie.
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put compM.failwith Pipeline_utils.ret compM.runState compM.compM compM.errorT
    debug_msg get_options].
  rewrite hdirect. destruct w.
  repeat (cbv beta iota zeta; fold p_er ie; rewrite ?hax ?hwf ?hcvt ?hrun;
    match goal with
    | |- context [if dbg then _ else _] => destruct dbg
    | |- context [debug o] => destruct (debug o)
    | |- context [Pipeline_utils.time o] => destruct (Pipeline_utils.time o)
    end).
  all:cbv beta iota zeta; rewrite ?hcvt ?hrun; cbv beta iota zeta.
  all:now eexists.
Qed.

(** The pipeline succeeds on well-typed programs whose erasure has no axioms nor primitive
    arrays. *)
Theorem CertiRocq_pipeline_total (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w
  (* The source program is well-typed *)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)) :
  (* We use the ANF translation, and do not register primitives *)
  direct o = true ->
  (* The erased program has no axioms nor primitive arrays *)
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  exists r w', runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w').
Proof.
  intros hdirect hwf.
  have pre := erasure_pipeline_pre (erasure_config o) (lbox_optimizations o) _ _ hmap hwt.
  set (p_er := erased_program o p hwt hmap) in *.
  have hpost : Transform.post (certirocq_post_metarocq_pipeline (erasure_config o) (lbox_optimizations o)) p_er.
  { apply erasure_pipeline_post. rewrite /p_er /erased_program (erase_program_run _ _ _ _ _ _ pre).
    apply Transform.correctness. }
  destruct (metarocq_to_anf_total fun_fun_tag kon_fun_tag default_ctor_tag default_ind_tag
              next_id (erasure_config o) (lbox_optimizations o) p_er hpost hwf) as (e_anf & data & hcvt & _).
  destruct (convert_top_anf_closed_unique_bindings _ _ _ _ p_er.1 p_er.2 _ _ hwf hcvt)
    as [hclosed huniq].
  destruct (run_anf_pipeline_total next_id (make_anf_options o) (anf_program_of e_anf data)
              hclosed huniq) as (r & rlog & hrun).
  exists r. eapply CertiRocq_pipeline_succeeds; tea.
  - apply (@find_axioms_no_axioms (certirocq_flags env_flags)); [reflexivity|apply hwf].
  - rewrite certirocq_check_flags_false. now apply check_wf_eprogram_complete.
Qed.

(** Totality and correctness together: on well-typed programs without axioms nor primitive
    arrays, the pipeline produces a LambdaANF program that refines the source program. *)
Corollary CertiRocq_pipeline_total_correct (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)) :
  direct o = true ->
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  exists r w',
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') /\
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      exists v_er v_tgt c t,
        erasure_obseq o p hwt hmap v v_er /\
        eval_eprogram final_wcbv_flags (erased_program o p hwt hmap) v_er /\
        @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
          (Res v_tgt) t /\
        obs_val (erased_tag_map o p hwt hmap) v_er v_tgt.
Proof.
  intros hdirect hwf.
  destruct (CertiRocq_pipeline_total next_id dbg o p w hwt hmap hdirect hwf) as (r & w' & hrun).
  exists r, w'. split => //.
  now eapply CertiRocq_pipeline_correct.
Qed.

(** ** First-order results

    For programs computing a value of a first-order inductive type (in the sense of
    [ErasureFirstorder.firstorder_ind], the Template version of
    [PCUICFirstorder.firstorder_ind]), the value computed by the LambdaANF program is the value
    computed by the source program: a tree of constructors, with parameters erased (as in
    MetaRocq's [compile_value_box]), singleton constructors unboxed (as in [EUnboxing.unbox],
    see [unbox_fo]) and constructors mapped to their LambdaANF tags. *)

(** The PCUIC translation of the source program: [pcuic_env], [pcuic_term] (see
    [pipeline_defs.v]) *)

(** An erased first-order value and the LambdaANF value representing it: the constructors
    unboxed by [EUnboxing] in [Σ] are skipped, the others are mapped to their tags in [tgm] *)
Inductive fo_value_ref (Σ : EAst.global_context) (tgm : conId_map) : EAst.term -> val -> Prop :=
| fo_ref_unboxed ind c a v :
    is_unboxable_ctor Σ ind c ->
    fo_value_ref Σ tgm a v ->
    fo_value_ref Σ tgm (EAst.tConstruct ind c [a]) v
| fo_ref_constr ind c args tag vs :
    ~~ (is_unboxable_ctor Σ ind c && (#|args| =? 1)%nat) ->
    dcon_to_tag (dcon_of_con ind c) tgm = Some tag ->
    Forall2 (fo_value_ref Σ tgm) args vs ->
    fo_value_ref Σ tgm (EAst.tConstruct ind c args) (Vconstr tag vs).

Lemma obs_val_unbox_fo Σ tgm Σw :
  forall t, firstorder_evalue_block Σw t ->
  forall v, obs_val tgm (unbox_fo Σ t) v -> fo_value_ref Σ tgm t v.
Proof.
  fix IH 2. intros t [ind c args hl hargs] v hobs.
  destruct (is_unboxable_ctor Σ ind c && (#|args| =? 1)%nat) eqn:hu.
  - move/andP: hu => [hunb /Nat.eqb_eq hlen]. destruct args as [|a []] => //.
    cbn in hobs; rewrite hunb in hobs. inversion hargs; subst. eapply fo_ref_unboxed; eauto.
  - rewrite unbox_fo_constr ?hu // in hobs.
    inversion hobs as [? ? ? tag vs htag hvs| | | |]; subst; cbn in *; try contradiction.
    eapply fo_ref_constr; [now rewrite hu|exact htag|].
    clear -IH hargs hvs. revert vs hvs.
    refine ((fix aux l (hl : Forall (firstorder_evalue_block Σw) l) {struct hl} :
      forall vs, Forall2 (obs_val tgm) (map (unbox_fo Σ) l) vs ->
        Forall2 (fo_value_ref Σ tgm) l vs := _) _ hargs).
    destruct hl as [|x l hx hl]; intros vs hvs; inversion hvs; subst; constructor; eauto.
Qed.

(** *** The post-erasure passes on first-order values

    [post_pipeline_firstorder] ([post_pipeline_fo.v]): without unsafe passes, and for any choice
    of the λ□ optimisations, [certirocq_post_metarocq_pipeline] maps a first-order value to its
    unboxing. *)

(** *** MetaRocq's erasure pipeline on first-order values *)

Notation erasure_pipeline_mapping econf :=
  (@Erasure.erasure_pipeline_mapping fake_guard_impl econf).

(** MetaRocq's untyped erasure pipeline, with an inductive mapping [m], maps a first-order
    value to its tree of constructors (with parameters erased), reordered by [m]
    ([ErasureFirstorder.compile_value_box_mapping]). This tree is a first-order value of the
    erased environment in which no constructor belongs to a coinductive type (see
    [ErasureFirstorder.erasure_pipeline_mapping_firstorder]). *)
Lemma erasure_pipeline_mapping_firstorder econf (p : Ast.Env.program) m pr i u args v v1 :
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.mkApps (Ast.tInd i u) args) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
  eval_template_program_mapping (m, p) v ->
  Transform.obseq (erasure_pipeline_mapping econf) (m, p) pr
    (Transform.run (erasure_pipeline_mapping econf) (m, p) pr) v v1 ->
  let t := ErasureFirstorder.compile_value_box_mapping m (pcuic_env p) (pcuic_term p v) in
  let Σ' := (Transform.run (erasure_pipeline_mapping econf) (m, p) pr).1 in
  v1 = t /\ firstorder_evalue_block Σ' t /\
  ∥ EFirstorder.firstorder_ind_value Σ' t ∥.
Proof.
  intros hax hty hfo hev hobs t Σ'.
  destruct (ErasureFirstorder.erasure_pipeline_mapping_firstorder econf p m pr i u args v v1
    (@PCUICSN.normalization _ _ _) hax hty hfo hev hobs) as (-> & hfov & hind).
  by split.
Qed.

(** The erasure pipeline maps first-order values to their trees of constructors, with
    parameters erased, constructors reordered by the inductive mapping of the options and
    singleton constructors unboxed. The tree is a first-order value of the environment
    computed by MetaRocq's pipeline, before CertiRocq's passes. We restrict to the verified
    passes of MetaRocq's untyped erasure pipeline: typed erasure removes dead constructor
    arguments (dearging), and the unsafe passes change the representation of inductive
    values. *)
Lemma erasure_obseq_firstorder (o : Options) (p : Ast.Env.program) hwt hmap i u args v v_er :
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.mkApps (Ast.tInd i u) args) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
  eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
  eval_eprogram final_wcbv_flags (erased_program o p hwt hmap) v_er ->
  let t := ErasureFirstorder.compile_value_box_mapping (Pipeline_utils.inductives_mapping o)
    (pcuic_env p) (pcuic_term p v) in
  (exists Σw, firstorder_evalue_block Σw t) /\ v_er = unbox_fo (erased_program o p hwt hmap).1 t.
Proof.
  intros htyped hunsafe hax hty hfo hev hev_er t.
  have pr := erasure_pipeline_pre (erasure_config o) (lbox_optimizations o) _ p hmap hwt.
  rewrite /erased_program (erase_program_run _ _ _ _ _ _ pr) in hev_er |- *.
  move: pr hev hev_er. rewrite /certirocq_erasure_pipeline htyped => pr hev hev_er.
  destruct (Transform.preservation (erasure_pipeline_mapping (erasure_config o)) _ v pr hev)
    as (v1 & hev1 & hobs1).
  destruct (erasure_pipeline_mapping_firstorder _ _ _ _ _ _ _ _ _ hax hty hfo hev hobs1)
    as (-> & htree & hind).
  split; [by eexists; exact htree|].
  move: hev_er. cbn [Transform.transform Transform.compose]. unfold Transform.run, Transform.time.
  move=> hev_er.
  match type of hev_er with
  | context [Transform.transform (certirocq_post_metarocq_pipeline _ _) _ ?pr2] =>
    destruct (post_pipeline_firstorder _ (lbox_optimizations o) _ pr2 t hunsafe hev1 (conj htree hind))
      as (v' & hev' & ->)
  end.
  destruct hev_er as [hev_er], hev' as [hev'].
  exact (EWcbvEval.eval_deterministic hev_er hev').
Qed.

(** The first-order variant of [CertiRocq_pipeline_total_correct]: the LambdaANF program
    computes the same tree of constructors as the source program. *)
Theorem CertiRocq_pipeline_firstorder (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w i u args
  (* The source program is well-typed *)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)) :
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
      exists v_tgt c t,
        @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
          (Res v_tgt) t /\
        fo_value_ref (erased_program o p hwt hmap).1 (erased_tag_map o p hwt hmap)
          (ErasureFirstorder.compile_value_box_mapping (Pipeline_utils.inductives_mapping o)
            (pcuic_env p) (pcuic_term p v)) v_tgt.
Proof.
  intros hdirect hwf htyped hunsafe hax hty hfo.
  destruct (CertiRocq_pipeline_total_correct next_id dbg o p w hwt hmap hdirect hwf)
    as (r & w' & hrun & hcorr).
  exists r, w'. split => // v hev.
  destruct (hcorr v hev) as (v_er & v_tgt & c & t & _ & hev_er & hev_tgt & hv).
  destruct (erasure_obseq_firstorder o p hwt hmap i u args v v_er htyped hunsafe hax hty hfo
              hev hev_er)
    as [[Σw htree] ->].
  exists v_tgt, c, t. split => //.
  exact (obs_val_unbox_fo _ _ _ _ htree _ hv).
Qed.
