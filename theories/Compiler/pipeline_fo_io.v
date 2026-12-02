(** * End-to-end correctness for first-order [f : A -> B], at Clight and Asm level *)
From Stdlib Require Import ssreflect ZArith List Lia Ensembles Relations.Relations Classes.RelationClasses.
From Equations Require Import Equations.
From MetaRocq.Common Require Import Transform BasicAst Kernames.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed EProgram EWcbvEval.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure CheckWellformed.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From MetaRocq.Template Require Typing TemplateProgram.
From MetaRocq.Utils Require Import utils bytestring.
From compcert Require Import lib.Maps.
From ExtLib Require Import Structures.Monad.
From CertiRocq.Common Require Import AstCommon compM Pipeline_utils.
From CertiRocq.LambdaANF Require Import term eval ctx set_util identifiers Ensembles_util state toplevel
  bounds logical_relations logical_relations_cc List_util tactics term_util algebra rel_comp
  toplevel_theorems stemctx.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf fuel_sem anf_convert_env anf_correct
  anf_corresp anf_cenv anf_scoping anf_app.
From CertiRocq.Codegen Require Import LambdaANF_to_C_correct.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness correctness.
From CertiRocq.Compiler Require Import string_value open_adequacy pipeline_fun string_layout fo_sig fo_table
  fo_print fo_gen fo_gen_print_correct fo_wrapper_correct erasure_app_fo.
Import ListNotations Monads MonadNotation ETransform EImplementLazyForce EImplementBox EWcbvEval.

(** * The compiler *)

Definition string_tgm (Σ : global_context) : conId_map :=
  top_tgm default_ctor_tag default_ind_tag (inductive_env_east Σ).

(** The open pipeline of [pipeline_fun.v] on an erased program. *)
Definition CertiRocq_pipeline_lbox (next_id : positive) (q : LambdaBoxEAstTerm)
  : pipelineM LambdaANF_FullTerm :=
  check_wellformed (certirocq_check_flags false) q ;;
  r <- compile_LambdaANF_fun next_id [] q ;;
  r <- compile_LambdaANF next_id r ;;
  r <- check_closed_fundefs r ;;
  if check_string_layout (string_tgm q.1) (anf_cenv r) then ret r
  else failwith "Unexpected constructor layout of String.t or Byte.byte".

(** The key of a closed type [A] of [p] (e.g. [list nat]) *)
Definition fo_key (p : Ast.Env.program) (A : Ast.term) : fo_ty :=
  root_key (pcuic_env p) (pcuic_term p A).

(** The table of the types reachable from [A] and [B], if both are first-order. *)
Definition fo_table (p : Ast.Env.program) (A B : Ast.term) : option fo_sig :=
  if root_ok (pcuic_env p) (pcuic_term p A) && root_ok (pcuic_env p) (pcuic_term p B)
  then build_sig (pcuic_env p) [fo_key p A; fo_key p B]
  else None.

Lemma fo_table_spec p A B sg : fo_table p A B = Some sg ->
  root_ok (pcuic_env p) (pcuic_term p A) /\ root_ok (pcuic_env p) (pcuic_term p B) /\
  sig_sound (pcuic_env p) sg.
Proof.
  rewrite /fo_table. case: root_ok => //. case: root_ok => //= h.
  do 2 (split => //). exact: build_sig_sound h.
Qed.

Section GuardFo.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
#[local] Remove Hints fake_guard_impl : typeclass_instances.

(** Erasure on the untyped route without inductives mapping, failing otherwise *)
Definition compile_LambdaBoxEAst_wt (econf : Erasure.erasure_configuration)
  (imap : EProgram.inductives_mapping) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  : pipelineM LambdaBoxEAstTerm :=
  debug_msg "Erasing to LambdaBox (EAst)" ;;
  if Erasure.enable_typed_erasure econf then failwith "Typed erasure is not supported"
  else match imap with
  | [] => LiftCertiRocqTrans "LambdaBoxEAst" (fun _ => erase_program_wt econf p hwt) p
  | _ :: _ => failwith "Inductives mappings are not supported"
  end.

(** [main : A -> B] for closed first-order types [A], [B]. *)
Definition CertiRocq_pipeline_fo (next_id : positive) (A B : Ast.term) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  : pipelineM LambdaANF_FullTerm :=
  o <- get_options ;;
  q <- compile_LambdaBoxEAst_wt o.(erasure_config) o.(inductives_mapping) p hwt ;;
  check_wellformed (certirocq_check_flags false) q ;;
  match fo_table p A B with
  | Some sg =>
    if fo_gen_checks q.1 sg (fo_key p A) (fo_key p B)
    then CertiRocq_pipeline_lbox next_id (wrap_env q.1, fo_gen.wrap sg (fo_key p A) (fo_key p B) q.2)
    else failwith "Unsupported first-order signature"
  | None => failwith "Unsupported first-order types"
  end.

(** * Inversion *)

Lemma CertiRocq_pipeline_fo_inv nid A B p hwt o w r w' :
  runState (CertiRocq_pipeline_fo nid A B p hwt) o w = (compM.Ret r, w') ->
  let p_er := erased_wt o p hwt in
  exists sg, fo_table p A B = Some sg /\
  let q := (wrap_env p_er.1, fo_gen.wrap sg (fo_key p A) (fo_key p B) p_er.2) in
  check_wf_eprogram (certirocq_check_flags false) p_er /\
  fo_gen_checks p_er.1 sg (fo_key p A) (fo_key p B) = true /\
  check_wf_eprogram (certirocq_check_flags false) q /\
  check_string_layout (string_tgm q.1) (anf_cenv r) /\
  exists e_anf data log,
    convert_fun_anf fun_fun_tag default_ctor_tag (M.empty _) default_ind_tag nid []
      (inductive_env_east q.1) (List.rev q.1) q.2 = (compM.Ret e_anf, data) /\
    run_anf_pipeline nid (make_anf_options o) (anf_program_of e_anf data) = (compM.Ret r, log) /\
    PS.is_empty (fundefs_fv (functions (anf_exp r))) = true.
Proof.
  intros heq.
  unfold CertiRocq_pipeline_fo, CertiRocq_pipeline_lbox, compile_LambdaBoxEAst_wt, check_wellformed,
    check_closed_fundefs, compile_LambdaANF_fun,
    Pipeline_utils.LiftCertiRocqTrans, Pipeline_utils.debug_msg, Pipeline_utils.get_options,
    compile_LambdaANF,
    Pipeline_utils.LiftErrorCertiRocqTrans, Pipeline_utils.LiftErrorLogCertiRocqTrans,
    Pipeline_utils.timePhase_opt, AstCommon.timePhase in heq.
  cbv zeta. rewrite /erased_wt.
  set (p_er := erase_program_wt (erasure_config o) p hwt) in *.
  destruct (fo_table p A B) as [sg|] eqn:htab; last first.
  { exfalso. cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState
      compM.ask compM.get compM.put compM.failwith Pipeline_utils.ret compM.runState compM.compM
      compM.errorT debug_msg get_options] in heq.
    destruct w.
    repeat (cbv beta iota zeta in heq; fold p_er in heq;
      match type of heq with
      | context [debug o] => destruct (debug o)
      | context [Pipeline_utils.time o] => destruct (Pipeline_utils.time o)
      | context [Erasure.enable_typed_erasure (erasure_config o)] =>
        destruct (Erasure.enable_typed_erasure (erasure_config o)); [discriminate heq|]
      | context [Pipeline_utils.inductives_mapping o] =>
        destruct (Pipeline_utils.inductives_mapping o); [|discriminate heq]
      | context [check_wf_eprogram ?f p_er] =>
        destruct (check_wf_eprogram f p_er) eqn:hwf; [|discriminate heq]
      end).
    all: discriminate heq. }
  exists sg. split; first reflexivity.
  set (q := (wrap_env p_er.1, fo_gen.wrap sg (fo_key p A) (fo_key p B) p_er.2)).
  set (ie := inductive_env_east q.1).
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put compM.failwith Pipeline_utils.ret compM.runState compM.compM compM.errorT
    debug_msg get_options] in heq.
  destruct w.
  repeat (cbv beta iota zeta in heq; fold p_er q ie in heq;
    match type of heq with
    | context [debug o] => destruct (debug o)
    | context [Pipeline_utils.time o] => destruct (Pipeline_utils.time o)
    | context [Erasure.enable_typed_erasure (erasure_config o)] =>
      destruct (Erasure.enable_typed_erasure (erasure_config o)); [discriminate heq|]
    | context [Pipeline_utils.inductives_mapping o] =>
      destruct (Pipeline_utils.inductives_mapping o); [|discriminate heq]
    | context [check_wf_eprogram ?f p_er] =>
      destruct (check_wf_eprogram f p_er) eqn:hwf; [|discriminate heq]
    | context [check_wf_eprogram ?f q] =>
      destruct (check_wf_eprogram f q) eqn:hwfq; [|discriminate heq]
    | context [fo_gen_checks ?a ?b ?c ?d] =>
      destruct (fo_gen_checks a b c d) eqn:hchk; [|discriminate heq]
    | context [convert_fun_anf ?a ?b ?c ?d ?e ?f ?g ?h ?i] =>
      destruct (convert_fun_anf a b c d e f g h i) as [[|e_anf] []] eqn:hcvt;
        [discriminate heq|]
    | context [run_anf_pipeline ?a ?b ?c] =>
      destruct (run_anf_pipeline a b c) as [[|r'] log'] eqn:hrun; [discriminate heq|];
      destruct r' as [[[[[[[[? ?] ?] ?] ?] ?] ?] ?] e']
    | context [PS.is_empty ?s] => destruct (PS.is_empty s) eqn:hemp; [|discriminate heq]
    | context [check_string_layout ?a ?b] =>
      destruct (check_string_layout a b) eqn:hlay; [|discriminate heq]
    end).
  all: try (cbv beta iota zeta in heq; injection heq as h1 _; subst r).
  all: split; [by try exact hwf|].
  all: split; [by try exact hchk|].
  all: split; [by try exact hwfq|].
  all: split; [by try exact hlay|].
  all: do 3 eexists; split; [exact hcvt|split; [exact hrun|]].
  all: exact hemp.
Qed.

(** * The open pipeline on an erased program *)

Lemma lambda_glob_eval_env_fuel_gen {efl : EEnvFlags} Σ :
  wf_glob Σ -> lambda_glob Σ ->
  forall kn decl body, declared_constant Σ kn decl -> cst_body decl = Some body ->
  exists src_v f t, eval_env_fuel (Hf:=LambdaBox_resource_fuel) Σ [] body (Val src_v) f t /\ f = <0>.
Proof.
  intros hwf hv kn decl body hd hb.
  eapply (lambda_glob_declared _ hwf hv) in hd; tea.
  destruct decl as [[|]] => //. noconf hb. cbn in hd.
  destruct hd as [na [b ->]]. do 3 eexists. split. constructor. constructor. now cbn.
Qed.

Lemma lambda_glob_add_decl kn m Σ : lambda_glob Σ -> lambda_glob (add_decl kn (InductiveDecl m) Σ).
Proof. rewrite /add_decl. case: lookup_env => [_|] h //. now constructor. Qed.

Lemma lambda_glob_wrap_env Σ : lambda_glob Σ -> lambda_glob (wrap_env Σ).
Proof. intros h. now apply lambda_glob_add_decl, lambda_glob_add_decl. Qed.

(** [erased_open_string_correct] with the post-condition of the erasure pipeline replaced by
    [lambda_glob]. *)
Lemma lbox_open_string_correct (q : eprogram) :
  wf_eprogram (certirocq_flags env_flags) q ->
  lambda_glob q.1 ->
  let Σ := q.1 in
  let ie := inductive_env_east Σ in
  forall tE tS tb, string_tags (top_tgm default_ctor_tag default_ind_tag ie) tE tS tb ->
  forall body Sg Sg' S' C_env C r y h f0 k z x cm s_in s_out v_in f_in t_in v_out f t,
    @wellformed (certirocq_flags env_flags) Σ 1 body ->
    anf_cvt_rel_global fun_fun_tag default_ctor_tag (top_tgm default_ctor_tag default_ind_tag ie)
      Sg (List.rev Σ) [] cm C_env Sg' ->
    anf_cvt_rel fun_fun_tag default_ctor_tag (top_tgm default_ctor_tag default_ind_tag ie) cm
      Sg' body [y] S' C r ->
    ~ y \in Sg -> ~ y \in cmap_vars cm -> ~ h \in cmap_vars cm -> x <> f0 -> x <> k ->
    @wellformed (certirocq_flags env_flags) Σ 0 (e_of_string s_in) ->
    src_eval Σ [] (e_of_string s_in) (Val v_in) f_in t_in ->
    src_eval Σ [v_in] body (Val v_out) f t ->
    pipeline_correctness.fs_value_to_term v_out = e_of_string s_out ->
    exists c tr,
      bstep_fuel (top_cenv default_ctor_tag default_ind_tag ie)
        (M.set x (string_val tE tS tb s_in) (M.empty val))
        (app_prog fun_fun_tag C_env C r y h f0 k z x) c (Res (string_val tE tS tb s_out)) tr.
Proof.
  intros wf' vg Σ ie tE tS tb hst body Sg Sg' S' C_env C r y h f0 k z x cm s_in s_out v_in f_in
    t_in v_out f t hwb hg hc hy hycm hhcm hxf0 hxk hws hin hev hout.
  have wfp := proj1 wf'.
  have wf : wf_env_east ie by apply (wf_env_inductive (efl := certirocq_flags env_flags)), wfp.
  have hglob_wf : forall kn decl b, declared_constant Σ kn decl -> cst_body decl = Some b ->
      @wellformed (certirocq_flags env_flags) Σ 0 b = true.
  { destruct wf' as [wfΣ _]. intros kn decl b hdecl hb.
    eapply (lookup_env_wellformed (efl := certirocq_flags (switch_off_box env_flags))) in hdecl; tea.
    destruct decl; cbn in hdecl, hb. now subst cst_body. }
  eapply (@anf_open_string_correct fun_fun_tag kon_fun_tag default_ctor_tag default_ind_tag
            (top_tgm default_ctor_tag default_ind_tag ie) cm
            (top_cenv default_ctor_tag default_ind_tag ie) Σ (certirocq_flags env_flags) eq_refl).
  - now apply convert_env_inj.
  - apply convert_env_reg.
  - pose proof (cenv_tgm_coh default_ctor_tag default_ind_tag ie wf) as hcoh. cbn zeta in hcoh.
    unfold top_cenv, top_tgm. destruct convert_env as [[[[] ?] ?] ?]. exact hcoh.
  - intros kn decl hl hb hbody.
    eapply lambda_glob_eval_env_fuel_gen in hb; tea. destruct hb as [srcv [f' [t' [ev eq]]]].
    now exists srcv, f', t'.
  - intros kn decl b srcv f' t' hd hbody hev'.
    eapply lambda_glob_eval_env_fuel_gen in hd; tea. destruct hd as [srcv' [f'' [t'' [ev eqf]]]].
    eapply eval_val_exact_det in hev'; tea. destruct hev' as [eq [eq' eq'']].
    now subst.
  - exact hglob_wf.
  - exact (M.empty _).
  - exact (proj1 wf').
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - instantiate (1 := []). intros s. reflexivity.
  all: try first [exact hwb | exact hg | exact hc | exact hy | exact hycm | exact hhcm
                 | exact hxf0 | exact hxk | exact hev].
  all: try (eapply (eval_preserves_wf _); [exact hglob_wf | constructor | exact hws | exact hin]).
  all: try exact hst.
  Unshelve. all: try exact eq_refl.
  all: try exact (eval_string_rel _ _ _ _ _ (efl := certirocq_flags env_flags) _ _ _ hst _ _ _ _ _ hin).
  all: try exact (fs_value_to_term_string _ _ _ _ _ (efl := certirocq_flags env_flags) _ _ _ hst _ _ hout).
Qed.

(** [CertiRocq_pipeline_fun_correct] for the facts of [CertiRocq_pipeline_fo_inv]. *)
Theorem pipeline_lbox_correct (next_id : positive) (o : Options) (q : eprogram) r e_anf data log :
  (100 <= next_id)%positive ->
  wf_eprogram (certirocq_flags env_flags) q ->
  lambda_glob q.1 ->
  convert_fun_anf fun_fun_tag default_ctor_tag (M.empty _) default_ind_tag next_id []
    (inductive_env_east q.1) (List.rev q.1) q.2 = (compM.Ret e_anf, data) ->
  run_anf_pipeline next_id (make_anf_options o) (anf_program_of e_anf data) = (compM.Ret r, log) ->
  PS.is_empty (fundefs_fv (functions (anf_exp r))) = true ->
  let x := next_id in
  let Σ' := q.1 in
  anf_env r = M.empty _ /\
  occurs_free (anf_exp r) \subset [set x] /\
  unique_bindings (anf_exp r) /\
  (forall y, bound_var (anf_exp r) y -> (x < y)%positive) /\
  closed_fundefs (functions (anf_exp r)) /\
  forall na body, q.2 = tLambda na body ->
  forall tE tS tb, string_tags (string_tgm Σ') tE tS tb ->
  forall s_in s_out v_in f_in t_in v_out f t,
    @wellformed (certirocq_flags env_flags) Σ' 0 (e_of_string s_in) ->
    src_eval Σ' [] (e_of_string s_in) (Val v_in) f_in t_in ->
    src_eval Σ' [v_in] body (Val v_out) f t ->
    fs_value_to_term v_out = e_of_string s_out ->
    exists c tr,
      @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) bounds.trace_res
        (M.set x (string_val tE tS tb s_in) (M.empty _)) (anf_exp r) c
        (Res (string_val tE tS tb s_out)) tr.
Proof.
  intros hnid hwf hlg hcvt hrun' hemp x Σ'.
  fold Σ' in hcvt.
  have hwfm := proj2 hwf.
  destruct (convert_fun_anf_corresp fun_fun_tag default_ctor_tag default_ind_tag
              (inductive_env_east Σ') Σ' (efl := certirocq_flags env_flags) eq_refl
              (M.empty _) [] (proj1 hwf) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
              (fun _ => eq_refl) (convert_env_reg _ _ _) next_id _ _ _ hwfm hcvt)
    as (na & body & cm & Sg' & S' & C_env & C & r0 & hmain & hg & hc & ->).
  destruct (app_prog_scoping fun_fun_tag default_ctor_tag _ _ _ _ _ _ _ _ _ r0
              (next_id + 1)%positive (next_id + 2)%positive (next_id + 3)%positive
              (next_id + 4)%positive (next_id + 5)%positive next_id hg hc)
    as (hofe & hube & hxe & hdis & hycm & hhcm).
  1-6: unfold Ensembles.In; lia.
  { repeat constructor; cbn; lia. }
  revert hemp.
  apply run_anf_pipeline_inv in hrun'
    as (c & e' & c' & hnv & hcc & hctag & hanf & -> & -> & ->).
  intros hemp. cbn in hnv, hcc, hctag, hanf.
  destruct (convert_fun_anf_cenv _ _ _ _ _ _ _ _ _ _ _ hcvt) as (hcenv0 & htags & hlt).
  rewrite -hcc -hctag in htags hlt. rewrite -hcc in hcenv0.
  have hok := cenv_ok_init c htags hlt.
  set (cenv0 := top_cenv default_ctor_tag default_ind_tag (inductive_env_east Σ')).
  have hws : identifiers.well_scoped (app_prog fun_fun_tag C_env C r0 (next_id + 1)
      (next_id + 2) (next_id + 3) (next_id + 4) (next_id + 5) next_id)%positive by split.
  have hmax : (max_var (app_prog fun_fun_tag C_env C r0 (next_id + 1)
      (next_id + 2) (next_id + 3) (next_id + 4) (next_id + 5) next_id) 1 < state.next_var c)%positive.
  { rewrite hnv. apply Pos.lt_add_r. }
  destruct (anf_pipeline_correct cenv0 (make_anf_options o) next_id _ c hws hmax I)
    as (e'' & c'' & heq & [hun _] & _ & [habove _] & n & m & hrel).
  rewrite hanf in heq. injection heq as <- <-.
  have hext : cenv_extends cenv0 (state.cenv c').
  { rewrite /cenv0 -hcenv0. exact (anf_pipeline_cenv_extends _ _ _ _ _ _ hok hanf). }
  have hofe' : occurs_free e' \subset [set x].
  { eapply Included_trans; [eapply R_n_exp_fv; exact hrel|exact hofe]. }
  split; [reflexivity|]. split; [exact hofe'|]. split; [exact hun|]. split; [exact habove|].
  split.
  { split; [|intros ? []]. intros v hv. apply (proj1 (fundefs_fv_correct _)) in hv.
    exfalso. eapply (proj1 (PS.is_empty_spec _) hemp). apply PS.elements_spec1.
    apply SetoidList.In_InA; [exact _|exact hv]. }
  intros na' body' hmain' tE tS tb hst s_in s_out v_in f_in t_in v_out f t hws_in hin hev hout.
  rewrite hmain' in hmain. injection hmain as _ hbody. subst body'.
  have hwb : @wellformed (certirocq_flags env_flags) Σ' 1 body.
  { move: hwfm. rewrite hmain' /=. intros hw. exact hw. }
  destruct (lbox_open_string_correct q hwf hlg
              tE tS tb hst body (fun v => (next_id + 6 <= v)%positive) Sg' S' C_env C r0
              (next_id + 1)%positive (next_id + 2)%positive (next_id + 3)%positive
              (next_id + 4)%positive (next_id + 5)%positive next_id cm s_in s_out v_in f_in t_in v_out f t
              hwb hg hc) as (c1 & t1 & hev1); try assumption.
  1-3: unfold Ensembles.In; lia.
  apply (@bstep_fuel_transfer _ _ _ _ (nat * nat) _ _ bounds.trace_res (fun _ _ h => h)) in hev1
    as [t2 hev2].
  assert (Htr : RelationClasses.Transitive preserves_fv) by (clear; now firstorder).
  destruct (R_n_exp_string_open cenv0 clo_tag preserves_fv (post_prop cenv0) (fun _ _ h => h)
              _ _ _ _ _ _ x _ _ _ _ _ _ _ hofe hrel hev2) as (c3 & t3 & hev3).
  apply (bstep_fuel_transfer (trace' := nat * nat) hext) in hev3 as [t4 hev4].
  now exists c3, t4.
Qed.

(** * From the source program to the Asm behaviours *)

End GuardFo.

From Stdlib Require Import ssrbool.
From compcert Require Import lib.Integers common.Errors common.Events common.Globalenvs
  common.Behaviors cfrontend.Clight.
From compcert Require Ctypes Asm.
From CertiRocq.Codegen Require Import Behaviors_determ Harness Harness_correct Harness_input
  Harness_input_correct Clight_to_Asm LambdaANF_to_C.
From CertiRocq.Compiler Require Import pipeline_correctness_Asm.

Section GuardFoIO.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
#[local] Remove Hints fake_guard_impl : typeclass_instances.

(* keep [cbn] from running the erasure pipeline *)
#[local] Arguments erased_wt : simpl never.

Lemma reads_improves l b b' : behavior_improves b' b -> reads l b -> reads l b'.
Proof.
  intros [<-|(t0 & -> & beh2 & ->)] hr; [exact hr|].
  intros t (beh'' & h). apply hr.
  destruct beh'' as [| | |t1]; try discriminate h. cbn in h. injection h as ->.
  exists (behavior_app t1 beh2). now rewrite behavior_app_assoc.
Qed.

Lemma isSome_exists {T} (x : option T) : isSome x -> exists y, x = Some y.
Proof. destruct x; [now eexists|discriminate]. Qed.

(** Behaviours of the Asm program refine those of the Clight program. *)
Lemma io_clight_to_asm pc tp s out :
  transf_clight2_program pc = OK tp ->
  (forall beh, program_behaves (Clight.semantics2 pc) beh ->
   reads (in_ints (string_bytes s)) beh ->
   (exists rs, length rs = length (string_bytes out) /\
      beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
   oom_after (in_ints (string_bytes s)) beh) ->
  forall beh, program_behaves (Asm.semantics tp) beh ->
  reads (in_ints (string_bytes s)) beh ->
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros htp hc beh hbeh hreads.
  destruct (transf_clight2_program_preservation _ _ htp _ hbeh) as (beh' & hbeh' & himp).
  destruct (hc beh' hbeh' (reads_improves _ _ _ himp hreads))
    as [(rs & hlen & ->) | (l1 & l2 & ev & hl & hoom & hpre)].
  - left. exists rs. split; [exact hlen|]. exact (improves_terminates _ _ _ _ himp eq_refl).
  - right. exists l1, l2, ev. split; [exact hl|]. split; [exact hoom|].
    exact (improves_prefix _ _ _ hpre himp).
Qed.

(** The input may end with a newline. *)
Theorem certirocq_fo_iop_clight (next_id : positive) (o : Options) (p : Ast.Env.program)
  (A B a : Ast.term) (w : PCUICAst.term) st st' r :
  (* the source program: [p.2 : A -> B] applied to the value [a : A] (first-order types [A], [B]
     are checked by the compiler, see [fo_table]) *)
  forall hwt_p : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥,
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, Ast.tApp p.2 [a]) ∥ ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] (Ast.tApp p.2 [a])
      B ∥ ->
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, a) ∥ ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] a A ∥ ->
  TemplateProgram.eval_template_program (p.1, a) a ->
  PCUICEtaExpand.expanded
    (PCUICProgram.global_env_ext_map_global_env_ext
       (TemplateToPCUIC.trans_template_program p).1).1 []
    (TemplateToPCUIC.trans_template_program p).2 ->
  (* verified erasure passes only, no inductive mappings *)
  enable_typed_erasure (erasure_config o) = false ->
  enable_unsafe (erasure_config o) = no_unsafe_passes ->
  Pipeline_utils.inductives_mapping o = [] ->
  (* the compiler runs *)
  (100 <= next_id)%positive ->
  runState (CertiRocq_pipeline_fo next_id A B p hwt_p) o st = (compM.Ret r, st') ->
  forall body_name nparam prims nenv names header prog pc gc_inv,
  (0 < nparam)%nat ->
  compile body_name bodyId [next_id] nparam prims (anf_exp r) (anf_cenv r) nenv =
    compM.Ret (names, header, prog) ->
  make_harness_input_program (Ctypes.prog_defs prog) = compM.Ret pc ->
  runtime_input_spec (anf_cenv r) (globalenv pc) gc_inv ->
  (* [p.2 a] evaluates to [w] in the PCUIC translation *)
  eval_app_fo_pcuic p a w ->
  let Σ' := (erased_wt o p hwt_p).1 in
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print (fo_of_value Σ' (tree_in p a))) rest in
  let out := print (fo_of_value Σ' (tree_outp p w)) in
  forall beh, program_behaves (Clight.semantics2 pc) beh ->
  reads (in_ints (string_bytes s)) beh ->
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros hwt_p hwt hax hty hwt_in hty_in hval_in hexp htyped hunsafe himap hid
    hrun body_name nparam prims nenv names header prog pc gc_inv hnp hC hmk hspec hev
    Σ' rest hrest s out beh hbeh hreads.
  have hinv := CertiRocq_pipeline_fo_inv _ _ _ _ _ _ _ _ _ hrun. cbv zeta in hinv.
  destruct hinv as (sg & htab & hwf & hchk & hwfq & hlay & e_anf & data & log & hcvt & hrun' & hemp).
  apply check_wf_eprogram_spec in hwf. rewrite certirocq_check_flags_false in hwf.
  apply check_wf_eprogram_spec in hwfq. rewrite certirocq_check_flags_false in hwfq.
  have [hfo_in [hfo hsound]] := fo_table_spec _ _ _ _ htab.
  have hpost := @erased_wt_post guard o p hwt_p.
  cbn in hpost. unfold all_env_flags in hpost. cbn in hpost. destruct hpost as [_ [vg]].
  have hlg := lambda_glob_wrap_env _ vg.
  have hchk' := hchk. rewrite /fo_gen_checks in hchk'.
  move/andP: hchk' => [/andP [/andP [/andP [/andP [/andP [hdecl hcl] herr] hnames] hA] hB] _].
  have hin := tree_in_sorted p a A hwt_in hty_in hfo_in hval_in sg hsound hcl hA.
  have hout := tree_outp_sorted p a B hwt hty hfo sg hsound hcl hB w hev.
  have happ := erased_program_app_fo_proof o p a hwt_p A hwt hunsafe himap hwt_in hty_in
    hfo_in hval_in sg hsound hcl hA hdecl hwf
    (mapping_app_proof o p a A B hwt himap hax hty hfo hwt_in hty_in hfo_in hval_in sg hsound hcl hA hexp).
  destruct (erased_app_fo_evalp o p a hwt_p A B hwt hunsafe himap hty hfo
              hwt_in hty_in hfo_in hval_in sg hsound hcl hA hB hdecl hwf happ w hev)
    as (wv & [hevE] & hrel).
  destruct (fo_wrapper_pipeline_premises Σ' sg (fo_key p A) (fo_key p B) (erased_wt o p hwt_p).2 _ _ hchk (proj1 hwf)
              (proj2 hwf) hin hout wv hevE hrel rest hrest)
    as (hws_in & (f_in & t_in & hin_ev) & (f & t & hbody) & hfs).
  destruct (pipeline_lbox_correct next_id o _ r e_anf data log hid hwfq hlg hcvt hrun' hemp)
    as (_ & hofe & hub & habove & hclf & hmain).
  destruct (check_string_layout_sound _ _ hlay) as (tE & tS & hst & hsl).
  destruct (hmain _ _ eq_refl tE tS _ hst _ _ _ _ _ _ _ _ hws_in hin_ev hbody hfs) as (c & tr & hbs).
  rewrite -!str_val_string_val in hbs.
  have hid' : forall y, bound_var (anf_exp r) y -> (100 <= y)%positive.
  { intros y hy. exact (Pos.lt_le_incl _ _ (Pos.le_lt_trans _ _ _ hid (habove y hy))). }
  have hnb : ~ bound_var (anf_exp r) next_id.
  { intros hb. exact (Pos.lt_irrefl _ (habove _ hb)). }
  have hne : out <> String.EmptyString.
  { apply print_wf_nonempty. apply: (fo_sorted_gen_wf_fo _ _ _ _ hnames hdecl hout).
    exact: fo_sorted_gen_not_box hB herr hout. }
  exact (harness_input_behaves (fuel := nat) (trace := nat * nat) body_name nparam prims
           (anf_exp r) (anf_cenv r) nenv names header prog pc gc_inv tE tS _ next_id s out c tr
           hnp hub hid' hofe hclf hid hnb hC hmk hspec (sl_empty _ _ _ _ hsl)
           (sl_cons _ _ _ _ hsl) (sl_byte _ _ _ _ hsl) hbs hne beh hbeh hreads).
Qed.

(** [certirocq_fo_iop_clight] for the Asm program [tp] produced by CompCert's backend. *)
Theorem certirocq_fo_iop (next_id : positive) (o : Options) (p : Ast.Env.program)
  (A B a : Ast.term) (w : PCUICAst.term) st st' r :
  (* the source program: [p.2 : A -> B] applied to the value [a : A] (first-order types [A], [B]
     are checked by the compiler, see [fo_table]) *)
  forall hwt_p : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥,
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, Ast.tApp p.2 [a]) ∥ ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] (Ast.tApp p.2 [a])
      B ∥ ->
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, a) ∥ ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] a A ∥ ->
  TemplateProgram.eval_template_program (p.1, a) a ->
  PCUICEtaExpand.expanded
    (PCUICProgram.global_env_ext_map_global_env_ext
       (TemplateToPCUIC.trans_template_program p).1).1 []
    (TemplateToPCUIC.trans_template_program p).2 ->
  (* verified erasure passes only, no inductive mappings *)
  enable_typed_erasure (erasure_config o) = false ->
  enable_unsafe (erasure_config o) = no_unsafe_passes ->
  Pipeline_utils.inductives_mapping o = [] ->
  (* the compiler runs *)
  (100 <= next_id)%positive ->
  runState (CertiRocq_pipeline_fo next_id A B p hwt_p) o st = (compM.Ret r, st') ->
  forall body_name nparam prims nenv names header prog pc tp gc_inv,
  (0 < nparam)%nat ->
  compile body_name bodyId [next_id] nparam prims (anf_exp r) (anf_cenv r) nenv =
    compM.Ret (names, header, prog) ->
  make_harness_input_program (Ctypes.prog_defs prog) = compM.Ret pc ->
  transf_clight2_program pc = OK tp ->
  runtime_input_spec (anf_cenv r) (globalenv pc) gc_inv ->
  (* [p.2 a] evaluates to [w] in the PCUIC translation *)
  eval_app_fo_pcuic p a w ->
  let Σ' := (erased_wt o p hwt_p).1 in
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print (fo_of_value Σ' (tree_in p a))) rest in
  let out := print (fo_of_value Σ' (tree_outp p w)) in
  forall beh, program_behaves (Asm.semantics tp) beh ->
  reads (in_ints (string_bytes s)) beh ->
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros hwt_p hwt hax hty hwt_in hty_in hval_in hexp htyped hunsafe himap hid
    hrun body_name nparam prims nenv names header prog pc tp gc_inv hnp hC hmk htp hspec hev.
  cbv zeta. intros rest hrest.
  apply: (io_clight_to_asm _ _ _ _ htp).
  exact: (certirocq_fo_iop_clight next_id o p A B a w st st' r hwt_p hwt hax hty hwt_in hty_in
    hval_in hexp htyped hunsafe himap hid hrun body_name nparam prims nenv names header prog pc
    gc_inv hnp hC hmk hspec hev rest hrest).
Qed.

(** Template-level version *)
Theorem certirocq_fo_io (next_id : positive) (o : Options) (p : Ast.Env.program)
  (A B a v : Ast.term) w w' r :
  (* the source program: [p.2 : A -> B] applied to the value [a : A] (first-order types [A], [B]
     are checked by the compiler, see [fo_table]) *)
  forall hwt_p : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥,
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, Ast.tApp p.2 [a]) ∥ ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] (Ast.tApp p.2 [a])
      B ∥ ->
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, a) ∥ ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] a A ∥ ->
  TemplateProgram.eval_template_program (p.1, a) a ->
  PCUICEtaExpand.expanded
    (PCUICProgram.global_env_ext_map_global_env_ext
       (TemplateToPCUIC.trans_template_program p).1).1 []
    (TemplateToPCUIC.trans_template_program p).2 ->
  (* verified erasure passes only, no inductive mappings *)
  enable_typed_erasure (erasure_config o) = false ->
  enable_unsafe (erasure_config o) = no_unsafe_passes ->
  Pipeline_utils.inductives_mapping o = [] ->
  (* the compiler runs *)
  (100 <= next_id)%positive ->
  runState (CertiRocq_pipeline_fo next_id A B p hwt_p) o w = (compM.Ret r, w') ->
  forall body_name nparam prims nenv names header prog pc tp gc_inv,
  (0 < nparam)%nat ->
  compile body_name bodyId [next_id] nparam prims (anf_exp r) (anf_cenv r) nenv =
    compM.Ret (names, header, prog) ->
  make_harness_input_program (Ctypes.prog_defs prog) = compM.Ret pc ->
  transf_clight2_program pc = OK tp ->
  runtime_input_spec (anf_cenv r) (globalenv pc) gc_inv ->
  (* [p.2 a] evaluates to [v] *)
  Erasure.eval_template_program_mapping
    (Pipeline_utils.inductives_mapping o, (p.1, Ast.tApp p.2 [a])) v ->
  let Σ' := (erased_wt o p hwt_p).1 in
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print (fo_of_value Σ' (tree_in p a))) rest in
  let out := print (fo_of_value Σ' (tree_out p v)) in
  forall beh, program_behaves (Asm.semantics tp) beh ->
  reads (in_ints (string_bytes s)) beh ->
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros hwt_p hwt hax hty hwt_in hty_in hval_in hexp htyped hunsafe himap hid
    hrun body_name nparam prims nenv names header prog pc tp gc_inv hnp hC hmk htp hspec hev.
  exact: certirocq_fo_iop hwt_p hwt hax hty hwt_in hty_in hval_in hexp htyped hunsafe
    himap hid hrun body_name nparam prims nenv names header prog pc tp gc_inv hnp hC hmk htp hspec
    (eval_app_fo_pcuic_template p a B hwt hty v hev).
Qed.
End GuardFoIO.
