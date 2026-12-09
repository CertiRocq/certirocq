(** * Erasure of a function applied to the quotation of a run-time string *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import List.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Transform.
From MetaRocq.Template Require Ast WcbvEval Typing TemplateProgram.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram EGlobalEnv.
From Equations Require Import Equations.
From MetaRocq.Erasure Require EAstUtils ELiftSubst ECSubst EWcbvEval.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder.
From MetaRocq.ErasurePlugin Require Import Erasure.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env anf_correct
  anf_toplevel.
From CertiRocq.Compiler Require Import metarocq_pipeline pipeline correctness pipeline_correctness
  string_value.

Import ListNotations.
Open Scope bs_scope.

(** No constructor of [String.t] or [Byte.byte] is unboxed: arities 0 and 2. *)
Lemma unbox_fo_string Σ s : ErasureFirstorder.unbox_fo Σ (e_of_string s) = e_of_string s.
Proof.
  induction s as [|b s IH]; rewrite /= /e_of_byte /=.
  - by case: ifP.
  - rewrite IH. by case: ifP.
Qed.

(** ** Strengthening: evaluation only uses the declarations the term depends on
    (converse of [EWcbvEval.weakening_eval_env]). *)

Section Strengthen.
Import EAstUtils ELiftSubst ECSubst EWcbvEval.

Lemma extends_lookup_constructor_inv Σ Σ0 ind c :
  extends Σ Σ0 -> isSome (lookup_constructor Σ ind c) ->
  lookup_constructor Σ0 ind c = lookup_constructor Σ ind c.
Proof.
  move=> ex. rewrite /lookup_constructor /lookup_inductive /lookup_minductive.
  destruct (lookup_env Σ _) eqn:E => //=. by rewrite (ex _ _ E).
Qed.

Lemma eval_strengthen {efl : EEnvFlags} (Σ Σ0 : global_context) t v :
  has_tApp -> has_tCoFix = false -> has_tProj = false ->
  wf_glob Σ -> extends Σ Σ0 ->
  wellformed Σ 0 t ->
  @EWcbvEval.eval final_wcbv_flags Σ0 t v -> @EWcbvEval.eval final_wcbv_flags Σ t v.
Proof.
  move=> happ hcofix hproj wf ex wft ev. move: wft.
  have ewf := fun t v h => @EWcbvEval.eval_wellformed efl final_wcbv_flags Σ happ wf t v h.
  have nocofix : forall mfix idx args, wellformed Σ 0 (mkApps (tCoFix mfix idx) args) -> False.
  { move=> mfix idx args. rewrite wellformed_mkApps //= hcofix //. }
  induction ev => wft;
    try match goal with
      | H : with_constructor_as_block = false |- _ => discriminate H
      | H : is_true with_guarded_fix |- _ => discriminate H
      | H : is_true with_prop_case |- _ => discriminate H
      end.
  all: cbn [wellformed] in wft; rtoProp.
  all: try congruence.
  all: repeat match goal with
       | IH : is_true (wellformed _ 0 ?t) -> eval _ ?t ?v, H : is_true (wellformed _ 0 ?t) |- _ =>
           let e := fresh "e" in let w := fresh "w" in
           have e := IH H; have w := ewf _ _ H e; clear IH
       end.
  (* force: the body of the lazy value is well-formed *)
  all: try solve [eapply eval_force; [eassumption|]; apply IHev2;
    match goal with h : is_true (wellformed _ 0 (tLazy _)) |- _ => move: h => /= /andP [] // end].
  all: try solve [eapply eval_force_fix; [eassumption|eassumption|]; apply IHev2;
    match goal with E : cunfold_fix _ _ = Some (_, tLazy _), h : is_true (wellformed _ 0 (tFix _ _)) |- _ =>
      move: (wellformed_cunfold_fix _ _ _ _ h E) => /= /andP [] // end].
  all: try solve [exfalso; eauto].
  (* box *)
  all: try solve [eapply eval_box; eauto].
  (* beta *)
  all: try solve [eapply eval_beta; eauto; apply IHev3; cbn in w0; rtoProp;
                  eapply wellformed_csubst => //].
  (* zeta *)
  all: try solve [eapply eval_zeta; eauto; apply IHev2; eapply wellformed_csubst => //].
  (* atom *)
  all: try solve [constructor; destruct t => //; by destruct args].
  (* fix *)
  all: try solve [eapply eval_fix'; eauto; apply IHev3; cbn [wellformed]; rewrite happ w /= andb_true_r;
                  eapply wellformed_cunfold_fix; tea => //].
  (* delta *)
  all: try solve [
    move: H0; rewrite /lookup_constant; destruct (lookup_env Σ c) as [[d|]|] eqn:E => //= hb;
    have E' := ex _ _ E; red in isdecl; rewrite isdecl in E'; noconf E';
    eapply eval_delta; eauto; apply IHev;
    move/(lookup_env_wellformed wf): E; rewrite /wf_global_decl /= e //].
  (* case *)
  1:{ have hl : isSome (lookup_constructor Σ ind c) by (move: w => /=; rtoProp; intuition).
    have e1' : constructor_isprop_pars_decl Σ ind c = Some (false, pars, cdecl)
      by (move: e1; rewrite /constructor_isprop_pars_decl
            (extends_lookup_constructor_inv _ _ _ _ ex hl) //).
    eapply eval_iota_block; tea. apply IHev2.
    eapply wellformed_iota_red_brs; tea => //.
    move: w => /= /andP [_]. case: cstr_as_blocks; [move/andP => [] //|by destruct args]. }
  (* construct *)
  - match goal with E : lookup_constructor _ _ _ = Some _ |- _ =>
      rewrite (extends_lookup_constructor_inv _ _ _ _ ex H1) in E end.
    eapply eval_construct_block; tea.
    have hargs : forallb (wellformed Σ 0) args
      by (move: H0; case: cstr_as_blocks; [move/andP => [] //|by destruct args]).
    clear -a iha hargs. induction a; constructor; move: hargs => /= /andP [h1 h2].
    + by apply iha.
    + apply IHa => //; apply iha.
  - constructor. depelim X; try solve [constructor].
    move: H0; rewrite /a0 /= => /andP [/= hd hv]. constructor; eauto.
    clear -ev a hv. induction ev; constructor; move: hv => /= /andP [h1 h2].
    + by apply a.
    + apply IHev => //; apply a.
Qed.

End Strengthen.

Section ErasureApp.

  Context (o : Options) (p : Ast.Env.program).

  (** [p.2] applied to the quotation of [s] *)
  Definition app_program (s : String.t) : Ast.Env.program :=
    (p.1, Ast.tApp p.2 [tm_of_string s]).

  (** Standing assumptions: those of [CertiRocq_pipeline_firstorder], for every [app_program s]. *)
  Context (u : MetaRocq.Common.Levels.Instance.t).
  Context
    (Hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o))
    (Hwt : forall s,
       ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (app_program s) ∥)
    (Htyped : enable_typed_erasure (erasure_config o) = false)
    (Hunsafe : inductives_extraction (enable_unsafe (erasure_config o)) = false)
    (Hsm : string_mapping_id (Pipeline_utils.inductives_mapping o))
    (Hax : ErasureFirstorder.axiom_free p.1)
    (Hty : forall s,
       ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) []
           (Ast.tApp p.2 [tm_of_string s]) (Ast.tInd string_ind u) ∥)
    (Hfo : ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) string_ind)
    (Henv : string_env p)
    (Hwt_p : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥).
  Notation Σ' := (erased_program o p Hwt_p Hmap).1.
  Notation g' := (erased_program o p Hwt_p Hmap).2.
  (** The erased program of [p] is accepted by the backend, and strings are well-formed in it. *)
  Context
    (Hwf : wf_eprogram (certirocq_flags env_flags) (erased_program o p Hwt_p Hmap))
    (Hwf_str : forall s, @wellformed (certirocq_flags env_flags) Σ' 0 (e_of_string s)).

  (** ** Unfinished pieces *)

  (** Erasure commutes with the application to a string; the environment only grows. *)
  Hypothesis erased_program_app : forall s,
    (erased_program o (app_program s) (Hwt s) Hmap).2 = EAst.tApp g' (e_of_string s) /\
    extends Σ' (erased_program o (app_program s) (Hwt s) Hmap).1.

  (** ** λbox evaluation of the erased function on the erased input *)

  Lemma erased_app_eval s s_out :
    eval_template_program_mapping (Pipeline_utils.inductives_mapping o, app_program s)
      (tm_of_string s_out) ->
    ∥ @EWcbvEval.eval final_wcbv_flags Σ' (EAst.tApp g' (e_of_string s)) (e_of_string s_out) ∥.
  Proof.
    move=> hev.
    have pre := erasure_pipeline_pre (erasure_config o) (lbox_optimizations o) _ (app_program s) Hmap (Hwt s).
    have hpost : Transform.post (certirocq_post_metarocq_pipeline (erasure_config o) (lbox_optimizations o))
      (erased_program o (app_program s) (Hwt s) Hmap).
    { apply erasure_pipeline_post. rewrite /erased_program (erase_program_run _ _ _ _ _ _ pre).
      apply Transform.correctness. }
    destruct (Transform.preservation (erasure_pipeline (erasure_config o) (lbox_optimizations o)) _ _ pre hev)
      as (v_er & hev_er & hobs).
    rewrite -(erase_program_run _ _ _ _ _ _ pre) -/(erased_program o (app_program s) (Hwt s) Hmap) in hev_er hobs.
    destruct (erasure_obseq_firstorder o (app_program s) (Hwt s) Hmap string_ind u [] _ _ Htyped Hunsafe
      Hax (Hty s) Hfo hev hev_er) as [_ ->].
    rewrite (compile_value_box_mapping_string (app_program s)) // unbox_fo_string in hev_er.
    destruct hev_er as [hev_er].
    destruct (erased_program_app s) as [heq hext]. rewrite heq in hev_er.
    constructor.
    apply: (@eval_strengthen (certirocq_flags env_flags) _ _ _ _ _ _ _ (proj1 Hwf) hext _ hev_er) => //.
    cbn. by rewrite (proj2 Hwf) Hwf_str.
  Qed.

  (** Fuel-semantics form, as consumed by [anf_app]. *)
  Theorem erased_app_fuel_eval s s_out :
    eval_template_program_mapping (Pipeline_utils.inductives_mapping o, app_program s)
      (tm_of_string s_out) ->
    exists v f t,
      @eval_env_fuel nat LambdaBox_resource_fuel LambdaBox_resource_trace Σ' []
        (EAst.tApp g' (e_of_string s)) (Val v) f t /\
      fs_value_to_term v = e_of_string s_out.
  Proof.
    move=> /erased_app_eval [hev].
    have hwf : @wellformed (certirocq_flags env_flags) Σ' 0 (EAst.tApp g' (e_of_string s)).
    { cbn. by rewrite (proj2 Hwf) Hwf_str. }
    destruct (eval_to_fuel_sem _ _ _ (proj1 Hwf) hwf hev) as (v & f & t & hstep & heq).
    apply fuel_sem.eval_step in hstep. by exists v; do 2 eexists; split; [exact hstep|].
  Qed.

  (** When [g'] is a lambda (compile [fun s => g s]): the open-body evaluation consumed by
      [anf_app.anf_open_string_correct]. *)
  Corollary erased_app_fuel_eval_lam na e s s_out :
    g' = EAst.tLambda na e ->
    eval_template_program_mapping (Pipeline_utils.inductives_mapping o, app_program s)
      (tm_of_string s_out) ->
    exists v_in f_in t_in v f t,
      @eval_env_fuel nat LambdaBox_resource_fuel LambdaBox_resource_trace Σ' []
        (e_of_string s) (Val v_in) f_in t_in /\
      @eval_env_fuel nat LambdaBox_resource_fuel LambdaBox_resource_trace Σ' [v_in]
        e (Val v) f t /\
      fs_value_to_term v = e_of_string s_out.
  Proof.
    move=> hg /erased_app_fuel_eval [v [f [t [hev hv]]]]. rewrite hg in hev.
    inversion hev as [| ? ? ? ? ? hstep]; subst. inversion hstep; subst.
    - match goal with
      | H : eval_env_fuel _ _ (EAst.tLambda _ _) _ _ _ |- _ =>
          inversion H as [| ? ? ? ? ? hlam]; subst; inversion hlam; subst
      end.
      by do 6 eexists; split; [eassumption|split; [eassumption|]].
    - match goal with
      | H : eval_env_fuel _ _ (EAst.tLambda _ _) _ _ _ |- _ =>
          inversion H as [| ? ? ? ? ? hlam]; subst; inversion hlam
      end.
  Qed.

End ErasureApp.
