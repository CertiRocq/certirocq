(** * Correctness of the generated wrapper [wrap sig A B g] in [wrap_env Σ'] *)

From Stdlib Require Import ssreflect ssrbool List NArith Lia.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Erasure Require Import EAst EWellformed ELiftSubst.
From MetaRocq.Erasure Require EGlobalEnv EWcbvEval EFirstorder.
From MetaRocq.Erasure.StepIndex Require Values EvalStepIndex EvalToEvalSI SubstLemmas.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From MetaRocq.ErasurePlugin Require Import Erasure.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_correct.
From CertiRocq.LambdaBox_to_LambdaANF Require eval_SI_to_fuel_sem.
From CertiRocq.Compiler Require Import metarocq_pipeline pipeline_correctness fo_print fo_sig
  string_value fo_gen fo_gen_print_correct fo_gen_parse_correct erasure_app_fo.

Import ListNotations.
Local Open Scope list_scope.

Notation src_eval Σ := (@eval_env_fuel nat LambdaBox_resource_fuel LambdaBox_resource_trace Σ).
Local Notation efl := (certirocq_flags env_flags).

(** ** From λbox evaluation to [fuel_sem] in an environment of first-order trees *)

Fixpoint si_of_tree (t : term) : Values.value :=
  match t with
  | tConstruct i c args => Values.vConstruct i c (map si_of_tree args)
  | _ => Values.vBox
  end.

Fixpoint si_of_btree (b : Values.value) (t : term) : Values.value :=
  match t with
  | tConstruct i c args => Values.vConstruct i c (map (si_of_btree b) args)
  | _ => b
  end.

Section ToFuel.
  Context (Σ : global_context) (hΣ : @wf_glob efl Σ).
  Local Notation block := (EFirstorder.firstorder_evalue_block Σ).

  Lemma block_lookup i n m :
    EGlobalEnv.lookup_constructor_pars_args Σ i n = Some (0, m) ->
    isSome (EGlobalEnv.lookup_constructor Σ i n).
  Proof. rewrite /EGlobalEnv.lookup_constructor_pars_args. by case: EGlobalEnv.lookup_constructor. Qed.

  Lemma si_of_tree_wf t : block t -> @Values.wellformed_val efl Σ (si_of_tree t).
  Proof.
    apply: (EFirstorder.firstorder_evalue_block_elim Σ
      (P := fun t => @Values.wellformed_val efl Σ (si_of_tree t))) => i n args hl _ hP.
    rewrite /= (block_lookup _ _ _ hl) hl length_map /= eqb_refl andb_true_r /=.
    apply/forallb_forall => x /in_map_iff [y [<- hy]]. by move/Forall_forall: hP; apply.
  Qed.

  Lemma si_of_tree_term t : block t -> Values.term_of_val (si_of_tree t) = t.
  Proof.
    apply: (EFirstorder.firstorder_evalue_block_elim Σ
      (P := fun t => Values.term_of_val (si_of_tree t) = t)) => i n args _ _ hP /=.
    rewrite map_map. f_equal. exact: map_id_Forall hP.
  Qed.

  Local Notation cvt_vals := (@eval_SI_to_fuel_sem.convert_vals efl eq_refl eq_refl eq_refl eq_refl Σ).
  Local Notation cvt_list := (@eval_SI_to_fuel_sem.convert_list efl eq_refl eq_refl eq_refl eq_refl Σ).

  Lemma cvt_list_trees ts :
    Forall (fun t => forall h, cvt_vals (si_of_tree t) h = fs_of_tree t) ts ->
    forall h, eval_SI_to_fuel_sem.convert_list' Σ cvt_vals (map si_of_tree ts) h = map fs_of_tree ts.
  Proof.
    elim=> {ts} [|t ts ht _ IH] h //=. by rewrite ht IH.
  Qed.

  Lemma si_of_tree_cvt t : block t -> forall h, cvt_vals (si_of_tree t) h = fs_of_tree t.
  Proof.
    apply: (EFirstorder.firstorder_evalue_block_elim Σ
      (P := fun t => forall h, cvt_vals (si_of_tree t) h = fs_of_tree t)) => i n args _ _ hP h /=.
    f_equal. exact: cvt_list_trees.
  Qed.

  Lemma si_of_btree_wf b t : @Values.wellformed_val efl Σ b -> bblock Σ t ->
    @Values.wellformed_val efl Σ (si_of_btree b t).
  Proof.
    move=> hb. move: t. apply: (bblock_elim Σ (fun t => @Values.wellformed_val efl Σ (si_of_btree b t)))
      => // i n args hl _ hP.
    rewrite /= (block_lookup _ _ _ hl) hl length_map /= eqb_refl andb_true_r /=.
    apply/forallb_forall => x /in_map_iff [y [<- hy]]. by move/Forall_forall: hP; apply.
  Qed.

  Lemma si_of_btree_term b t : Values.term_of_val b = EImplementBox.iBox -> bblock Σ t ->
    Values.term_of_val (si_of_btree b t) = EImplementBox.implement_box t.
  Proof.
    move=> hb. move: t. apply: (bblock_elim Σ (fun t =>
      Values.term_of_val (si_of_btree b t) = EImplementBox.implement_box t)).
    - by rewrite implement_box_box.
    - move=> i n args _ _ hP. rewrite implement_box_con /= map_map. f_equal.
      elim: hP => {args} [|a args ha _ IH] //=. by rewrite ha IH.
  Qed.

  Lemma cvt_list_btrees b bv ts :
    Forall (fun t => forall h, cvt_vals (si_of_btree b t) h = fs_of_btree bv t) ts ->
    forall h, eval_SI_to_fuel_sem.convert_list' Σ cvt_vals (map (si_of_btree b) ts) h =
      map (fs_of_btree bv) ts.
  Proof.
    elim=> {ts} [|t ts ht _ IH] h //=. by rewrite ht IH.
  Qed.

  Lemma si_of_btree_cvt b bv t : (forall h, cvt_vals b h = bv) -> bblock Σ t ->
    forall h, cvt_vals (si_of_btree b t) h = fs_of_btree bv t.
  Proof.
    move=> hb. move: t. apply: (bblock_elim Σ (fun t =>
      forall h, cvt_vals (si_of_btree b t) h = fs_of_btree bv t)) => // i n args _ _ hP h /=.
    f_equal. exact: cvt_list_btrees.
  Qed.
End ToFuel.

(** [eval_to_fuel_sem] ([pipeline_correctness.v]) in an environment of step-indexed values. *)
Lemma eval_to_fuel_vals (Σ : global_context) Γ fvs u v :
  @wf_glob efl Σ -> forallb (@Values.wellformed_val efl Σ) Γ ->
  (forall h, eval_SI_to_fuel_sem.convert_list' Σ
     (@eval_SI_to_fuel_sem.convert_vals efl eq_refl eq_refl eq_refl eq_refl Σ) Γ h = fvs) ->
  @wellformed efl Σ #|Γ| u ->
  @EWcbvEval.eval final_wcbv_flags Σ (SubstLemmas.substlg (map Values.term_of_val Γ) 0 u) v ->
  exists fv, @evals_to nat LambdaBox_resource_fuel LambdaBox_resource_trace Σ fvs u fv /\
    fs_value_to_term fv = v.
Proof.
  move=> hΣ hwfΓ hcv hu hev.
  destruct (@EvalToEvalSI.eval_eval_SI efl final_wcbv_flags
    Σ Γ _ v u eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hΣ hu hwfΓ hev
    eq_refl) as (n & w & heq & hsi).
  have hwfw : @Values.wellformed_val efl Σ w.
  { exact (@EvalStepIndex.eval_SI_wellformed_val efl Σ _ u w n eq_refl eq_refl eq_refl hΣ hwfΓ hu hsi). }
  have [f [tr hstep]] := @eval_SI_to_fuel_sem.evalSI_to_fuel_sem efl
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Σ hΣ nat
    LambdaBox_resource_fuel LambdaBox_resource_trace _ u w n hwfΓ hwfw eq_refl hu hsi.
  move: hstep. rewrite /eval_SI_to_fuel_sem.convert_list hcv => h.
  eexists; split; first by do 2 eexists; exact: eval_step h.
  by rewrite fs_value_to_term_convert.
Qed.

(** Values related to trees with erased fields. *)
Lemma vrel_fs_value C s fv :
  ErasureFirstorderGen.fo_erel_block C s (fs_value_to_term fv) -> vrel s fv.
Proof.
  move=> h. apply: (erasure_app_fo.fo_erel_block_elim C
    (fun s w => forall fv, fs_value_to_term fv = w -> vrel s fv) _ _ s _ h fv eq_refl)
    => [w0 fv0 _|i n sargs args _ _ hP]; first by constructor.
  case=> [[ind c] vs|vs na b|vs mfix idx|pv] /=.
  - move=> [-> <- hvs].
    have -> : (i, c) = dcon_of_con i (N.to_nat c) by rewrite /dcon_of_con N2Nat.id.
    constructor. subst args.
    elim: vs sargs hP => [|v vs IH] sargs hP; inversion hP; subst; constructor; auto.
  - move=> he. have := substl_lambda (map fs_value_to_term vs) na b. by rewrite he.
  - move=> he. have := substl_fix (map fs_value_to_term vs) mfix idx. by rewrite he.
  - by [].
Qed.

(** ** Strings *)

Lemma rev_rev_acc s acc : String.rev String.EmptyString (String.rev acc s) = String.rev s acc.
Proof. by elim: s acc => [|b s IH] acc //=; rewrite IH. Qed.

Lemma rev_involutive s : String.rev String.EmptyString (String.rev String.EmptyString s) = s.
Proof. by rewrite rev_rev_acc. Qed.

Lemma append_empty s : String.append s String.EmptyString = s.
Proof. by elim: s => [|b s /= ->]. Qed.

Lemma e_of_string_sorted s : fo_sorted string_sig (FoTy string_ind []) (e_of_string s).
Proof.
  elim: s => [|b s IH]; first by econstructor; [reflexivity|constructor].
  econstructor; first reflexivity. constructor; last by constructor; [exact IH|constructor].
  by case: b; (econstructor; [reflexivity|exact: Forall2_nil]).
Qed.

Section StringEnv.
  Context (Σ : global_context) (hstr : string_declared Σ).

  Lemma e_of_string_block s : EFirstorder.firstorder_evalue_block Σ (e_of_string s).
  Proof. exact: fo_sorted_evalue_block hstr (e_of_string_sorted s). Qed.

  Lemma e_of_string_wf k s : @wellformed efl Σ k (e_of_string s).
  Proof. apply: erasure_app_fo.fo_block_wellformed => //. exact: e_of_string_block. Qed.
End StringEnv.

Lemma vstr_to_term s : fs_value_to_term (vstr s) = e_of_string s.
Proof. exact: fs_of_tree_sorted (e_of_string_sorted s). Qed.

(** ** The wrapper *)

Definition ibox_mfix : mfixpoint term :=
  [{| dname := nNamed "reccall"; dbody := tLambda nAnon (tRel 1); rarg := 0 |}].

Lemma iBox_eq : EImplementBox.iBox = tFix ibox_mfix 0.
Proof. reflexivity. Qed.

Section Wrapper.
  Variables (Σ' : global_context) (sig : fo_sig) (A B : fo_ty) (g' tree_in tree_out : term).
  Hypotheses (hchk : fo_gen_checks Σ' sig A B = true) (hwfΣ : @wf_glob efl Σ')
    (hwfg : @wellformed efl Σ' 0 g')
    (hin : fo_sorted_gen sig A tree_in) (hout : fo_sorted_gen sig B tree_out).
  (** λbox evaluation of the application ([erasure_app_fo.erased_app_fo_eval]), to a value
      that agrees with the unboxed output tree outside of erased fields. *)
  Variable w : term.
  Local Notation a_in := (EImplementBox.implement_box (ErasureFirstorder.unbox_fo Σ' tree_in)).
  Hypotheses (hev : @EWcbvEval.eval final_wcbv_flags Σ' (tApp g' a_in) w)
    (hrel : ErasureFirstorderGen.fo_erel_block ErasureFirstorderGen.fo_ctrue
              (ErasureFirstorder.unbox_fo Σ' tree_out) w).

  Local Notation W := (wrap_env Σ').
  Local Notation evals := (@evals_to nat LambdaBox_resource_fuel LambdaBox_resource_trace W).
  Local Notation x_in := (fo_of_value Σ' tree_in).
  Local Notation x_out := (fo_of_value Σ' tree_out).

  Lemma checks_string : string_declared W.
  Proof. by move: hchk; rewrite /fo_gen_checks => /andP [_ ->]. Qed.

  Lemma checks_print : sig_lookup sig FoErased = None /\ isSome (sig_lookup sig B).
  Proof.
    move: hchk. rewrite /fo_gen_checks => /andP [/andP [/andP [/andP [/andP [_ he] _] _] hB] _].
    by case: sig_lookup he.
  Qed.

  Lemma checks_vis : fo_vis A = true.
  Proof.
    move: hchk. rewrite /fo_gen_checks => /andP [/andP [/andP [/andP [/andP [_ he] _] hA] _] _].
    by case: A hA he => //= ->.
  Qed.

  Lemma in_bblock : bblock W (ErasureFirstorder.unbox_fo Σ' tree_in).
  Proof.
    have [hdecl _] := fo_gen_checks_parse _ _ _ _ hchk.
    apply: (bblock_extends Σ'); first exact: extends_wrap_env.
    apply: unbox_fo_bblock. exact: sorted_gen_bblock hdecl hin.
  Qed.

  (** The value of the box in the wrapper's environment [input]. *)
  Definition box_si s := Values.vRecClos ibox_mfix 0 [si_of_tree (e_of_string s)].
  Definition box_fs s := ClosFix_v [vstr s] ibox_mfix 0.

  Lemma box_si_wf s : @Values.wellformed_val efl W (box_si s).
  Proof.
    have hstr := checks_string.
    rewrite /box_si /= (si_of_tree_wf W) /=; last exact: e_of_string_block.
    by rewrite /wf_fix_gen /test_def /=.
  Qed.

  Lemma box_si_cvt s h : @eval_SI_to_fuel_sem.convert_vals efl eq_refl eq_refl eq_refl eq_refl W
    (box_si s) h = box_fs s.
  Proof.
    rewrite /box_si /box_fs /=. do 2 f_equal. apply: si_of_tree_cvt.
    exact: e_of_string_block checks_string _.
  Qed.

  Lemma box_si_term s : Values.term_of_val (box_si s) = EImplementBox.iBox.
  Proof. reflexivity. Qed.

  (** [g' (tRel 1)] in the continuation's environment [rest; a; box; input]. *)
  Lemma app_in_env s : exists v,
    evals [vstr ""%bs; fs_of_btree (box_fs s) (ErasureFirstorder.unbox_fo Σ' tree_in); box_fs s; vstr s]
      (tApp g' (tRel 1)) v /\
    vrel (ErasureFirstorder.unbox_fo Σ' tree_out) v.
  Proof.
    have hW := wf_glob_wrap_env _ hwfΣ.
    have hstr := checks_string.
    have hbb := in_bblock.
    set Γ := [si_of_tree (e_of_string ""%bs); si_of_btree (box_si s) (ErasureFirstorder.unbox_fo Σ' tree_in);
      box_si s; si_of_tree (e_of_string s)].
    suff [v [hv hw]] : exists v,
      evals [vstr ""%bs; fs_of_btree (box_fs s) (ErasureFirstorder.unbox_fo Σ' tree_in); box_fs s; vstr s]
        (tApp g' (tRel 1)) v /\ fs_value_to_term v = w.
    { exists v; split; last by apply: vrel_fs_value; rewrite hw; exact: hrel.
      exact: hv. }
    apply: (eval_to_fuel_vals W Γ).
    - exact: hW.
    - have h1 : @Values.wellformed_val efl W (si_of_tree (e_of_string ""%bs)).
      { apply: si_of_tree_wf. exact: e_of_string_block. }
      have h2 : @Values.wellformed_val efl W (si_of_btree (box_si s) (ErasureFirstorder.unbox_fo Σ' tree_in)).
      { apply: si_of_btree_wf => //. exact: box_si_wf. }
      have h4 : @Values.wellformed_val efl W (si_of_tree (e_of_string s)).
      { apply: si_of_tree_wf. exact: e_of_string_block. }
      rewrite /Γ. cbn [forallb]. by rewrite h1 h2 box_si_wf h4.
    - move=> h /=. rewrite (si_of_tree_cvt W) ?(si_of_btree_cvt W _ (box_fs s)) ?box_si_cvt
        ?(si_of_tree_cvt W) //; try exact: e_of_string_block.
      exact: box_si_cvt.
    - have hg4 : @wellformed efl W 4 g'.
      { apply: (wellformed_up (k:=0) _ 4); last lia.
        exact: extends_wellformed hW (extends_wrap_env Σ') _ _ hwfg. }
      by rewrite /= hg4.
    - have hcg : closedn 0 g' := wellformed_closed hwfg.
      have hca : closedn 0 a_in.
      { apply: (@wellformed_closed efl W). exact: bblock_wellformed. }
      have -> : map Values.term_of_val Γ =
        [e_of_string ""%bs; a_in; EImplementBox.iBox; e_of_string s].
      { rewrite /Γ /= (si_of_tree_term W) ?(si_of_btree_term W) ?box_si_term ?(si_of_tree_term W) //;
          exact: e_of_string_block. }
      rewrite SubstLemmas.substlg_tApp (SubstLemmas.substlg_closed g' _ 0 0 hcg (le_n 0))
        (SubstLemmas.substlg_tRel [e_of_string ""%bs; a_in; EImplementBox.iBox; e_of_string s] 1 _ hca eq_refl).
      apply: EWcbvEval.weakening_eval_env hev; [exact: hW|exact: extends_wrap_env].
  Qed.

  (** The body of [wrap sig A B g'] on the reversed printed input (optionally newline-terminated). *)
  Theorem fo_wrapper_correct rest :
    rest = ""%bs \/ rest = newline ->
    evals [vstr (String.rev String.EmptyString (String.append (print x_in) rest))]
      (fo_wrapper sig A B g') (vstr (print x_out)).
  Proof.
    move=> hrest. have [hdecl [hnames hnoE]] := fo_gen_checks_parse _ _ _ _ hchk.
    set s_in := String.rev String.EmptyString (String.append (print x_in) rest).
    set kb := tLambda (nNamed "rest") (app2 (gen_print sig B) (tApp g' (tRel 1)) e_empty).
    apply: p_ev_letin; first by rewrite iBox_eq; exact: p_ev_fix.
    apply: (gen_top_correct W Σ' sig hdecl hnames hnoE A tree_in [box_fs s_in; vstr s_in] (box_fs s_in)
      _ _ rest (Clos_v [box_fs s_in; vstr s_in] (nNamed "a") kb)) => //.
    - exact: checks_vis.
    - rewrite p_str_fs -(rev_involutive (String.append (print x_in) rest)).
      apply: gen_rev_correct; [exact: evals_rel|exact: (evals_e_of_string _ _ ""%bs)].
    - exact: p_ev_lam.
    - eexists; split; first exact: p_ev_lam.
      have [herr hB] := checks_print. have [v [hv hvr]] := app_in_env s_in.
      exact: (gen_print_correct W Σ' sig B tree_out _ _ _ ""%bs v hdecl herr hB hout hvr hv
        (evals_e_of_string _ _ ""%bs)).
  Qed.

  (** The premises of [CertiRocq_pipeline_fun_correct] ([pipeline_fun.v]) for [wrap sig A B g'],
      whose erased environment is [wrap_env Σ'] and whose lambda body is [fo_wrapper sig A B g']. *)
  Corollary fo_wrapper_pipeline_premises rest :
    rest = ""%bs \/ rest = newline ->
    let s_in := String.rev String.EmptyString (String.append (print x_in) rest) in
    let s_out := print x_out in
    @wellformed efl W 0 (e_of_string s_in) /\
    (exists f_in t_in, src_eval W [] (e_of_string s_in) (Val (vstr s_in)) f_in t_in) /\
    (exists f t, src_eval W [vstr s_in] (fo_wrapper sig A B g') (Val (vstr s_out)) f t) /\
    fs_value_to_term (vstr s_out) = e_of_string s_out.
  Proof.
    move=> hrest s_in s_out. split; [|split; [|split]].
    - exact: e_of_string_wf checks_string 0 s_in.
    - exact: evals_e_of_string.
    - exact: fo_wrapper_correct.
    - exact: vstr_to_term.
  Qed.

  (** Without trailing newline. *)
  Corollary fo_wrapper_correct_nonl :
    evals [vstr (String.rev String.EmptyString (print x_in))] (fo_wrapper sig A B g') (vstr (print x_out)).
  Proof. rewrite -{1}(append_empty (print x_in)). apply: fo_wrapper_correct. by left. Qed.
End Wrapper.
