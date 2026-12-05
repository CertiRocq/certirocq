(** Compiling a program [g : String.t -> String.t] once, to an open LambdaANF program whose
    single free variable is the runtime input. *)
From Stdlib Require Import ssreflect ZArith List Lia Ensembles Relations.Relations Classes.RelationClasses.
From MetaRocq.Common Require Import Transform BasicAst Kernames.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed EProgram EWcbvEval.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure CheckWellformed.
From MetaRocq.Template Require TemplateProgram.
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
From CertiRocq.Compiler Require Import string_value open_adequacy.
Import ListNotations Monads MonadNotation ETransform EImplementLazyForce EImplementBox EWcbvEval.

(** * The compiler *)

(** ANF conversion of [main = tLambda na body] applied to the input [x := next_id]. *)
Section ConvertFun.
  Context (func_tag default_tag : positive) (prim_map : M.t primitive) (default_itag : positive)
          (next_id : positive) (prims : list (primitive * positive)).

  Definition fun_vars : var * var * var * var * var * var :=
    (next_id, (next_id + 1)%positive, (next_id + 2)%positive, (next_id + 3)%positive,
     (next_id + 4)%positive, (next_id + 5)%positive).

  Definition convert_fun_prog (tgm : conId_map) (gd : EAst.global_declarations) (main : EAst.term)
    : @compM' unit exp :=
    let '(x, y, h, f0, k, z) := fun_vars in
    '(cm, C_env) <- convert_global_decls func_tag default_tag prim_map tgm prims (fun _ => None) gd [] ;;
    match main with
    | tLambda _ body =>
      '(r, C) <- convert_anf func_tag default_tag prim_map tgm prims cm body
                   (add_var_name new_var_map y) None ;;
      ret (app_prog func_tag C_env C r y h f0 k z x)
    | _ => failwith "convert_fun_anf: the program is not a lambda"
    end.

  Definition convert_fun_anf (ie : ienv) (gd : EAst.global_declarations) (main : EAst.term)
    : error exp * comp_data :=
    let tgm := top_tgm default_tag default_itag ie in
    let '(_, cenv, ctag, itag, _) := convert_env default_tag default_itag ie in
    let ftag := (func_tag + 1)%positive in
    let fenv : fun_env := M.set func_tag (1%N, (0%N::nil)) (M.empty _) in
    let comp_d := pack_data (next_id + 6)%positive ctag itag ftag cenv fenv (M.empty _) (M.empty nat) [] in
    let '(res_err, (comp_d', _)) := run_compM (convert_fun_prog tgm gd main) comp_d tt in
    (res_err, comp_d').
End ConvertFun.

Section Pipeline.
  Context (next_id : positive) (prims : list (primitive * positive)).

  Definition compile_LambdaANF_fun : CertiRocqTrans LambdaBoxEAstTerm LambdaANF_FullTerm :=
    fun src =>
      debug_msg "Translating from LambdaBox (EAst) to LambdaANF (ANF, open)" ;;
      LiftErrorCertiRocqTrans "LambdaANF ANF (open)"
        (fun (p : LambdaBoxEAstTerm) =>
           let prim_env := make_prim_env prims in
           let ie := inductive_env_east (fst p) in
           match convert_fun_anf fun_fun_tag default_ctor_tag prim_env default_ind_tag next_id
                   prims ie (List.rev (fst p)) (snd p) with
           | (compM.Ret e, data) =>
             let (_, ctag, itag, ftag, cenv, fenv, nenv, _, _) := data in
             Ret (M.empty _, prim_env, cenv, ctag, itag, nenv, fenv, M.empty _, e)
           | (compM.Err s, _) => Err s
           end) src.

  (** Code generation with imports needs the top-level functions to be closed. *)
  Definition check_closed_fundefs (p : LambdaANF_FullTerm) : pipelineM LambdaANF_FullTerm :=
    let '(_, _, _, _, _, _, _, _, e) := p in
    if PS.is_empty (fundefs_fv (functions e)) then ret p
    else failwith "The top-level functions are not closed".

  (** The pipeline for [g : String.t -> String.t]: the result is open in [next_id]. *)
  Definition CertiRocq_pipeline_fun (o : Options) (p : Ast.Env.program)
    (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
    (hmap : is_true (wf_template_inductives_mapping (fst p) o.(inductives_mapping)))
    : pipelineM LambdaANF_FullTerm :=
    p <- compile_LambdaBoxEAst prims o.(erasure_config) o.(inductives_mapping) p hwt hmap ;;
    check_axioms prims p ;;
    check_wellformed (certirocq_check_flags (match prims with [] => false | _ => true end)) p ;;
    p <- compile_LambdaANF_fun p ;;
    p <- compile_LambdaANF next_id p ;;
    check_closed_fundefs p.
End Pipeline.

(** * Correctness *)

Notation src_eval Σ := (@eval_env_fuel nat LambdaBox_resource_fuel LambdaBox_resource_trace Σ).

Lemma CertiRocq_pipeline_fun_inv nid p o hwt hmap w r w' :
  runState (CertiRocq_pipeline_fun nid [] o p hwt hmap) o w = (compM.Ret r, w') ->
  let p_er := erase_program [] (erasure_config o) (Pipeline_utils.inductives_mapping o) p hwt hmap in
  let ie := inductive_env_east p_er.1 in
  find_axioms [] [] p_er.1 = [] /\
  check_wf_eprogram (certirocq_check_flags false) p_er /\
  exists e_anf data log,
    convert_fun_anf fun_fun_tag default_ctor_tag (M.empty _) default_ind_tag nid []
      ie (List.rev p_er.1) p_er.2 = (compM.Ret e_anf, data) /\
    run_anf_pipeline nid (make_anf_options o) (anf_program_of e_anf data) = (compM.Ret r, log) /\
    PS.is_empty (fundefs_fv (functions (anf_exp r))) = true.
Proof.
  intros heq.
  unfold CertiRocq_pipeline_fun, compile_LambdaBoxEAst, check_axioms, check_wellformed,
    check_closed_fundefs, compile_LambdaANF_fun,
    Pipeline_utils.LiftCertiRocqTrans, Pipeline_utils.debug_msg, Pipeline_utils.get_options,
    compile_LambdaANF,
    Pipeline_utils.LiftErrorCertiRocqTrans, Pipeline_utils.LiftErrorLogCertiRocqTrans,
    Pipeline_utils.timePhase_opt, AstCommon.timePhase in heq.
  set (p_er := erase_program _ _ _ _ _ _) in *.
  set (ie := inductive_env_east p_er.1).
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put compM.failwith Pipeline_utils.ret compM.runState compM.compM compM.errorT
    debug_msg get_options] in heq.
  destruct w.
  repeat (cbv beta iota zeta in heq; fold p_er ie in heq;
    match type of heq with
    | context [debug o] => destruct (debug o)
    | context [Pipeline_utils.time o] => destruct (Pipeline_utils.time o)
    | context [find_axioms ?a ?b ?c] => destruct (find_axioms a b c) eqn:hax; [|discriminate heq]
    | context [check_wf_eprogram ?f ?p] =>
      destruct (check_wf_eprogram f p) eqn:hwf; [|discriminate heq]
    | context [convert_fun_anf ?a ?b ?c ?d ?e ?f ?g ?h ?i] =>
      destruct (convert_fun_anf a b c d e f g h i) as [[|e_anf] []] eqn:hcvt;
        [discriminate heq|]
    | context [run_anf_pipeline ?a ?b ?c] =>
      destruct (run_anf_pipeline a b c) as [[|r'] log'] eqn:hrun; [discriminate heq|];
      destruct r' as [[[[[[[[? ?] ?] ?] ?] ?] ?] ?] e']
    | context [PS.is_empty ?s] => destruct (PS.is_empty s) eqn:hemp; [|discriminate heq]
    end).
  all: try (cbv beta iota zeta in heq; injection heq as h1 _; subst r).
  all: split; [exact hax|split; [exact hwf|]].
  all: do 3 eexists; split; [exact hcvt|split; [exact hrun|]].
  all: exact hemp.
Qed.

Lemma runState_bind {R W A B} (m : compM R W A) (f : A -> compM R W B) r w :
  compM.runState (Monad.bind m f) r w =
  (let '(x, w') := compM.runState m r w in
   match x with compM.Err e => (compM.Err e, w') | compM.Ret a => compM.runState (f a) r w' end).
Proof. destruct m as [m]. cbv [Monad.bind compM.MonadErrorT compM.MonadState compM.runState]. cbn. destruct (m r w) as [[] ?]; reflexivity. Qed.

Section FunCorresp.
  Context (func_tag default_tag default_itag : positive) (ie : ienv) (Σ : global_context).
  Local Notation tgm := (top_tgm default_tag default_itag ie).
  Context {efl : EEnvFlags} (HnoAxioms : has_axioms = false)
          (prim_map : M.t Pipeline_utils.primitive) (prims : list (Pipeline_utils.primitive * positive))
          (Hwf_glob : wf_glob Σ)
          (HnoVar : has_tVar = false) (HnoEvar : has_tEvar = false) (HnoCoFix : has_tCoFix = false)
          (HnoLazy : has_tLazy_Force = false) (Hblocks : cstr_as_blocks = true)
          (HnoArray : has_primarray = false)
          (no_prims : forall s, find_prim prims s = None)
          (Htgm : registered_constructors tgm Σ).

  Lemma convert_fun_anf_corresp next_id main e comp_d' :
    wellformed Σ 0 main = true ->
    convert_fun_anf func_tag default_tag prim_map default_itag next_id prims ie (List.rev Σ) main =
      (compM.Ret e, comp_d') ->
    exists na body cm Sg' S' C_env C r,
      main = tLambda na body /\
      anf_cvt_rel_global func_tag default_tag tgm (fun v => (next_id + 6 <= v)%positive)
        (List.rev Σ) [] cm C_env Sg' /\
      anf_cvt_rel func_tag default_tag tgm cm Sg' body [(next_id + 1)%positive] S' C r /\
      e = (app_prog func_tag C_env C r
            (next_id + 1) (next_id + 2) (next_id + 3) (next_id + 4) (next_id + 5) next_id)%positive.
  Proof.
    intros Hwf Hrun.
    unfold convert_fun_anf in Hrun. destruct convert_env as [[[[ie0 cenv0] ctag] itag] dcm].
    unfold run_compM, convert_fun_prog, fun_vars in Hrun.
    rewrite runState_bind in Hrun.
    set (comp_d := pack_data _ _ _ _ _ _ _ _ _) in Hrun.
    set (Sg := fun v => (next_id + 6 <= v)%positive).
    assert (HΣ_top : Σ = List.app (List.rev (List.rev Σ)) ([] : global_context)).
    { rewrite rev_involutive app_nil_r. reflexivity. }
    assert (Hcm_empty : forall s d, lookup_constant ([] : global_context) s = Some d ->
                                    lookup_const ([] : const_map) s <> None).
    { intros s d Hlk. discriminate. }
    pose proof (@anf_cvt_global_corresp func_tag default_tag prim_map tgm prims efl Σ Hwf_glob
                  HnoAxioms HnoVar HnoEvar HnoCoFix HnoLazy Hblocks HnoArray no_prims
                  (List.rev Σ) [] [] Sg HΣ_top Hcm_empty Htgm tt (comp_d, tt)) as Hg.
    assert (Hfresh : fresh Sg (state.next_var comp_d)).
    { intros v hv. unfold Sg, Ensembles.In. cbn in hv. lia. }
    specialize (Hg Hfresh).
    destruct compM.runState as [[e0 | [cm C_env]] [s1 u1]]; [discriminate|]. destruct u1.
    destruct Hg as (Sg' & Hglob & Hfr & Hcm).
    destruct main; try discriminate.
    rewrite runState_bind in Hrun.
    cbn [wellformed] in Hwf. apply Bool.andb_true_iff in Hwf as [_ Hwf].
    pose proof (@anf_cvt_exp_corresp func_tag default_tag prim_map tgm prims cm efl Σ
                  HnoVar HnoEvar HnoCoFix HnoLazy Hblocks HnoArray no_prims Hcm Htgm
                  main [(next_id + 1)%positive] (add_var_name new_var_map (next_id + 1)%positive) Sg'
                  Hwf (var_map_correct_cons _ _ _ var_map_correct_nil) tt (s1, tt) Hfr) as He.
    destruct compM.runState as [[e1 | [r C]] [s2 u2]]; [discriminate|].
    destruct He as (S' & Hcvt & _).
    cbn in Hrun. injection Hrun as <- _.
    do 8 eexists. split; [reflexivity|]. split; [exact Hglob|]. split; [exact Hcvt|reflexivity].
  Qed.
End FunCorresp.

Lemma convert_fun_anf_cenv func_tag default_tag prim_map default_itag next_id prims ie gd main
  res comp_d :
  convert_fun_anf func_tag default_tag prim_map default_itag next_id prims ie gd main =
    (res, comp_d) ->
  state.cenv comp_d = top_cenv default_tag default_itag ie /\
  tags_between (state.cenv comp_d) default_tag (nect_ctor_tag comp_d) /\
  (default_tag < nect_ctor_tag comp_d)%positive.
Proof.
  unfold convert_fun_anf, top_cenv, convert_fun_prog, fun_vars.
  have := convert_env_tags default_tag default_itag ie.
  destruct convert_env as [[[[ie' ce] ct] it] dcm] => htags.
  set (prog := Monad.bind _ _).
  set (c0 := pack_data _ _ _ _ _ _ _ _ _).
  have hpres : pres same_cenv prog.
  { subst prog. repeat (pres_step || apply pres_convert_global_decls).
    all: destruct main; repeat (pres_step || apply pres_convert_anf). }
  unfold run_compM. specialize (hpres c0 tt).
  destruct (compM.runState prog tt (c0, tt)) as [r [c' []]]. intros [= <- <-].
  cbn in hpres. destruct hpres as [hc ht]. rewrite hc ht. cbn. now split.
Qed.

Section AppScoping.
  Context (func_tag default_tag : positive) (tgm : conId_map).

  Lemma app_prog_scoping S gd cm C_env Sg body S' C r y h f0 k z x :
    anf_cvt_rel_global func_tag default_tag tgm S gd [] cm C_env Sg ->
    anf_cvt_rel func_tag default_tag tgm cm Sg body [y] S' C r ->
    ~ x \in S -> ~ y \in S -> ~ h \in S -> ~ f0 \in S -> ~ k \in S -> ~ z \in S ->
    NoDup [x; y; h; f0; k; z] ->
    let e := app_prog func_tag C_env C r y h f0 k z x in
    occurs_free e \subset [set x] /\ unique_bindings e /\ ~ bound_var e x /\
    Disjoint _ (bound_var e) (occurs_free e) /\ ~ y \in cmap_vars cm /\ ~ h \in cmap_vars cm.
  Proof.
    intros hg hc hx hy hh hf0 hk hz hnd e.
    destruct (anf_cvt_global_scoping _ _ _ _ _ _ _ _ _ hg) as (hSg & hbvg & hubg & hofg & hcm).
    destruct (proj1 (anf_cvt_bound_vars func_tag default_tag tgm cm) _ _ _ _ _ _ hc)
      as (hS & hbv & hub).
    destruct (proj1 (anf_cvt_occurs_free func_tag default_tag tgm cm) _ _ _ _ _ _ hc)
      as (hof & hr).
    have hstem := proj1 bound_stem_var C_env.
    have hstemC := proj1 bound_stem_var C.
    rewrite cmap_vars_nil in hofg hcm.
    inversion hnd as [|? ? hn1 hnd1]; subst. inversion hnd1 as [|? ? hn2 hnd2]; subst.
    inversion hnd2 as [|? ? hn3 hnd3]; subst. inversion hnd3 as [|? ? hn4 hnd4]; subst.
    inversion hnd4 as [|? ? hn5 _]; subst. cbn [List.In] in *.
    have hofe : occurs_free e \subset [set x].
    { subst e; unfold app_prog.
      rewrite occurs_free_Efun occurs_free_fundefs_Fcons occurs_free_fundefs_Fnil.
      rewrite_strat (repeat (outermost (choice occurs_free_Eletapp occurs_free_Ehalt))).
      cbn [name_in_fundefs].
      have hof1 := occurs_free_ctx_app C (Ehalt r).
      rewrite occurs_free_Ehalt in hof1.
      have hof2 := occurs_free_ctx_app C_env
        (Efun (Fcons h func_tag [y] (C |[ Ehalt r ]|) Fnil) (Ehalt h)).
      rewrite occurs_free_Efun occurs_free_fundefs_Fcons occurs_free_fundefs_Fnil in hof2.
      rewrite occurs_free_Ehalt in hof2. cbn [name_in_fundefs] in hof2.
      sets. }
    have hbve : bound_var e \subset
                  FromList [f0; h; y; k; z] :|: bound_var_ctx C_env :|: bound_var_ctx C.
    { subst e; unfold app_prog.
      rewrite_strat (repeat (outermost (choice bound_var_Efun bound_var_fundefs_Fcons
        bound_var_fundefs_Fnil bound_var_Eletapp bound_var_Ehalt bound_var_app_ctx))).
      cbn [FromList List.In]. sets. }
    split; [exact hofe|]. split.
    { subst e; unfold app_prog. ub.
      all: try match goal with |- ~ ?X ?v => change (~ v \in X) end.
      all: rewrite_strat (repeat (outermost (choice bound_var_Efun bound_var_fundefs_Fcons
        bound_var_fundefs_Fnil bound_var_Eletapp bound_var_Ehalt bound_var_app_ctx))).
      all: cbn [FromList List.In]; sets. }
    split; [|split; [|split]].
    - intros hb. apply hbve in hb. sets.
    - eapply Disjoint_Included_r; [exact hofe|]. constructor. intros v [v' hb hv].
      inversion hv; subst. apply hbve in hb. sets.
    - intros hc'. sets.
    - intros hc'. sets.
  Qed.
End AppScoping.


Lemma erased_open_string_correct econf (p_er : eprogram) :
  Transform.post (certirocq_post_metarocq_pipeline econf) p_er ->
  wf_eprogram (certirocq_flags env_flags) p_er ->
  let Σ := p_er.1 in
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
  intros hp wf' Σ ie tE tS tb hst body Sg Sg' S' C_env C r y h f0 k z x cm s_in s_out v_in f_in
    t_in v_out f t hwb hg hc hy hycm hhcm hxf0 hxk hws hin hev hout.
  cbn in hp. unfold all_env_flags in hp. cbn in hp.
  match goal with
  | [ _ : EProgram.wf_eprogram ?fl p_er /\ _ |- _ ] => set (efl := fl) in *
  end.
  destruct hp as [wfp [vg]].
  have wf : wf_env_east ie by apply wf_env_inductive, wfp.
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
    eapply lambda_glob_eval_env_fuel in hb; tea.
    destruct hb as [srcv [f' [t' [ev eq]]]]. now exists srcv, f', t'. apply wfp.
  - intros kn decl b srcv f' t' hd hbody hev'.
    eapply lambda_glob_eval_env_fuel in hd; tea. 2:apply wfp.
    destruct hd as [srcv' [f'' [t'' [ev eqf]]]].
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
  all: try exact (eval_string_rel _ _ _ _ _ _ _ _ hst _ _ _ _ _ hin).
  all: try exact (fs_value_to_term_string _ _ _ _ _ _ _ _ hst _ _ hout).
  all: try exact hst.
  Unshelve. exact eq_refl.
Qed.
(** The LambdaANF pipeline on an open program whose free variable [x] holds a string: with or
    without the apply pass of [-O 2] ([anf_pipeline_correct_apply], [anf_pipeline_correct]), the
    target computes the same string, with the final table of constructors. *)
Lemma anf_pipeline_string_open next_id o e c e' c' x :
  tags_between (state.cenv c) default_ctor_tag (nect_ctor_tag c) ->
  (default_ctor_tag < nect_ctor_tag c)%positive ->
  anf_pipeline next_id (make_anf_options o) e c = (compM.Ret e', c') ->
  identifiers.well_scoped e ->
  (max_var e 1 < state.next_var c)%positive ->
  occurs_free e \subset [set x] ->
  occurs_free e' \subset [set x] /\
  unique_bindings e' /\
  (forall y, bound_var e' y -> (next_id < y)%positive) /\
  forall tE tS tb s s_out cin cout,
    @bstep_fuel (state.cenv c) nat fuel_res (nat * nat) bounds.trace_res
      (M.set x (string_val tE tS tb s) (M.empty _)) e cin (Res (string_val tE tS tb s_out)) cout ->
    exists cin' cout',
      @bstep_fuel (state.cenv c') nat fuel_res (nat * nat) bounds.trace_res
        (M.set x (string_val tE tS tb s) (M.empty _)) e' cin' (Res (string_val tE tS tb s_out)) cout'.
Proof.
  intros htags hlt hanf hws hmax hfv.
  have hok := cenv_ok_init c htags hlt.
  have hext := anf_pipeline_cenv_extends _ _ _ _ _ _ hok hanf.
  destruct (apply_on (make_anf_options o)) eqn:hap.
  - (* with the apply pass: the target runs with the final table, which has the two closure
       constructors in one type; the source table has none of them *)
    have hclo : M.get clo_tag (state.cenv c) = None.
    { destruct (M.get clo_tag (state.cenv c)) eqn:h => //.
      apply htags in h. rewrite /clo_tag /default_ctor_tag in h. lia. }
    have [hc1 hc2] := anf_pipeline_closure_ctors _ _ _ _ _ _ hok hap hanf.
    destruct (anf_pipeline_correct_apply _ _ hext hclo
                (ex_intro _ _ (ex_intro _ _ (conj hc1 (conj hc2 eq_refl))))
                (make_anf_options o) next_id hap e c hws hmax I)
      as (e'' & c'' & heq & [hun _] & _ & [habove _] & n & m & l & hrel).
    rewrite hanf in heq. injection heq as <- <-.
    split.
    { eapply Included_trans; [eapply apply_link.R_ap_fv; exact hrel|exact hfv]. }
    split; [exact hun|]. split; [exact habove|].
    intros tE tS tb s s_out cin cout hev.
    exact (R_ap_string_open _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfv hrel hev).
  - destruct (anf_pipeline_correct (state.cenv c) (make_anf_options o) next_id hap e c hws hmax I)
      as (e'' & c'' & heq & [hun _] & _ & [habove _] & n & m & hrel).
    rewrite hanf in heq. injection heq as <- <-.
    split.
    { eapply Included_trans; [eapply R_n_exp_fv; exact hrel|exact hfv]. }
    split; [exact hun|]. split; [exact habove|].
    intros tE tS tb s s_out cin cout hev.
    assert (Htr : RelationClasses.Transitive preserves_fv) by (clear; now firstorder).
    destruct (R_n_exp_string_open (state.cenv c) clo_tag preserves_fv (post_prop (state.cenv c))
                (fun _ _ h => h) _ _ _ _ _ _ x _ _ _ _ _ _ _ hfv hrel hev) as (c3 & t3 & hev3).
    apply (bstep_fuel_transfer (trace' := nat * nat) hext) in hev3 as [t4 hev4].
    now exists c3, t4.
Qed.

Theorem CertiRocq_pipeline_fun_correct (next_id : positive) (o : Options) (p : Ast.Env.program)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o))
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥) w w' r :
  (100 <= next_id)%positive ->
  runState (CertiRocq_pipeline_fun next_id [] o p hwt hmap) o w = (compM.Ret r, w') ->
  let x := next_id in
  let Σ' := (erased_program o p hwt hmap).1 in
  anf_env r = M.empty _ /\
  occurs_free (anf_exp r) \subset [set x] /\
  unique_bindings (anf_exp r) /\
  (forall y, bound_var (anf_exp r) y -> (x < y)%positive) /\
  closed_fundefs (functions (anf_exp r)) /\
  forall na body, (erased_program o p hwt hmap).2 = tLambda na body ->
  forall tE tS tb, string_tags (erased_tag_map o p hwt hmap) tE tS tb ->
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
  intros hnid hrun x Σ'.
  have pre := erasure_pipeline_pre (erasure_config o) _ _ hmap hwt.
  move: (CertiRocq_pipeline_fun_inv _ _ _ _ _ _ _ _ hrun).
  rewrite -/(erased_program o p hwt hmap).
  intros (_ & hwf & e_anf & data & log & hcvt & hrun' & hemp).
  apply check_wf_eprogram_spec in hwf. rewrite certirocq_check_flags_false in hwf.
  have hpost : Transform.post (certirocq_post_metarocq_pipeline (erasure_config o))
                 (erased_program o p hwt hmap).
  { apply erasure_pipeline_post. rewrite /erased_program (erase_program_run _ _ _ _ _ pre).
    apply Transform.correctness. }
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
  destruct (anf_pipeline_string_open next_id o _ c e' c' x htags hlt hanf hws hmax hofe)
    as (hofe' & hun & habove & hstr).
  split; [reflexivity|]. split; [exact hofe'|]. split; [exact hun|]. split; [exact habove|].
  split.
  { split; [|intros ? []]. intros v hv. apply (proj1 (fundefs_fv_correct _)) in hv.
    exfalso. eapply (proj1 (PS.is_empty_spec _) hemp). apply PS.elements_spec1.
    apply SetoidList.In_InA; [exact _|exact hv]. }
  intros na' body' hmain' tE tS tb hst s_in s_out v_in f_in t_in v_out f t hws_in hin hev hout.
  rewrite hmain' in hmain. injection hmain as _ hbody. subst body'.
  have hwb : @wellformed (certirocq_flags env_flags) Σ' 1 body.
  { move: hwfm. rewrite hmain' /=. intros hw. exact hw. }
  destruct (erased_open_string_correct (erasure_config o) (erased_program o p hwt hmap) hpost hwf
              tE tS tb hst body (fun v => (next_id + 6 <= v)%positive) Sg' S' C_env C r0
              (next_id + 1)%positive (next_id + 2)%positive (next_id + 3)%positive
              (next_id + 4)%positive (next_id + 5)%positive next_id cm s_in s_out v_in f_in t_in v_out f t
              hwb hg hc) as (c1 & t1 & hev1); try assumption.
  1-3: unfold Ensembles.In; lia.
  apply (@bstep_fuel_transfer _ _ _ _ (nat * nat) _ _ bounds.trace_res (fun _ _ h => h)) in hev1
    as [t2 hev2].
  rewrite /cenv0 -hcenv0 in hev2.
  exact (hstr _ _ _ _ _ _ _ hev2).
Qed.
