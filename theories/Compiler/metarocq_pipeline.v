Require Import Common.Common Common.compM Common.Pipeline_utils.
From Stdlib Require Import List.
Require Import maps_util.
From CertiRocq.Compiler Require Import recursor_inlining.
Require Import MetaRocq.Common.BasicAst.
From MetaRocq.Erasure Require Import EAst Erasure.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.Utils Require Import MRString.

Import Monads.
Import MonadNotation.
Import ListNotations.

From MetaRocq.Erasure Require Import EProgram ERemapInductives.
From MetaRocq.Erasure.Optimizations Require EBetaCorrect.
From MetaRocq.Common Require Import Transform.
From MetaRocq.ErasurePlugin Require Import ETransform.
From MetaRocq.ErasurePlugin.transforms Require Import RebuildWfEnv CoInductiveToInductive
  Unboxing ConstsToValues ImplementBox ImplementLazyForce.
From MetaRocq.ErasurePlugin.transforms Require Optimizations Inlining.
Import Transform.

Import EWellformed.
From MetaRocq.Erasure Require Import EImplementBox EImplementLazyForce.
Import TemplateProgram.
From MetaRocq.Utils Require Import MRSquash.
From MetaRocq.Erasure Require EGlobalEnv EPrimitive EWcbvEval.
From MetaRocq.Common Require EnvMap.
Require Import Compiler.ERemapLiterals.

(* Erasure applies every constant to [iBox]. Axioms and the constants implemented in C
   ([extracted]) are called without this argument, so [unforce_axioms] removes it. *)

Definition is_iBox (t : term) : bool :=
  match t with
  | tFix [ {| dbody := tLambda nAnon (tRel 1); rarg := 0 |} ] 0 => true
  | _ => false
  end.

(* Fails if MetaRocq changes [iBox] *)
Lemma is_iBox_iBox : is_iBox iBox = true.
Proof. reflexivity. Qed.

Section UnforceAxioms.
  (** [lkc] looks up constants: [EGlobalEnv.lookup_constant Σ] in the proofs, a map
      built once in [unforce_axioms_program]. *)
  Context (extracted : list kername) (lkc : kername -> option EAst.constant_body).

  Definition unforce_gen (kn : kername) : bool :=
    orb (existsb (fun kn' => ReflectEq.eqb kn kn') extracted)
        (match lkc kn with
         | Some cb => match cb.(cst_body) with None => true | Some _ => false end
         | None => false
         end).

  Fixpoint unforce_axioms_gen (t : term) : term :=
    match t with
    | tApp (tConst kn) arg =>
        if andb (unforce_gen kn) (is_iBox arg) then tConst kn else tApp (tConst kn) (unforce_axioms_gen arg)
    | tLambda nm bod => tLambda nm (unforce_axioms_gen bod)
    | tLetIn nm dfn bod => tLetIn nm (unforce_axioms_gen dfn) (unforce_axioms_gen bod)
    | tApp fn arg => tApp (unforce_axioms_gen fn) (unforce_axioms_gen arg)
    | tConstruct i m args => tConstruct i m (map unforce_axioms_gen args)
    | tCase i mch brs =>
        tCase i (unforce_axioms_gen mch) (map (fun br => (fst br, unforce_axioms_gen (snd br))) brs)
    | tFix mfix idx => tFix (map (EAst.map_def unforce_axioms_gen) mfix) idx
    | tCoFix mfix idx => tCoFix (map (EAst.map_def unforce_axioms_gen) mfix) idx
    | tProj p bod => tProj p (unforce_axioms_gen bod)
    | tPrim p => tPrim (EPrimitive.map_prim unforce_axioms_gen p)
    | tLazy t => tLazy (unforce_axioms_gen t)
    | tForce t => tForce (unforce_axioms_gen t)
    | tEvar ev args => tEvar ev (map unforce_axioms_gen args)
    | tVar _ | tRel _ | tBox | tConst _ => t
    end.

  Definition unforce_axioms_env_gen (Σ : EAst.global_context) : EAst.global_context :=
    map (fun d => (fst d, match snd d with
                          | ConstantDecl cb =>
                              ConstantDecl {| cst_body := option_map unforce_axioms_gen cb.(cst_body) |}
                          | InductiveDecl idecl => InductiveDecl idecl
                          end)) Σ.
End UnforceAxioms.

Notation unforce extracted Σ := (unforce_gen extracted (EGlobalEnv.lookup_constant Σ)).
Notation unforce_axioms extracted Σ := (unforce_axioms_gen extracted (EGlobalEnv.lookup_constant Σ)).
Notation unforce_axioms_env extracted Σ :=
  (unforce_axioms_env_gen extracted (EGlobalEnv.lookup_constant Σ) Σ).

(** The constants of [Σ], looked up in the map of the environment. *)
Definition map_lookup_constant (m : EnvMap.EnvMap.t global_decl) (kn : kername) :
  option EAst.constant_body :=
  match EnvMap.EnvMap.lookup kn m with
  | Some (ConstantDecl cb) => Some cb
  | _ => None
  end.

Definition unforce_axioms_program extracted (p : eprogram) : eprogram :=
  let lkc := map_lookup_constant (EnvMap.EnvMap.of_global_env (fst p)) in
  (unforce_axioms_env_gen extracted lkc (fst p), unforce_axioms_gen extracted lkc (snd p)).

(** The optional verified λ□ optimisations of MetaRocq ([Optimizations.optimize_transforms])
    run by CertiRocq: the ones selected in [o], without the implementation of boxes and of
    lazy/force, which CertiRocq always runs itself at the end of its pipeline. *)
Definition certirocq_optimizations (o : LboxOptimizations) : Optimizations.optimizations :=
  let o := o.(metarocq_optimizations) in
  {| Optimizations.specialize_instances := o.(Optimizations.specialize_instances);
     Optimizations.common_subexpressions := o.(Optimizations.common_subexpressions);
     Optimizations.lambdabox_simplifications := o.(Optimizations.lambdabox_simplifications);
     Optimizations.lift_constants := o.(Optimizations.lift_constants);
     Optimizations.implement_boxes := false;
     Optimizations.implement_lazy_force := false |}.

(** The constants that the extraction of inductive types to constants introduces: the
    constructors and eliminators of [extr]. *)
Definition extracted_constants (extr : EProgram.extract_inductives) : KernameSet.t :=
  let add_tr s (tr : EProgram.extract_inductive) :=
    fold_left (fun s kn => KernameSet.add kn s) tr.(EProgram.cstrs) (KernameSet.add tr.(EProgram.elim) s) in
  fold_left (fun s '(_, trs) => fold_left add_tr trs s) extr KernameSet.empty.

(** Whether the erasure of the eliminator [elim] of a remapped type takes the erasure of its
    motive first: always after untyped erasure; after typed erasure, only when the
    configuration keeps its first argument from being removed (dearging), as the plugin does
    for the constants implemented in C (see [Pipeline_utils.primitive]). *)
Definition remap_motive (econf : erasure_configuration) (elim : kername) : bool :=
  negb econf.(enable_typed_erasure) ||
  match econf.(Erasure.dearging_config).(ETransform.overridden_masks) elim with
  | Some mask => negb (nth 0 mask false)
  | None => false
  end.

(** The CertiRocq MetaRocq pipeline is composed of the verified typed or untyped MetaRocq pipelines plus:

    - The optional inlining of the recursors of the program (verified, see
      [recursor_inlining.v]): after the remapping, whose constants it leaves alone, and before
      the β-reductions, which turn the inlined recursors into local fixpoints for the λ□
      optimisations
    - The optional λ□ optimisations of MetaRocq (verified, see [certirocq_optimizations]): they
      run on the final λ□ language of MetaRocq ([EExtraFlags.extra_env_flags], which is
      [efl_coind_to_ind efl] below), after unboxing and before constants become thunks
    - With [inductives_extraction] (unsafe): the extraction of inductive types to
      constants (trusted), where the closed literals of the remapped types become
      primitive literals ([ERemapLiterals], with the descriptions of the literals that
      the mappings give, [remap_literals opts]), followed by the inlining of these constants
      (verified), so that their definitions, which the β-reductions then simplify,
      replace the [match]es and the constructors of these types
    - Transformation of constants to values (verified, simplifies the ANF proof)
    - Transformation of lazy/force to lambda abstractions and applications (verified)
    - Unboxing of single argument constructors (verified)
    - Implementation of "box" as a fixpoint expression (verified) *)

Program Definition certirocq_post_metarocq_pipeline econf (opts : LboxOptimizations) :
  Transform.t global_context global_context term term term term
  (eval_eprogram final_wcbv_flags)
  (eval_eprogram final_wcbv_flags) :=
  let efl := EConstructorsAsBlocks.switch_cstr_as_blocks
  (EInlineProjections.disable_projections_env_flag
   (ERemoveParams.switch_no_params EWellformed.all_env_flags)) in
  (* Coinductives and cofixpoints have already been translated to inductive
     types and lazy fixpoints by the MetaRocq pipeline *)
  let efl' := efl_coind_to_ind efl in
  (* Rebuild the efficient lookup table *)
  rebuild_wf_env_transform (efl := efl') false false ▷
  unbox_transformation efl' final_wcbv_flags (has_app := _) (has_cofix := _) (has_prop_case := eq_refl) (has_letin := eq_refl) (has_cstrparams := eq_refl) (has_cstr_block := eq_refl) ▷
  ETransform.optional_self_transform econf.(enable_unsafe).(inductives_extraction)
    (rebuild_wf_env_transform (efl := efl') false false ▷
       (* The extraction, where the closed literals of the remapped types become
          primitive literals (see [ERemapLiterals]); the eliminators
          take the erasure of their motive first, unless typed erasure removed its
          binder from them ([remap_motive]) *)
       extract_literal_inductive_transformation efl' final_wcbv_flags
         econf.(extracted_inductives) opts.(remap_literals) (remap_motive econf) ▷
       forget_inductive_extraction_info_transformation efl' final_wcbv_flags ▷
       (* The constants of the constructors and eliminators are bound before the rest of
          the program (see [Plugin_utils.bind_remapping_constants]): their definitions
          replace them everywhere *)
       Inlining.inline_transformation efl' final_wcbv_flags
         (extracted_constants econf.(extracted_inductives)) eq_refl eq_refl ▷
       Inlining.forget_inlining_info_transformation efl' final_wcbv_flags) ▷
  (* The inlining of the recursors (verified), but for the constants of the remapping *)
  ETransform.optional_self_transform opts.(inline_recursors)
    (recursor_inlining_transformation efl' final_wcbv_flags
       (extracted_constants econf.(extracted_inductives)) eq_refl eq_refl) ▷
  (* β-reduction (verified), heuristically twice for more β-normal terms *)
  EBetaCorrect.betared_transformation efl' (hasapp := eq_refl) ▷
  EBetaCorrect.betared_transformation efl' (hasapp := eq_refl) ▷
  (* The optional λ□ optimisations: [efl'] is [EExtraFlags.extra_env_flags] and
     [final_wcbv_flags] is [EImplementBox.block_wcbv_flags], by conversion *)
  Optimizations.optimize_transforms (certirocq_optimizations opts) ▷
  consts_to_values_transformation efl' final_wcbv_flags eq_refl eq_refl eq_refl ▷
  implement_lazy_force_transformation efl' eq_refl eq_refl eq_refl eq_refl eq_refl true ▷
  implement_box_transformation (switch_off_thunk efl') eq_refl eq_refl eq_refl eq_refl eq_refl true.
Next Obligation.
Proof.
  destruct econf as [[? [] ?] ? ? ? ? ?]; cbn in *; intuition eauto.
Qed.
Next Obligation.
Proof.
  destruct econf as [[? [] ?] ? ? ? ? ?], (inline_recursors opts); cbn in *; intuition eauto.
Qed.
Next Obligation.
Proof.
  (* The output of the inlining of the recursors *)
  destruct (inline_recursors opts); exact H.
Qed.
Next Obligation.
Proof.
  (* The input of the optimisations: [efl'] is [EExtraFlags.extra_env_flags] *)
  destruct (Optimizations.specialize_instances (metarocq_optimizations opts)); cbn in *;
    first [exact H | exact (proj1 H) | tauto |
           (split; [first [exact H | exact (proj1 H)] | discriminate])].
Qed.

(** The full erasure pipeline used by CertiRocq: MetaRocq's (typed or untyped) erasure pipeline
    followed by [certirocq_post_metarocq_pipeline]. *)
Program Definition certirocq_erasure_pipeline {guard : PCUICWfEnvImpl.abstract_guard_impl}
  (econf : erasure_configuration) (opts : LboxOptimizations) :
  Transform.t inductives_mapping global_context template_program EAst.term Ast.term EAst.term
    eval_template_program_mapping (eval_eprogram final_wcbv_flags) :=
  if econf.(enable_typed_erasure) then
    typed_erasure_pipeline econf ▷ certirocq_post_metarocq_pipeline econf opts
  else
    erasure_pipeline_mapping econf ▷ certirocq_post_metarocq_pipeline econf opts.

Lemma certirocq_erasure_pipeline_pre {guard : PCUICWfEnvImpl.abstract_guard_impl} econf opts p :
  run_erase_program_pre econf p ->
  pre (certirocq_erasure_pipeline (guard := guard) econf opts) p.
Proof.
  unfold certirocq_erasure_pipeline, run_erase_program_pre. now destruct enable_typed_erasure.
Qed.

(** The untyped branch of [certirocq_erasure_pipeline]; its precondition needs no [assume_*] axiom. *)
Program Definition certirocq_untyped_pipeline {guard : PCUICWfEnvImpl.abstract_guard_impl}
  (econf : erasure_configuration) (opts : LboxOptimizations) :
  Transform.t inductives_mapping global_context template_program EAst.term Ast.term EAst.term
    eval_template_program_mapping (eval_eprogram final_wcbv_flags) :=
  erasure_pipeline_mapping econf ▷ certirocq_post_metarocq_pipeline econf opts.

Lemma certirocq_untyped_pipeline_pre {guard : PCUICWfEnvImpl.abstract_guard_impl} econf opts imap p :
  is_true (wf_template_inductives_mapping (fst p) imap) ->
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
  pre (certirocq_untyped_pipeline econf opts) (imap, p).
Proof.
  intros hmap hwt. split; [exact hmap|]. split; [exact hwt|].
  cbv [PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn untyped_normalization_pre].
  pose proof @PCUICSN.normalization. split; typeclasses eauto.
Qed.

Definition run_erase_program {guard : PCUICWfEnvImpl.abstract_guard_impl} (extracted : list kername)
  (econf : erasure_configuration) (opts : LboxOptimizations)
  (p : Transform.program inductives_mapping template_program) :
  pre (certirocq_erasure_pipeline econf opts) p -> Transform.program global_context EAst.term :=
  fun pr =>
    let p' := run (certirocq_erasure_pipeline econf opts) p pr in
    (* Without constants implemented in C, [check_axioms] rejects all axioms: nothing to remove *)
    match extracted with
    | [] => p'
    | _ => unforce_axioms_program extracted p'
    end.

Lemma wf_template_inductives_mapping_nil Σ : is_true (wf_template_inductives_mapping Σ []).
Proof. reflexivity. Qed.

(** * Well-formedness of the programs given to CertiRocq's backend *)

From Stdlib Require Import ssreflect ssrbool.
Import ETransform EImplementLazyForce EImplementBox.

(** The flags ensured by the postcondition of [certirocq_post_metarocq_pipeline] *)
Definition env_flags :=
  let efl := EConstructorsAsBlocks.switch_cstr_as_blocks
    (EInlineProjections.disable_projections_env_flag
      (ERemoveParams.switch_no_params EWellformed.all_env_flags)) in
  let efl' := efl_coind_to_ind efl in
  switch_off_thunk (switch_off_box efl').

(** The primitive values that CertiRocq supports: integers, floats, strings and arrays. Array
    literals are built by the LambdaANF translation, as the reserved constructor
    [array_ctor_tag] (see LambdaANF/term.v). *)
Definition primitive_flags := {|
  has_primint := true;
  has_primfloat := true;
  has_primstring := true;
  has_primarray := true; |}.

Definition set_primitives (fl : ETermFlags) p :=
{| has_tBox := fl.(has_tBox)
  ; has_tRel := fl.(has_tRel)
  ; has_tVar := fl.(has_tVar)
  ; has_tEvar := fl.(has_tEvar)
  ; has_tLambda := fl.(has_tLambda)
  ; has_tLetIn := fl.(has_tLetIn)
  ; has_tApp := fl.(has_tApp)
  ; has_tConst := fl.(has_tConst)
  ; has_tConstruct := fl.(has_tConstruct)
  ; has_tCase := fl.(has_tCase)
  ; has_tProj := fl.(has_tProj)
  ; has_tFix := fl.(has_tFix)
  ; has_tCoFix := fl.(has_tCoFix)
  ; has_tPrim := p
  ; has_tLazy_Force := fl.(has_tLazy_Force)
|}.

(** The flags supported by CertiRocq's ANF correctness proof:
    - primitive values are supported, array literals included;
    - the environment must be axiom free, as usual: the operations on primitive values are
      axioms. *)
Definition certirocq_flags (efl : EEnvFlags) :=
  {| has_axioms := false;
     has_cstr_params := efl.(has_cstr_params);
     term_switches := set_primitives efl.(term_switches) primitive_flags;
     cstr_as_blocks := efl.(cstr_as_blocks) |}.

(** The flags checked by the pipeline on erased programs ([check_wellformed]). Axioms are allowed
    when [axioms] is true: they may be realized by registered primitives, which [check_axioms]
    checks precisely, such as the operations on primitive arrays (see
    plugins/plugin/PrimArray.v). *)
Definition certirocq_check_flags (axioms : bool) :=
  {| has_axioms := axioms;
     has_cstr_params := env_flags.(has_cstr_params);
     term_switches := set_primitives env_flags.(term_switches) primitive_flags;
     cstr_as_blocks := env_flags.(cstr_as_blocks) |}.

Lemma certirocq_check_flags_false : certirocq_check_flags false = certirocq_flags env_flags.
Proof. reflexivity. Qed.
