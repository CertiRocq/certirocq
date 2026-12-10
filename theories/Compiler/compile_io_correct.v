(** * Correctness of [CertiRocq CompileIO]

    Clight level: [certirocq_compile_io_clight]; Asm level, via [transf_clight2_program]:
    [certirocq_compile_io_correct]. The [_total] versions drop the evaluation hypothesis. *)

From Stdlib Require Import ssreflect ssrbool List PArith ZArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames BasicAst.
From MetaRocq.Template Require Ast Typing WcbvEval TemplateProgram.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICWcbvEval PCUICSN PCUICNormalization.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC TemplateToPCUICCorrectness.
From MetaRocq.Erasure Require EAst.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder ErasureFirstorderGen.
From ExtLib Require Import Structures.Monad.
From CertiRocq.Common Require Import AstCommon compM Pipeline_utils.
From compcert Require Import lib.Integers common.Errors common.Events common.Globalenvs
  common.Behaviors cfrontend.Clight.
From compcert Require Ctypes Asm.
From CertiRocq.Codegen Require Import Behaviors_determ Harness Harness_correct Harness_input
  Harness_input_correct Clight_to_Asm LambdaANF_to_C.
From CertiRocq.Compiler Require Import pipeline_correctness_Asm.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness.
From CertiRocq.Compiler Require Import fo_sig fo_table fo_print fo_gen fo_sorted_gen erasure_app_fo
  pipeline_fun pipeline_fo_io fo_io_checks pipeline_fo_plugin fo_sig_reorder.
Import ListNotations MonadNotation.

Local Open Scope bs_scope.

(** ** Printing source values *)

(** The name of constructor [c] of [i] in [Σ] *)
Definition template_ctor_name (Σ : Ast.Env.global_env) (i : inductive) (c : nat) : String.t :=
  match Ast.Env.lookup_env Σ (inductive_mind i) with
  | Some (Ast.Env.InductiveDecl m) =>
    match nth_error (Ast.Env.ind_bodies m) (inductive_ind i) with
    | Some ob =>
      match nth_error (Ast.Env.ind_ctors ob) c with
      | Some cd => Ast.Env.cstr_name cd
      | None => ""
      end
    | None => ""
    end
  | _ => ""
  end.

(** [fo_of_value] with the constructor names [nm] *)
Fixpoint fo_of_tree (nm : inductive -> nat -> String.t) (t : EAst.term) : fo :=
  match t with
  | EAst.tConstruct ind c args =>
    Con (nm ind c) ((fix go args := match args with
      | [] => []
      | a :: args => if is_box a then go args else fo_of_tree nm a :: go args
      end) args)
  | _ => Con "" []
  end.

(** The printed form of a closed value of [p] (proof fields omitted). *)
Definition print_value (p : Ast.Env.program) (a : Ast.term) : String.t :=
  print (fo_of_tree (template_ctor_name p.1)
    (ErasureFirstorderGen.compile_value_gen (pcuic_env p) (pcuic_term p a) [])).

(** The printed form of a PCUIC value [w] of [p]'s translation; [print_value p a] is
    [print_pvalue p (pcuic_term p a)]. *)
Definition print_pvalue (p : Ast.Env.program) (w : PCUICAst.term) : String.t :=
  print (fo_of_tree (template_ctor_name p.1)
    (ErasureFirstorderGen.compile_value_gen (pcuic_env p) w [])).

Lemma fo_of_tree_tConstruct nm ind c args :
  fo_of_tree nm (EAst.tConstruct ind c args) =
    Con (nm ind c) (map (fo_of_tree nm) (filter (fun a => ~~ is_box a) args)).
Proof. cbn. f_equal. elim: args => //= a args ->. by case: is_box. Qed.

(** Names agree on sorted trees if they agree on the constructors of the table *)
Lemma fo_of_value_tree Σ sig nm :
  sig_declared Σ sig ->
  (forall ind c fc, sig_ctor sig ind c = Some fc -> nm (key_ind ind) c = fc.(fc_name)) ->
  forall k t, fo_sorted_gen sig k t -> fo_of_value Σ t = fo_of_tree nm t.
Proof.
  move=> hd hnm. apply: fo_sorted_gen_elim => // ind c args fc hc _ hP.
  rewrite (fo_of_value_con_gen _ _ _ _ _ _ hd hc) fo_of_tree_tConstruct (hnm _ _ _ hc).
  f_equal. rewrite /fo_of_args. apply: map_ext_in => x /filter_In [hx _].
  move: hP. generalize (fc_args fc) => l hP.
  elim: hP hx => //= J a l' args' hJ _ IH [<-|hx]; [exact: hJ|exact: IH].
Qed.

Lemma is_box_reorder m t : is_box (EReorderCstrs.reorder m t) = is_box t.
Proof. by case: t. Qed.

(** [fo_of_value_tree] for the trees reordered by an inductive mapping [m], in an environment
    declaring the reordered table: the names are those of the original trees. *)
Lemma fo_of_value_tree_reorder Σ m sig nm :
  sig_declared Σ (reorder_sig m sig) -> sig_mapping_wf m sig ->
  (forall ind c fc, sig_ctor sig ind c = Some fc -> nm (key_ind ind) c = fc.(fc_name)) ->
  forall k t, fo_sorted_gen sig k t -> fo_of_value Σ (EReorderCstrs.reorder m t) = fo_of_tree nm t.
Proof.
  move=> hd hwf hnm. apply: fo_sorted_gen_elim => // ind c args fc hc _ hP.
  have hc' : sig_ctor (reorder_sig m sig) ind
      (EReorderCstrs.lookup_constructor_ordinal m (key_ind ind) c) = Some fc.
  { by rewrite sig_ctor_reorder. }
  rewrite reorder_construct (fo_of_value_con_gen _ _ _ _ _ _ hd hc') fo_of_tree_tConstruct
    (hnm _ _ _ hc).
  f_equal. rewrite /fo_of_args. move: hP. generalize (fc_args fc) => l hP.
  elim: hP => //= J x l' args' hJ _ IH.
  rewrite is_box_reorder. case: (is_box x) => //=. by rewrite hJ IH.
Qed.

(** The table's names are those of the Template environment *)
Lemma template_ctor_name_sig {cf : checker_flags} (p : Ast.Env.program) sig ind c fc :
  Typing.wf p.1 -> PCUICTyping.wf (pcuic_env p) ->
  sig_sound (pcuic_env p) sig -> sig_ctor sig ind c = Some fc ->
  template_ctor_name p.1 (key_ind ind) c = fc.(fc_name).
Proof.
  move=> wf wf' hsound. rewrite /sig_ctor.
  case hl: sig_lookup => [cs|] //= hc. move: (hsound _ _ hl).
  case: ind hl hc => [i pars| |] //= _ hc. rewrite /entry_of /pcuic_env.
  rewrite (TemplateToPCUICCorrectness.trans_lookup _ _ wf wf') /template_ctor_name.
  case: Ast.Env.lookup_env => [[cb|m]|] //=.
  rewrite nth_error_map. case: nth_error => [ob|] //=. case: forallb => //= -[hcs].
  subst cs. move: hc. rewrite !nth_error_map. by case: nth_error => [cd|] //= -[<-].
Qed.

(** ** Inversion of the command *)

Lemma fo_io_hyp_checks_inv p o w u w' :
  compM.runState (fo_io_hyp_checks p) o w = (compM.Ret u, w') ->
  options_check (erasure_config o) /\ unboxed_ctors o = [] /\
  axiom_free_b p.1 /\ expanded_check p.
Proof.
  rewrite /fo_io_hyp_checks.
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put compM.failwith Pipeline_utils.ret compM.runState compM.compM compM.errorT
    get_options failwith].
  case: options_check => //=. case: unboxed_ctors => //=.
  case: axiom_free_b => //=. by case: expanded_check.
Qed.

Lemma compile_fo_io_after_inv r o w nenv pc w' :
  compM.runState (compile_fo_io_after r) o w = (compM.Ret (nenv, pc), w') ->
  exists prims nenv0 names header prog,
    (0 < c_args o)%nat /\
    LambdaANF_to_C.compile (body_name o) bodyId [next_id] (c_args o) prims (anf_exp r) (anf_cenv r) (Maps.PTree.empty unit) nenv0 =
      compM.Ret (names, header, prog) /\
    make_harness_input_program (Ctypes.prog_defs prog) = compM.Ret pc.
Proof.
  rewrite /compile_fo_io_after.
  destruct r as [[[[[[[[? prims] ?] ?] ?] nenv0] ?] ?] ?].
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put compM.failwith Pipeline_utils.ret compM.runState compM.compM compM.errorT
    get_options failwith].
  case hca: (c_args o) => [|n] //=.
  case hC: LambdaANF_to_C.compile => [s|[[names header] prog]] //=.
  case hm: make_harness_input_program => [s|pc'] //= h. inversion h; subst.
  exists prims, nenv0, names, header, prog. split; [exact: PeanoNat.Nat.lt_0_succ|by split].
Qed.

(* keep [cbn] from running the erasure pipeline *)
Section GuardIO.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
#[local] Remove Hints fake_guard_impl : typeclass_instances.

#[local] Arguments erased_wt : simpl never.

Lemma compile_fo_io_inv o p hwt hmap nenv pc :
  fst (compile_fo_io_wt o p hwt hmap) = compM.Ret (nenv, pc) ->
  exists A B w w' r, fo_arrow_types p = Some (A, B) /\
    options_check (erasure_config o) /\
    axiom_free_b p.1 /\ expanded_check p /\
    compM.runState (CertiRocq_pipeline_fo o next_id A B p hwt hmap) o w = (compM.Ret r, w') /\
    exists w'', compM.runState (compile_fo_io_after r) o w' = (compM.Ret (nenv, pc), w'').
Proof.
  rewrite /compile_fo_io_wt /run_pipeline /compile_fo_io_verified.
  case har: fo_arrow_types => [[A B]|]; last by cbn.
  rewrite (runState_bind (fo_io_hyp_checks p)).
  case hh: (compM.runState (fo_io_hyp_checks p) _ _) => [[e|u] w1] //=.
  have [hopt [hunbox [hax hexp]]] := fo_io_hyp_checks_inv _ _ _ _ _ hh.
  rewrite (runState_bind (CertiRocq_pipeline_fo o next_id A B p hwt hmap)).
  destruct (compM.runState (CertiRocq_pipeline_fo o next_id A B p hwt hmap) o w1) as [[e|r] w3] eqn:hr;
    cbv beta iota zeta; first by move=> h; discriminate h.
  destruct (compM.runState (compile_fo_io_after r) o w3) as [x w4] eqn:ha. cbv beta iota zeta => hx. cbn [fst] in hx.
  subst x. exists A, B, w1, w3, r. do 5 (split; first by []). by exists w4.
Qed.

(** ** The command *)

Import Ast Ast.Env Typing TemplateProgram.
#[local] Existing Instance config.extraction_checker_flags.

(** PCUIC-level version of [certirocq_compile_io_clight]: [f a] evaluates to the PCUIC term [v]. *)
Theorem certirocq_compile_io_clightp (o : Options) (p : Ast.Env.program)
  (hwt_p : ∥ wt_template_program p ∥)
  (hmap : wf_template_inductives_mapping p.1 (inductives_mapping o)) nenv pc :
  let Σ := p.1 in let f := p.2 in
  fst (compile_fo_io_wt o p hwt_p hmap) = compM.Ret (nenv, pc) ->
  exists A B, fo_arrow_types p = Some (A, B) /\
  exists cenv, forall gc_inv, runtime_input_spec cenv (Maps.PTree.empty unit) (globalenv pc) gc_inv ->
  forall a (v : PCUICAst.term),
  ∥ empty_ext Σ ;;; [] |- a : A ∥ ->
  ∥ WcbvEval.eval Σ a a ∥ ->
  ∥ empty_ext Σ ;;; [] |- tApp f [a] : B ∥ ->
  eval_app_fo_pcuic p a v ->
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print_value p a) rest in
  let out := print_pvalue p v in
  forall beh, program_behaves (Clight.semantics2 pc) beh ->
  reads (in_ints (string_bytes s)) beh ->
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros Σ f; subst Σ f. move=> hok.
  have [A [B [w [w' [r [har [hopt [hax [hexp [hrun [w'' hafter]]]]]]]]]]] :=
    compile_fo_io_inv _ _ _ _ _ _ hok.
  have [prims [nenv0 [names [header [prog [hnp [hC hmk]]]]]]] :=
    compile_fo_io_after_inv _ _ _ _ _ _ hafter.
  exists A, B; split; first exact: har.
  exists (anf_cenv r) => gc_inv hspec a v hty_in hval_in hty hev rest hrest s out beh hbeh hreads.
  have [htyped hunsafe] := options_check_sound _ hopt.
  have [[wfe _]] := hwt_p.
  have hwt_in : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags (p.1, a) ∥.
  { case: hty_in => h. constructor. split; [exact wfe|by exists A]. }
  have hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags
                (p.1, Ast.tApp p.2 [a]) ∥.
  { case: hty => h. constructor. split; [exact wfe|by exists B]. }
  have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfe.
  have hinv := CertiRocq_pipeline_fo_inv _ _ _ _ _ _ _ _ _ _ hrun. cbv zeta in hinv.
  destruct hinv as (sg & htab & _ & hchk & _).
  have [hfo_in [hfo [hsound hall]]] := fo_table_spec _ _ _ _ htab.
  move: hchk. rewrite /fo_gen_checks.
  move/andP => [/andP [/andP [/andP [/andP [/andP [hdecl hcl] _] _] hA] hB] _].
  have hnm := template_ctor_name_sig p sg _ _ _ wfe.1 wfΣ1.1 hsound.
  have hwfm := sig_mapping_wf_wt p _ sg hwt_p hmap hall.
  have hcl0 := sig_closed_gen_reorder _ _ hwfm hcl.
  have e_out : print (fo_of_value (erased_wt o p hwt_p hmap).1
      (EReorderCstrs.reorder (inductives_mapping o) (tree_outp p v))) = print_pvalue p v.
  { rewrite /print_pvalue. congr print.
    have hB0 : ssrbool.isSome (sig_lookup sg (fo_key p B)).
    { rewrite -(isSome_sig_lookup_reorder (inductives_mapping o)). exact: hB. }
    exact: (fo_of_value_tree_reorder _ _ _ _ hdecl hwfm hnm _ _
      (pcuic_value_sorted_pf (app_fo p a) B v sg hwt hty hfo hsound hcl0 hB0 hev)). }
  have e_in : print (fo_of_value (erased_wt o p hwt_p hmap).1
      (EReorderCstrs.reorder (inductives_mapping o) (tree_in p a))) = print_value p a.
  { rewrite /print_value. congr print.
    have hA0 : ssrbool.isSome (sig_lookup sg (fo_key p A)).
    { rewrite -(isSome_sig_lookup_reorder (inductives_mapping o)). exact: hA. }
    exact: (fo_of_value_tree_reorder _ _ _ _ hdecl hwfm hnm _ _
      (template_value_sorted_pf (p.1, a) A a sg hwt_in hty_in hfo_in hsound hcl0 hA0 hval_in)). }
  have := certirocq_fo_iop_clight next_id o p A B a v w w' r hwt_p hwt
    (axiom_free_b_sound _ hax) hty hwt_in hty_in hval_in (expanded_check_sound _ hexp) htyped
    hunsafe hmap (Pos.le_refl _) hrun (body_name o) (c_args o) prims nenv0 names header prog pc
    gc_inv hnp hC hmk hspec hev rest hrest beh hbeh.
  cbv zeta. rewrite e_in e_out. exact.
Qed.

(** [certirocq_compile_io_clightp] for the Asm program [tp] produced by CompCert's backend. *)
Theorem certirocq_compile_io_correctp (o : Options) (p : Ast.Env.program)
  (hwt_p : ∥ wt_template_program p ∥)
  (hmap : wf_template_inductives_mapping p.1 (inductives_mapping o)) nenv pc tp :
  let Σ := p.1 in let f := p.2 in
  fst (compile_fo_io_wt o p hwt_p hmap) = compM.Ret (nenv, pc) ->
  transf_clight2_program pc = OK tp ->
  exists A B, fo_arrow_types p = Some (A, B) /\
  exists cenv, forall gc_inv, runtime_input_spec cenv (Maps.PTree.empty unit) (globalenv pc) gc_inv ->
  forall a (v : PCUICAst.term),
  ∥ empty_ext Σ ;;; [] |- a : A ∥ ->
  ∥ WcbvEval.eval Σ a a ∥ ->
  ∥ empty_ext Σ ;;; [] |- tApp f [a] : B ∥ ->
  eval_app_fo_pcuic p a v ->
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print_value p a) rest in
  let out := print_pvalue p v in
  forall beh, program_behaves (Asm.semantics tp) beh ->
  reads (in_ints (string_bytes s)) beh ->
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros Σ f; subst Σ f. move=> hok htp.
  have [A [B [har [cenv h]]]] := certirocq_compile_io_clightp o p hwt_p hmap nenv pc hok.
  exists A, B; split; first exact: har.
  exists cenv => gc_inv hspec a v hty_in hval_in hty hev rest hrest.
  have := h gc_inv hspec a v hty_in hval_in hty hev rest hrest. cbv zeta.
  exact: io_clight_to_asm htp.
Qed.

(** Clight level (the default build route). If CompileIO compiles [f : A -> B] to [pc] and [f a]
    evaluates to [v], then [pc], run on the printed [a], prints [v] and exits with 0, or runs
    out of memory. *)
Theorem certirocq_compile_io_clight (o : Options) (p : Ast.Env.program)
  (* [p]: the quoted program, well-typed *)
  (hwt_p : ∥ wt_template_program p ∥)
  (hmap : wf_template_inductives_mapping p.1 (inductives_mapping o)) nenv pc :
  (* [Σ]: its global environment; [f]: its main term, the function to compile *)
  let Σ := p.1 in let f := p.2 in
  (* CompileIO succeeds on [p] and generates the Clight program [pc] *)
  fst (compile_fo_io_wt o p hwt_p hmap) = compM.Ret (nenv, pc) ->
  (* CompileIO determined [f : A -> B] ([A], [B] first-order, constants unfolded) *)
  exists A B, fo_arrow_types p = Some (A, B) /\
  (* for any implementation of the runtime (GC, getchar, putchar) meeting its specification *)
  exists cenv, forall gc_inv, runtime_input_spec cenv (Maps.PTree.empty unit) (globalenv pc) gc_inv ->
  (* for every input [a] and result [v] *)
  forall a v,
  (* [a] has type [A] *)
  ∥ empty_ext Σ ;;; [] |- a : A ∥ ->
  (* [a] is a value (it evaluates to itself) *)
  ∥ WcbvEval.eval Σ a a ∥ ->
  (* [f a] has type [B] *)
  ∥ empty_ext Σ ;;; [] |- tApp f [a] : B ∥ ->
  (* [f a] evaluates to [v] *)
  ∥ WcbvEval.eval Σ (tApp f [a]) v ∥ ->
  (* [s], the contents of stdin: [a] printed, optionally followed by a newline *)
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print_value p a) rest in
  (* [out], the expected output: [v] printed (proof fields omitted) *)
  let out := print_value p v in
  (* every behaviour [beh] of the Clight program *)
  forall beh, program_behaves (Clight.semantics2 pc) beh ->
  (* in which getchar returns, in order, a prefix of: the bytes of [s], then EOF (-1) *)
  reads (in_ints (string_bytes s)) beh ->
  (* terminates with exit code 0, its trace being: getchar reads all of [s] and EOF, *)
  (* then putchar writes exactly the bytes of [out] ([rs]: putchar's results, unconstrained) *)
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  (* or reads a prefix of that input and then signals that it ran out of memory *)
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros Σ f; subst Σ f. move=> hok.
  have [A [B [har [cenv h]]]] := certirocq_compile_io_clightp o p hwt_p hmap nenv pc hok.
  exists A, B; split; first exact: har.
  exists cenv => gc_inv hspec a v hty_in hval_in hty hev.
  have [hwt_p'] := hwt_p.
  have hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags
               (p.1, Ast.tApp p.2 [a]) ∥.
  { case: hty => hty'. constructor. split; [exact hwt_p'.1|by exists B]. }
  exact: h gc_inv hspec a (pcuic_term p v) hty_in hval_in hty
    (eval_app_fo_pcuic_template p a B hwt hty v hev).
Qed.

(** Asm level: [certirocq_compile_io_clight] for the assembly program [tp] that CompCert's
    verified backend produces from [pc]. *)
Theorem certirocq_compile_io_correct (o : Options) (p : Ast.Env.program)
  (* [p]: the quoted program, well-typed *)
  (hwt_p : ∥ wt_template_program p ∥)
  (hmap : wf_template_inductives_mapping p.1 (inductives_mapping o)) nenv pc tp :
  (* [Σ]: its global environment; [f]: its main term, the function to compile *)
  let Σ := p.1 in let f := p.2 in
  (* CompileIO succeeds on [p] and generates the Clight program [pc] *)
  fst (compile_fo_io_wt o p hwt_p hmap) = compM.Ret (nenv, pc) ->
  (* CompCert's backend compiles [pc] to the assembly program [tp] *)
  transf_clight2_program pc = OK tp ->
  (* CompileIO determined [f : A -> B] ([A], [B] first-order, constants unfolded) *)
  exists A B, fo_arrow_types p = Some (A, B) /\
  (* for any implementation of the runtime (GC, getchar, putchar) meeting its specification *)
  exists cenv, forall gc_inv, runtime_input_spec cenv (Maps.PTree.empty unit) (globalenv pc) gc_inv ->
  (* for every input [a] and result [v] *)
  forall a v,
  (* [a] has type [A] *)
  ∥ empty_ext Σ ;;; [] |- a : A ∥ ->
  (* [a] is a value (it evaluates to itself) *)
  ∥ WcbvEval.eval Σ a a ∥ ->
  (* [f a] has type [B] *)
  ∥ empty_ext Σ ;;; [] |- tApp f [a] : B ∥ ->
  (* [f a] evaluates to [v] *)
  ∥ WcbvEval.eval Σ (tApp f [a]) v ∥ ->
  (* [s], the contents of stdin: [a] printed, optionally followed by a newline *)
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print_value p a) rest in
  (* [out], the expected output: [v] printed (proof fields omitted) *)
  let out := print_value p v in
  (* every behaviour [beh] of the assembly program *)
  forall beh, program_behaves (Asm.semantics tp) beh ->
  (* in which getchar returns, in order, a prefix of: the bytes of [s], then EOF (-1) *)
  reads (in_ints (string_bytes s)) beh ->
  (* terminates with exit code 0, its trace being: getchar reads all of [s] and EOF, *)
  (* then putchar writes exactly the bytes of [out] ([rs]: putchar's results, unconstrained) *)
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  (* or reads a prefix of that input and then signals that it ran out of memory *)
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros Σ f; subst Σ f. move=> hok htp.
  have [A [B [har [cenv h]]]] := certirocq_compile_io_clight o p hwt_p hmap nenv pc hok.
  exists A, B; split; first exact: har.
  exists cenv => gc_inv hspec a v hty_in hval_in hty hev rest hrest.
  have := h gc_inv hspec a v hty_in hval_in hty hev rest hrest. cbv zeta.
  exact: io_clight_to_asm htp.
Qed.

(** [f a] has a value in the PCUIC translation: closed well-typed terms of axiom-free
    environments evaluate, by MetaRocq's normalisation assumption ([fake_normalization]). *)
Lemma eval_app_fo_pcuic_exists (p : Ast.Env.program) a B :
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] (Ast.tApp p.2 [a])
      B ∥ ->
  exists v, eval_app_fo_pcuic p a v.
Proof.
  move=> [[wfe _]] hax [hty].
  have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfe.
  have hty0 := TemplateToPCUICCorrectness.template_to_pcuic_typing
    (Σ := Ast.Env.empty_ext p.1) [] _ _ wfe.1 hty.
  have hax1 := ErasureFirstorder.trans_axiom_free p.1 hax.
  have [v hv] := @PCUICNormalization.wcbv_normalization _ PCUICSN.extraction_normalizing _
    (@PCUICSN.normalization _ _ _ _ wfΣ1) _ _ wfΣ1.1 hax1 hty0.
  by exists v; constructor.
Qed.

(** [certirocq_compile_io_clight] without the evaluation hypothesis: [f a] has a value [v]
    (a PCUIC term, by normalisation), and [pc] prints it. *)
Theorem certirocq_compile_io_clight_total (o : Options) (p : Ast.Env.program)
  (* [p]: the quoted program, well-typed *)
  (hwt_p : ∥ wt_template_program p ∥)
  (hmap : wf_template_inductives_mapping p.1 (inductives_mapping o)) nenv pc :
  (* [Σ]: its global environment; [f]: its main term, the function to compile *)
  let Σ := p.1 in let f := p.2 in
  (* CompileIO succeeds on [p] and generates the Clight program [pc] *)
  fst (compile_fo_io_wt o p hwt_p hmap) = compM.Ret (nenv, pc) ->
  (* CompileIO determined [f : A -> B] ([A], [B] first-order, constants unfolded) *)
  exists A B, fo_arrow_types p = Some (A, B) /\
  (* for any implementation of the runtime (GC, getchar, putchar) meeting its specification *)
  exists cenv, forall gc_inv, runtime_input_spec cenv (Maps.PTree.empty unit) (globalenv pc) gc_inv ->
  (* for every input [a] *)
  forall a,
  (* [a] has type [A] *)
  ∥ empty_ext Σ ;;; [] |- a : A ∥ ->
  (* [a] is a value (it evaluates to itself) *)
  ∥ WcbvEval.eval Σ a a ∥ ->
  (* [f a] has type [B] *)
  ∥ empty_ext Σ ;;; [] |- tApp f [a] : B ∥ ->
  (* [f a] has a value [v] in the PCUIC translation of [p] (by normalisation) *)
  exists v, ∥ PCUICWcbvEval.eval (pcuic_env p) (pcuic_term p (tApp f [a])) v ∥ /\
  (* [s], the contents of stdin: [a] printed, optionally followed by a newline *)
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print_value p a) rest in
  (* [out], the expected output: [v] printed (proof fields omitted) *)
  let out := print_pvalue p v in
  (* every behaviour [beh] of the Clight program *)
  forall beh, program_behaves (Clight.semantics2 pc) beh ->
  (* in which getchar returns, in order, a prefix of: the bytes of [s], then EOF (-1) *)
  reads (in_ints (string_bytes s)) beh ->
  (* terminates with exit code 0, its trace being: getchar reads all of [s] and EOF, *)
  (* then putchar writes exactly the bytes of [out] ([rs]: putchar's results, unconstrained) *)
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  (* or reads a prefix of that input and then signals that it ran out of memory *)
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros Σ f; subst Σ f. move=> hok.
  have [_ [_ [_ [_ [_ [_ [_ [hax _]]]]]]]] := compile_fo_io_inv _ _ _ _ _ _ hok.
  have [A [B [har [cenv h]]]] := certirocq_compile_io_clightp o p hwt_p hmap nenv pc hok.
  exists A, B; split; first exact: har.
  exists cenv => gc_inv hspec a hty_in hval_in hty.
  have [v hev] := eval_app_fo_pcuic_exists p a B hwt_p (axiom_free_b_sound _ hax) hty.
  exists v. split; first exact: hev.
  exact: h gc_inv hspec a v hty_in hval_in hty hev.
Qed.

(** Asm level: [certirocq_compile_io_clight_total] for the assembly program [tp]. *)
Theorem certirocq_compile_io_correct_total (o : Options) (p : Ast.Env.program)
  (* [p]: the quoted program, well-typed *)
  (hwt_p : ∥ wt_template_program p ∥)
  (hmap : wf_template_inductives_mapping p.1 (inductives_mapping o)) nenv pc tp :
  (* [Σ]: its global environment; [f]: its main term, the function to compile *)
  let Σ := p.1 in let f := p.2 in
  (* CompileIO succeeds on [p] and generates the Clight program [pc] *)
  fst (compile_fo_io_wt o p hwt_p hmap) = compM.Ret (nenv, pc) ->
  (* CompCert's backend compiles [pc] to the assembly program [tp] *)
  transf_clight2_program pc = OK tp ->
  (* CompileIO determined [f : A -> B] ([A], [B] first-order, constants unfolded) *)
  exists A B, fo_arrow_types p = Some (A, B) /\
  (* for any implementation of the runtime (GC, getchar, putchar) meeting its specification *)
  exists cenv, forall gc_inv, runtime_input_spec cenv (Maps.PTree.empty unit) (globalenv pc) gc_inv ->
  (* for every input [a] *)
  forall a,
  (* [a] has type [A] *)
  ∥ empty_ext Σ ;;; [] |- a : A ∥ ->
  (* [a] is a value (it evaluates to itself) *)
  ∥ WcbvEval.eval Σ a a ∥ ->
  (* [f a] has type [B] *)
  ∥ empty_ext Σ ;;; [] |- tApp f [a] : B ∥ ->
  (* [f a] has a value [v] in the PCUIC translation of [p] (by normalisation) *)
  exists v, ∥ PCUICWcbvEval.eval (pcuic_env p) (pcuic_term p (tApp f [a])) v ∥ /\
  (* [s], the contents of stdin: [a] printed, optionally followed by a newline *)
  forall rest, rest = ""%bs \/ rest = fo_print.newline ->
  let s := String.append (print_value p a) rest in
  (* [out], the expected output: [v] printed (proof fields omitted) *)
  let out := print_pvalue p v in
  (* every behaviour [beh] of the assembly program *)
  forall beh, program_behaves (Asm.semantics tp) beh ->
  (* in which getchar returns, in order, a prefix of: the bytes of [s], then EOF (-1) *)
  reads (in_ints (string_bytes s)) beh ->
  (* terminates with exit code 0, its trace being: getchar reads all of [s] and EOF, *)
  (* then putchar writes exactly the bytes of [out] ([rs]: putchar's results, unconstrained) *)
  (exists rs, length rs = length (string_bytes out) /\
     beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)%list Int.zero) \/
  (* or reads a prefix of that input and then signals that it ran out of memory *)
  oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros Σ f; subst Σ f. move=> hok htp.
  have [A [B [har [cenv h]]]] := certirocq_compile_io_clight_total o p hwt_p hmap nenv pc hok.
  exists A, B; split; first exact: har.
  exists cenv => gc_inv hspec a hty_in hval_in hty.
  have [v [hev h']] := h gc_inv hspec a hty_in hval_in hty.
  exists v. split; first exact: hev. move=> rest hrest.
  have := h' rest hrest. cbv zeta. exact: io_clight_to_asm htp.
Qed.
End GuardIO.
