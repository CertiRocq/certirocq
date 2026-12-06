From CertiRocq.Plugin Require Import CertiRocq.
From MetaRocq.Utils Require Import utils.
Open Scope bs_scope.

Import MonadNotation.
From MetaRocq.Template Require Import AstUtils Ast Pretty.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnvImpl PCUICSafeChecker.
From MetaRocq.PCUIC Require Import PCUICSN. 
From MetaRocq.SafeCheckerPlugin Require Import SafeTemplateChecker.
From MetaRocq.ErasurePlugin Require Import Erasure.
 
(* Program Definition infer_template_program {cf : config.checker_flags} {nor : PCUICSN.normalizing_flags} {guard : abstract_guard_impl}  *)
(*   (p : PCUICAst.PCUICEnvironment.program) φ *)
(*   : EnvCheck_wf_env_ext (∑ A, { X : wf_env_ext | *)
(*     ∥ (p.1, φ) = X.(wf_env_ext_referenced).(referenced_impl_env_ext) × wf_ext (p.1, φ) × (p.1, φ) ;;; [] |- p.2 : A ∥ }) := *)
(*   pp <- typecheck_program (cf := cf) optimized_abstract_env_impl p φ ;; *)
(*   ret (pp.π1 ; (exist (proj1_sig pp.π2) _)). *)
(* Next Obligation.  *)
(*   sq. destruct H; split; eauto. destruct p0; split; eauto. eapply BDToPCUIC.infering_typing; tea. eapply w. constructor. *)
(* Qed. *)

(* The checker takes its flags (MetaRocq's config.checker_flags) from the command: the
   default ones are Rocq's (config.default_checker_flags), but Rocq's libraries need the
   eta rules for functions and primitive records (with_eta, as MetaRocq UnsafeCheck),
   and Rocq's options -indices-matter and -type-in-type change two others (indices_matter
   and check_univs); prop_sub_type is MetaRocq's. Only Rocq's flags are verified. *)

(* Normalization needs the universes to be checked: without them (-type-in-type), it
   is assumed, as with them *)
Definition normalizing (cf : config.checker_flags) : @PCUICSN.normalizing_flags cf :=
  match config.check_univs as b return config.check_univs = b -> _ with
  | true => fun e => @PCUICSN.Build_normalizing_flags cf e
  | false => fun _ => todo "normalization without checking the universes"
  end eq_refl.

#[local,program] Instance assume_normalization {cf nor} : @PCUICSN.Normalization cf nor.
Next Obligation. todo "we should write a Template Monad program to prove normalization for the particular program being inferred, rather than axiomatizing it". Qed.
#[local] Existing Instance PCUICSN.normalization.

Program Definition infer_and_pretty_print_template_program {cf : config.checker_flags} {guard : abstract_guard_impl}
  {nor : normalizing_flags}
  (p : Ast.Env.program) φ
  : string + string :=
  let e' := PCUICProgram.trans_env_env (TemplateToPCUIC.trans_global_env p.1) in
  match infer_template_program (cf:=cf) p φ return string + string with
  | CorrectDecl t =>
    inl ("Environment is well-formed and " ^ Pretty.print_term (empty_ext p.1) [] false p.2 ^
         " has type: " ^ print_term (PCUICAst.PCUICEnvironment.empty_ext e') [] t.π1)
  | EnvError Σ (AlreadyDeclared id) =>
    inr ("Already declared: " ^ id)
  | EnvError Σ (IllFormedDecl id e) =>
    inr ("Type error: " ^ string_of_type_error Σ e ^ ", while checking " ^ id)
  end.

(* The well-formedness of a global environment alone: its declarations are checked one
   after the other, each in the environment of those before it, from the empty one *)
Program Definition check_template_env {cf : config.checker_flags} {guard : abstract_guard_impl}
  {nor : normalizing_flags} (Σ : Ast.Env.global_env) : string + string :=
  let Σ' := PCUICProgram.trans_env_env (TemplateToPCUIC.trans_global_env (clean_global_env Σ)) in
  match check_wf_env optimized_abstract_env_impl Σ' return string + string with
  | CorrectDecl _ => inl "Environment is well-formed"
  | EnvError Σ (AlreadyDeclared id) =>
    inr ("Already declared: " ^ id)
  | EnvError Σ (IllFormedDecl id e) =>
    inr ("Type error: " ^ string_of_type_error Σ e ^ ", while checking " ^ id)
  end.

(* [certirocqchk cf env_only p]: whether [p] is well-typed, with the flags [cf], or only
   its environment when [env_only] (its term is then ignored) *)
Definition certirocqchk (cf : config.checker_flags) (env_only : bool)
  (p : Template.Ast.Env.program) : bool :=
  let result :=
    if env_only then
      let () := msg_info "running type checking on the environment" in
      check_template_env (cf := cf) (guard := Erasure.fake_guard_impl) (nor := normalizing cf) p.1
    else
      let () := msg_info "running type checking on whole program" in
      infer_and_pretty_print_template_program
        (cf := cf)
        (guard := Erasure.fake_guard_impl)
        (nor := normalizing cf)
        p Levels.Monomorphic_ctx in
  match result with
  | inl ty => let () := msg_notice ty in true
  | inr err => let () := user_error err in false
  end.

Eval compute in "Compiling MetaRocq's checker".
Set Warnings "-primitive-turned-into-axiom".

(* The comparisons of MetaRocq (of names, lists, levels) combine those of their components
   with [compare_cont c d], which CertiRocq compiles as a function: it computes [d] even
   when [c] decides the result. Inlining it (as its OCaml extraction does, Extraction
   Inline), the β-reductions of erasure then compute [d] only when [c] is
   [Eq]. *)
From MetaRocq.Utils Require MRCompare.
CertiRocq Extract Inline [ MetaRocq.Utils.MRCompare.compare_cont ].

(* At -O 2, whose optimizations of λANF make the compiled checker faster *)
CertiRocq Compile --time -O 2 certirocqchk.
CertiRocq Generate Glue --output "glue" [ ].
