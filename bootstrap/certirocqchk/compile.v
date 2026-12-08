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

(** ** The check of an environment that goes on after an error

    As MetaRocq's [check_wf_env], the declarations are checked one after the other,
    each in the environment of those before it, from the empty one. But a declaration
    that does not typecheck is rejected, with its error, and the check goes on without
    it: those that need it are then rejected too, as they name an undeclared constant
    or inductive type, which the report tells apart. And a declaration can be trusted:
    it is added unchecked, which is how the checker checks only the declarations of a
    library, as Rocq's kernel when it compiles it and rocqchk -norec. The proofs that
    the abstract environment needs are those of [check_wf_env] for the checked
    declarations, and an assumption ([todo]) for the trusted ones, which erasure
    removes. *)
From MetaRocq.SafeChecker Require PCUICWfEnv.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICProgram PCUICPretty.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC.

Module Collect.
  (* Not the notations of PCUICAst, which redefine those of Template's Ast *)
  Import PCUICWfEnv PCUICAst.PCUICEnvironment PCUICAst.PCUICLookup PCUICTyping PCUICProgram TemplateToPCUIC.

  Section Collect.
    Context {cf : config.checker_flags} {nor : normalizing_flags}.
    Context (X_impl : abstract_env_impl).
    Context (normalization : forall Σ, wf_ext Σ -> NormalizationIn Σ).
    Context (univs : ContextSet.t) (retro : Retroknowledge.t).

    Definition env_of (decls : global_declarations) : global_env :=
      {| ulvls := univs; declarations := decls; retroknowledge := retro |}.

    (** The declarations accepted so far, and their abstract environment *)
    Record state := mk_state {
      st_decls : global_declarations;
      st_env : X_env_type X_impl;
      st_rel : forall Σ, Σ ∼ st_env -> Σ = env_of st_decls }.

    Lemma add_decl_rel (st : state) kn d pf Σ :
      Σ ∼ abstract_env_add_decl (st_env st) kn d pf -> Σ = env_of ((kn, d) :: st_decls st).
    Proof.
      intros h. destruct (abstract_env_exists (st_env st)) as [[Σ0 h0]].
      pose proof (abstract_env_add_decl_correct _ _ kn d pf h0) as h1.
      rewrite (abstract_env_irr _ h h1), (st_rel st _ h0). reflexivity.
    Qed.

    (** Adds the declaration [d] named [kn], when [kn] is fresh, and, if [check], when
        it typechecks. Freshness is a lookup in the abstract environment. *)
    Program Definition add_decl (st : state) (kn : kername) (d : global_decl) (check : bool)
      : state + env_error :=
      match abstract_env_lookup (abstract_env_empty_ext (st_env st)) kn with
      | Some _ => inr (AlreadyDeclared (string_of_kername kn))
      | None =>
        if check then
          match make_abstract_env_ext X_impl (st_env st) kn (ulvls_decl_of_decl d) with
          | EnvError _ e => inr e
          | CorrectDecl X' =>
            match @check_wf_decl cf nor X_impl (st_env st) (proj1_sig X') _ kn d (proj2_sig X') with
            | EnvError _ e => inr e
            | CorrectDecl H =>
              inl {| st_decls := (kn, d) :: st_decls st;
                     st_env := abstract_env_add_decl (st_env st) kn d _;
                     st_rel := add_decl_rel st kn d _ |}
            end
          end
        else
          inl {| st_decls := (kn, d) :: st_decls st;
                 st_env := abstract_env_add_decl (st_env st) kn d
                   (fun Σ _ => todo "trusted declaration" (∥ PCUICWfEnv.on_global_decls Σ kn d ∥));
                 st_rel := add_decl_rel st kn d _ |}
      end.
    Next Obligation.
      clear Heq_anonymous Heq_anonymous1. destruct H1 as [H1 _].
      specialize (H1 _ H0). specialize (H _ H1).
      pose proof (abstract_env_ext_wf _ H1) as Hwf.
      assert (He : (Σ, Monomorphic_ctx) ∼_ext abstract_env_empty_ext (st_env st))
        by (apply abstract_env_empty_ext_rel; split; auto).
      pose proof (abstract_env_lookup_correct' _ kn He) as hl.
      rewrite <- Heq_anonymous0 in hl. cbn in hl.
      sq. destruct Hwf as [_ Hu]. constructor; auto.
      - now apply PCUICAst.fresh_global_iff_lookup_global_None.
      - destruct Σ; exact H.
    Qed.

    (** Adds the declarations [ds], oldest first: those that [to_check] trusts are
        added unchecked, the others when they typecheck; otherwise they are rejected,
        with their error (in [errs], newest first), and the next ones are checked
        without them *)
    Fixpoint check_decls (to_check : kername -> bool) (st : state) (ds : global_declarations)
      (errs : list (kername * env_error)) : state * list (kername * env_error) :=
      match ds with
      | [] => (st, errs)
      | (kn, d) :: ds =>
        match add_decl st kn d (to_check kn) with
        | inl st' => check_decls to_check st' ds errs
        | inr e => check_decls to_check st ds ((kn, e) :: errs)
        end
      end.

    (** The environment of the declarations [decls] (newest first) that typecheck, and
        the errors of the others, oldest first. Only an error in the universes of the
        environment stops the check. *)
    Definition check_env (to_check : kername -> bool) (decls : global_declarations)
      : EnvCheck (X_env_ext_type X_impl) (state * list (kername * env_error)) :=
      match check_univs X_impl univs retro with
      | EnvError Σ e => EnvError _ Σ e
      | CorrectDecl X =>
        let st := {| st_decls := []; st_env := proj1_sig X; st_rel := proj1 (proj2_sig X) |} in
        let '(st, errs) := check_decls to_check st (List.rev decls) [] in
        CorrectDecl _ (st, List.rev errs)
      end.

    (** The type of the term [t] in the environment of [st] *)
    Program Definition infer_in (st : state) (t : PCUICAst.term)
      : EnvCheck (X_env_ext_type X_impl) PCUICAst.term :=
      X' <- make_abstract_env_ext X_impl (st_env st) (MPfile [], "toplevel term") Monomorphic_ctx ;;
      inft <- @infer_term cf nor X_impl (proj1_sig X') _ t ;;
      ret inft.π1.
  End Collect.

  (** The library of a module path: the root of the path *)
  Fixpoint mp_library (mp : modpath) : option dirpath :=
    match mp with
    | MPfile dp => Some dp
    | MPbound _ _ _ => None
    | MPdot mp _ => mp_library mp
    end.

  (** Whether the declaration [kn] is checked: all of them are, with the scope [None];
      with [Some dp], only those of the library [dp] *)
  Definition to_check (scope : option dirpath) (kn : kername) : bool :=
    match scope with
    | None => true
    | Some dp => match mp_library kn.1 with Some dp' => eqb dp dp' | None => true end
    end.

  Definition string_of_env_error Σ (e : env_error) : string :=
    match e with
    | AlreadyDeclared id => "Already declared: " ^ id
    | IllFormedDecl id e => "Type error: " ^ string_of_type_error Σ e ^ ", while checking " ^ id
    end.

  (** The rejected declaration among [rejected] whose absence is the error [e] *)
  Definition dependency_error (rejected : list kername) (e : env_error) : option kername :=
    let rejected_kn kn := if existsb (eqb kn) rejected then Some kn else None in
    match e with
    | IllFormedDecl _ (UndeclaredConstant kn) => rejected_kn kn
    | IllFormedDecl _ (UndeclaredInductive ind) => rejected_kn (inductive_mind ind)
    | IllFormedDecl _ (UndeclaredConstructor ind _) => rejected_kn (inductive_mind ind)
    | _ => None
    end.

  (** The errors [errs] (oldest first) of declarations that do not typecheck, and the
      declarations that are rejected only because they need a rejected one, with it *)
  Fixpoint classify (rejected : list kername) (errs : list (kername × env_error))
    : list (kername × env_error) × list (kername × kername) :=
    match errs with
    | [] => ([], [])
    | (kn, e) :: errs =>
      let '(own, deps) := classify (kn :: rejected) errs in
      match dependency_error rejected e with
      | Some kn' => (own, (kn, kn') :: deps)
      | None => ((kn, e) :: own, deps)
      end
    end.

  Definition report Σ (nchecked : nat) (errs : list (kername × env_error)) : string :=
    let '(own, deps) := classify [] errs in
    let lines := map (fun '(_, e) => string_of_env_error Σ e) own in
    let dep_lines :=
      map (fun '(kn, kn') => "  " ^ string_of_kername kn ^ " (needs " ^ string_of_kername kn' ^ ")") deps in
    string_of_nat (List.length errs) ^ " of the " ^ string_of_nat nchecked ^
      " declarations checked do not typecheck:" ^ nl ^
    String.concat nl lines ^
    (match deps with
     | [] => ""
     | _ => nl ^ string_of_nat (List.length deps) ^
           " of them only because they need a rejected declaration:" ^ nl ^
           String.concat nl dep_lines
     end).

  Definition count_checked (tc : kername -> bool) (decls : global_declarations) : nat :=
    List.length (filter (fun '(kn, _) => tc kn) decls).

  (** [check_program env_only scope p]: the declarations of the environment of [p] that
      [scope] selects are checked, all of them, and when not [env_only], the term of
      [p], in the environment of those that typecheck *)
  Definition check_program {cf : config.checker_flags} {guard : abstract_guard_impl}
    {nor : normalizing_flags} (env_only : bool) (scope : option dirpath)
    (p : Ast.Env.program) : string + string :=
    let Σm := trans_global_env (clean_global_env p.1) in
    let Σ := trans_env_env Σm in
    let decls := declarations Σ in
    let tc := to_check scope in
    let nchecked := count_checked tc decls in
    let ntrusted := List.length decls - nchecked in
    let summary :=
      string_of_nat nchecked ^ " declarations checked" ^
      (if Nat.eqb ntrusted 0 then "" else ", " ^ string_of_nat ntrusted ^ " trusted") in
    match check_env optimized_abstract_env_impl (fun Σ h => PCUICSN.normalization Σ h)
            (ulvls Σ) (retroknowledge Σ) tc decls with
    | EnvError Σ' e => inr (string_of_env_error Σ' e)
    | CorrectDecl (_, (_ :: _) as errs) => inr (report (empty_ext Σ) nchecked errs)
    | CorrectDecl (st, []) =>
      if env_only then inl ("Environment is well-formed (" ^ summary ^ ")")
      else
        match infer_in optimized_abstract_env_impl (fun Σ h => PCUICSN.normalization Σ h) _ _ st
                (trans Σm p.2) with
        | EnvError Σ' e => inr (string_of_env_error Σ' e)
        | CorrectDecl ty =>
          inl ("Environment is well-formed (" ^ summary ^ ") and " ^
               Pretty.print_term (Ast.Env.empty_ext p.1) [] false p.2 ^
               " has type: " ^ PCUICPretty.print_term (empty_ext Σ) true [] true false ty)
        end
    end.
End Collect.

(* [certirocqchk cf env_only scope p]: whether [p] is well-typed, with the flags [cf], or
   only its environment when [env_only] (its term is then ignored). All the declarations
   of the environment are checked, with the scope [None]; with [Some dp], only those of
   the library [dp], the others being trusted. Every declaration that does not typecheck
   is reported, not only the first. *)
Definition certirocqchk (cf : config.checker_flags) (env_only : bool)
  (scope : option Kernames.dirpath) (p : Template.Ast.Env.program) : bool :=
  let () := msg_info (if env_only then "running type checking on the environment"
                      else "running type checking on whole program") in
  match Collect.check_program (cf := cf) (guard := Erasure.fake_guard_impl) (nor := normalizing cf)
          env_only scope p with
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

(* At -O 2, whose optimizations of λANF make the compiled checker faster, with the
   verified λ□ optimisations of MetaRocq and the inlining of recursors, but for the
   elimination of common subexpressions, which is slow on large programs *)
CertiRocq Compile --time -O 2 --lbox-opt all --lbox-opt nocse certirocqchk.
CertiRocq Generate Glue --output "glue" [ ].
