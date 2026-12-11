(* certirocqchk on .vo files: [vochk [-j N] [--mode M] [--assume] [FLAGS] A.vo ... Z.vo] reads the libraries
   of the files, in this order (dependencies first), translates them to a MetaRocq global
   environment (bootstrap/voreader/theories/Library.v), and checks it with MetaRocq's safe checker,
   as certirocqchk (bootstrap/certirocqchk) does on the programs quoted by MetaRocq.

   With --assume, only the declarations of the last library are checked: those of the
   others (its dependencies) are assumed to be well-formed, as they are when they have
   been checked already (as rocqchk's -norec).

   The FLAGS set the checker's flags (config.checker_flags), whose default are Rocq's
   (config.default_checker_flags):
   - --eta: the eta rules for functions and primitive records ([with_eta], as MetaRocq
     UnsafeCheck). They are not verified, but Rocq's libraries need them
     (Corelib.Init.Logic.ex_rect already);
   - --no-check-univs: the universe constraints are not checked ([check_univs]);
   - --no-prop-sub-type: Prop is not a subtype of Type ([prop_sub_type]);
   - --indices-matter: the sorts of the indices count in those of the inductive types
     ([indices_matter]).

   The program is made of two units, compiled separately to C (by the certirocq
   command, see build_vochk.sh) and linked with vochk_main.c, which runs them:
   - [input] reads and translates the libraries of the command line;
   - [checker input j n] checks the environment of [input], as the worker [j] of [n]:
     the workers run in parallel, each checking one declaration out of [n].
   The checker does not depend on the reader: it is compiled once.

   --mode M chooses the units, among those of each mode that build_vochk.sh links
   together (see vochk_main.c): verified (the default, these) and fast (vochk_fast.v),
   which represents nat and the binary numbers by primitive integers and unboxes the
   small universe levels, which is not verified. *)

From Stdlib Require Import List PrimString Uint63.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.PCUIC Require PCUICAst PCUICProgram.
From MetaRocq.PCUIC Require Import PCUICSN.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnv PCUICWfEnvImpl PCUICSafeChecker.
From MetaRocq.SafeCheckerPlugin Require Import SafeTemplateChecker.
From MetaRocq.ErasurePlugin Require Import Erasure.
From CertiRocq.VoReader Require Library Reports.
Require voreader.
Import MonadNotation.

Notation pcuic_env := PCUICAst.PCUICEnvironment.global_env.
Notation pcuic_decls := PCUICAst.PCUICEnvironment.global_declarations.

(** ** The input *)

Local Open Scope pstring_scope.
Notation "a ++ b" := (cat a b) : pstring_scope.

Definition count (n : int) (what : PrimString.string) : PrimString.string :=
  Reports.dec n ++ " " ++ what.

(* The length of a list, as a primitive integer *)
Definition ilength {A} (l : list A) : int := fold_left (fun n _ => PrimInt63.add n 1) l 0%uint63.

(* The environment of the libraries of the files [paths], or the file that cannot be
   read *)
Fixpoint read_env (e : Library.env) (paths : list PrimString.string)
  : Library.env + PrimString.string :=
  match paths with
  | nil => inl e
  | cons path paths =>
    match voreader.read_library path with
    | None => inr path
    | Some (c, t) => read_env (Library.add_library c t e) paths
    end
  end.

(* The flags of the checker: Rocq's, which the options change *)
Definition default_flags : config.checker_flags := config.default_checker_flags.

Definition set_flag (o : PrimString.string) (cf : config.checker_flags)
  : option config.checker_flags :=
  let '{| config.check_univs := cu; config.prop_sub_type := ps; config.indices_matter := im;
          config.lets_in_constructor_types := lc; config.with_eta := eta |} := cf in
  let mk cu ps im eta :=
    {| config.check_univs := cu; config.prop_sub_type := ps; config.indices_matter := im;
       config.lets_in_constructor_types := lc; config.with_eta := eta |} in
  if Reports.is_option o "--eta" then Some (mk cu ps im true)
  else if Reports.is_option o "--no-check-univs" then Some (mk false ps im eta)
  else if Reports.is_option o "--no-prop-sub-type" then Some (mk cu false im eta)
  else if Reports.is_option o "--indices-matter" then Some (mk cu ps true eta)
  else None.

(* Whether --assume is given, the flags of the checker, and the files of the command
   line *)
Fixpoint options (args : list PrimString.string) (assume : bool) (cf : config.checker_flags)
  : bool * config.checker_flags * list PrimString.string :=
  match args with
  | cons o args' =>
    if Reports.is_option o "--assume" then options args' true cf
    else if Reports.is_option o "-j" then (* the number of workers, for vochk_main.c *)
      match args' with cons _ args'' => options args'' assume cf | nil => (assume, cf, nil) end
    else
      match set_flag o cf with
      | Some cf' => options args' assume cf'
      | None => (assume, cf, args)
      end
  | nil => (assume, cf, nil)
  end.

(** The environment of the libraries of the command line, in PCUIC (as the checker
    checks it), the number of its most recent declarations to check, and the flags of
    the checker *)
Definition input : option (pcuic_env * int * config.checker_flags) :=
  let '(assume, cf, paths) := options (tl (voreader.argv tt)) false default_flags in
  let deps := if assume then removelast paths else nil in
  match read_env Library.empty_env deps with
  | inr path => match voreader.print (path ++ ": cannot be read") with tt => None end
  | inl e0 =>
    match read_env e0 (if assume then cons (last paths "") nil else paths) with
    | inr path => match voreader.print (path ++ ": cannot be read") with tt => None end
    | inl e =>
      let Σ := Library.global_env e in
      let n := ilength (Env.declarations Σ) in
      let k := PrimInt63.sub n (ilength (Library.env_declarations e0)) in
      let Σ' := PCUICProgram.trans_env_env
                  (TemplateToPCUIC.trans_global_env (clean_global_env Σ)) in
      match voreader.print (count n "declarations, " ++ count k "to check") with
      | tt => Some (Σ', k, cf)
      end
    end
  end.

Local Close Scope pstring_scope.

(** ** The checker

    The safe checker checks an environment by adding its declarations one by one
    (PCUICSafeChecker.check_wf_decls), each checked in the environment of those before
    it. The environments it builds carry the proofs that they are well-formed: those of
    the declarations that a worker checks come from their checks, those of the others
    are assumed ([checked_elsewhere]). As they are propositions, they are erased by the
    compilation. *)

(* As certirocqchk: the normalization of the calculus is assumed *)
Axiom assume_normalization : forall {cf nor}, @PCUICSN.Normalization cf nor.

(* The checker assumes normalization only when it checks the universes
   ([PCUICSN.normalizing_flags]): without universe checks (--no-check-univs), the
   calculus does not normalize (Girard's paradox), and the checker may not terminate.
   That case assumes the flags anyway, which is inconsistent: as in MetaRocq's
   plugins, whose extraction erases them, the flags are only passed around. *)
Axiom unchecked_univs_normalizing : forall cf, @PCUICSN.normalizing_flags cf.

Definition normalizing (cf : config.checker_flags) : @PCUICSN.normalizing_flags cf :=
  match @config.check_univs cf as b return @config.check_univs cf = b -> _ with
  | true => fun H => {| PCUICSN.nor_check_univs := H |}
  | false => fun _ => unchecked_univs_normalizing cf
  end eq_refl.
#[local] Existing Instance assume_normalization.

(** The declarations that a worker does not check are assumed to be well-formed in
    the environment of those before them: those of the dependencies (with --assume),
    checked already, and those that the other workers check. The environment is
    well-formed if every worker succeeds. *)
Axiom checked_elsewhere :
  forall {cf : config.checker_flags} {guard : abstract_guard_impl}
    (X : X_env_type optimized_abstract_env_impl) kn d,
    forall Σ, abstract_env_rel X Σ -> ∥ on_global_decls Σ kn d ∥.

Module WfDecl.
  Import PCUICAst PCUICTyping.

  (** A declaration that is fresh and checked in an extension of [X] by its universes
      can be added to [X] *)
  Lemma checked_decl_wf {cf : config.checker_flags} {guard : abstract_guard_impl}
    (X : X_env_type optimized_abstract_env_impl)
    (X' : X_env_ext_type optimized_abstract_env_impl) kn d
    (pf : check_wf_env_ext_prop optimized_abstract_env_impl X X' (PCUICLookup.ulvls_decl_of_decl d))
    (fresh : abstract_env_lookup X' kn = None)
    (H : forall Σ, abstract_env_ext_rel X' Σ ->
                   ∥ on_global_decl cumulSpec0 (lift_typing typing) Σ kn d ∥) :
    forall Σ, abstract_env_rel X Σ -> ∥ PCUICWfEnv.on_global_decls Σ kn d ∥.
  Proof.
    intros Σ HΣ. destruct pf as [p1 _]. specialize (p1 Σ HΣ).
    pose proof (abstract_env_ext_wf X' p1) as [wfΣ].
    specialize (H _ p1) as [H].
    pose proof (abstract_env_lookup_correct' X' kn p1) as L0. cbn in L0.
    assert (L : lookup_env Σ kn = None) by (rewrite L0; exact fresh).
    sq. destruct Σ as [univs decls retro]. constructor.
    - apply fresh_global_iff_lookup_global_None. exact L.
    - exact wfΣ.2.
    - exact H.
  Qed.
End WfDecl.

Section Check.
  Context {cf : config.checker_flags} {nor : normalizing_flags} {guard : abstract_guard_impl}.
  Context {normalization : PCUICSN.Normalization}.

  Notation X_impl := optimized_abstract_env_impl.
  Notation X_env := (X_env_type X_impl).
  Notation EnvCheck := (EnvCheck (X_env_ext_type X_impl)).

  (** Adds the declarations [decls] (the oldest first, the first of index [i]) to the
      environment [X]: those whose index satisfies [sel] are checked, the others
      assumed *)
  Fixpoint add_decls (sel : int -> bool) (i : int) (X : X_env)
    (decls : pcuic_decls) {struct decls} : EnvCheck X_env :=
    match decls with
    | nil => ret X
    | cons d decls =>
      X <- (if sel i then
              '(exist X' pf) <- make_abstract_env_ext X_impl X d.1 (PCUICAst.PCUICLookup.ulvls_decl_of_decl d.2) ;;
              match abstract_env_lookup X' d.1 as o return abstract_env_lookup X' d.1 = o -> _ with
              | Some _ => fun _ =>
                EnvError (X_env_ext_type X_impl) X' (AlreadyDeclared (string_of_kername d.1))
              | None => fun fresh =>
                wt <- check_wf_decl X_impl
                        (normalization_in := fun Σ wfΣ _ => PCUICSN.normalization Σ wfΣ)
                        X X' d.1 d.2 pf ;;
                ret (abstract_env_add_decl X d.1 d.2 (WfDecl.checked_decl_wf X X' d.1 d.2 pf fresh wt))
              end eq_refl
            else ret (abstract_env_add_decl X d.1 d.2 (checked_elsewhere X d.1 d.2))) ;;
      add_decls sel (PrimInt63.add i 1) X decls
    end.

  (** The check of the universes of [Σ] and of its [k] most recent declarations whose
      index is [j] modulo [n] *)
  Definition check_part (Σ : pcuic_env) (k j n : int) : EnvCheck unit :=
    let univs := PCUICAst.PCUICEnvironment.ulvls Σ in
    let retro := PCUICAst.PCUICEnvironment.retroknowledge Σ in
    let decls := rev (PCUICAst.PCUICEnvironment.declarations Σ) in
    let first := PrimInt63.sub (ilength decls) k in
    X <- check_univs X_impl univs retro ;;
    add_decls (fun i => PrimInt63.leb first i && PrimInt63.eqb (PrimInt63.mod i n) j) 0%uint63
      (proj1_sig X) decls ;;
    ret tt.

End Check.

(** The worker [j] of [n]: 0 if the declarations it checks are well-formed, 1
    otherwise (or if there is no input) *)
Definition checker (inp : option (pcuic_env * int * config.checker_flags)) (j n : int) : int :=
  match inp with
  | None => 1
  | Some (Σ, k, cf) =>
    match check_part (cf := cf) (guard := Erasure.fake_guard_impl)
            (nor := normalizing cf) Σ k j n with
    | CorrectDecl _ => 0
    | EnvError Σ e =>
      let msg := match e with
                 | AlreadyDeclared id => ("already declared: " ^ id)%bs
                 | IllFormedDecl id e =>
                   ("type error: " ^ string_of_type_error Σ e ^ ", while checking " ^ id)%bs
                 end in
      match voreader.print (cat "error: " (Reports.ps_of_bs msg)) with tt => 1 end
    end
  end.
