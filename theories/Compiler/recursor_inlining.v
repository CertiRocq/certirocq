(** * Inlining of the recursors of the program (λ□)

    MetaRocq's [ERecursorInlining] lists the recursors ([I_rect], [I_rec]) of the inductive types
    of an erased environment. This transformation inlines those of its input program with
    MetaRocq's verified inlining of constants ([EInlining], [Inlining.inline_transformation]).
    As the set of constants depends on the program, the transformation computes it from the
    environment of its input, and is then [Inlining.inline_transformation] for this set, followed
    by [Inlining.forget_inlining_info_transformation]: their proofs are its proofs.

    Followed by β-reduction, the inlining turns [I_rect P f g x] into a local fixpoint in which
    [f] and [g] are substituted, which the λ□ optimisations (specialisation, [fix_eta],
    [case_fun], ...) and λANF's then see.

    This file depends on MetaRocq only, and could move to MetaRocq's [Optimizations], with a
    field [inline_recursors] of [Optimizations.optimizations] (see [LboxOptimizations] below,
    which plays this role in CertiRocq meanwhile). *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames Transform.
From MetaRocq.Erasure Require Import EAst EProgram EWellformed EWcbvEval EGlobalEnv EInlining
  EFirstorder.
From MetaRocq.Erasure.Optimizations Require ERecursorInlining.
From MetaRocq.ErasurePlugin.transforms Require Optimizations Inlining.
From CertiRocq.Compiler Require ERemapLiterals.
Import Transform.

(** ** The recursors to inline *)

(** The constants without body of [Σ]: the axioms, and the constants implemented in C, whose
    bodies CertiRocq removes before erasure ([Pipeline_utils.strip_prim_bodies]) *)
Definition bodiless_constants (Σ : global_declarations) : KernameSet.t :=
  fold_left (fun s '(kn, d) =>
    match d with
    | ConstantDecl {| cst_body := None |} => KernameSet.add kn s
    | _ => s
    end) Σ KernameSet.empty.

(** The recursors of the inductive types of [Σ] that are constants of [Σ], but for the [excluded]
    ones (e.g. those that a remapping introduces) and for the constants without body. The
    inlining would leave the latter alone anyway: it only inlines bodies. *)
Definition recursors_to_inline (excluded : KernameSet.t) (Σ : global_declarations) : KernameSet.t :=
  let bodiless := bodiless_constants Σ in
  ERecursorInlining.recursor_inlinings_set
    (fun kn => KernameSet.mem kn excluded || KernameSet.mem kn bodiless) Σ.

(** ** The transformation *)

Section RecursorInlining.
  Context (efl : EEnvFlags) (wfl : WcbvFlags) (excluded : KernameSet.t)
    (hApp : has_tApp) (hBox : has_tBox || ~~ with_prop_case).

  (** The inlining of the recursors of [p] *)
  Definition inline_recursors_program (p : eprogram) : inlined_program :=
    inline_program (recursors_to_inline excluded p.1) p.

  (** [Inlining.inline_transformation] for the recursors of [p] *)
  Notation inline_tr p := (Inlining.inline_transformation efl wfl (recursors_to_inline excluded p.1)
    hApp hBox).

  #[local] Obligation Tactic := idtac.

  Program Definition recursor_inlining_transformation :
    Transform.self_transform global_context term (eval_eprogram wfl) (eval_eprogram wfl) :=
    {| Transform.name := "inlining of the recursors";
       Transform.transform p _ := forget_inlining_info (inline_recursors_program p);
       Transform.pre p := wf_eprogram efl p;
       Transform.post p := wf_eprogram efl p;
       (* The obseq of [Inlining.inline_transformation] *)
       Transform.obseq p _ _ v v' := v' = inline (inline_recursors_program p) v |}.
  Next Obligation.
    intros p pr. exact (Transform.correctness (inline_tr p) p pr).
  Qed.
  Next Obligation.
    intros p v pr ev. exact (Transform.preservation (inline_tr p) p v pr ev).
  Qed.

  (** The inductive types are unchanged *)
  Lemma recursor_inlining_minductive p pr kn :
    lookup_minductive (Transform.transform recursor_inlining_transformation p pr).1 kn =
    lookup_minductive p.1 kn.
  Proof.
    cbn [Transform.transform recursor_inlining_transformation]. rewrite /inline_recursors_program /inline_program.
    have h := lookup_mind_inlining efl (recursors_to_inline excluded p.1) p.1 kn. cbn zeta in h.
    destruct (inline_env _ p.1) as [Σ' inls]. exact h.
  Qed.

  (** First-order values are unchanged *)
  Lemma recursor_inlining_firstorder p v :
    firstorder_evalue_block p.1 v -> inline (inline_recursors_program p) v = v.
  Proof.
    intros h. rewrite /inline_recursors_program /inline_program.
    destruct (inline_env _ p.1) as [Σ' inls].
    exact (Inlining.inline_firstorder_block inls p.1 v h).
  Qed.
End RecursorInlining.

(** ** The λ□ optimisations of CertiRocq

    MetaRocq's ([Optimizations.optimizations]), the inlining of the recursors, which runs
    before them, and the literals of the remapped types, which their remapping (unsafe)
    makes primitive literals (see [metarocq_pipeline.certirocq_post_metarocq_pipeline]). *)
Record LboxOptimizations := {
  metarocq_optimizations : Optimizations.optimizations;
  inline_recursors : bool;
  remap_literals : ERemapLiterals.literal_remapping }.

Definition no_lbox_optimizations : LboxOptimizations :=
  {| metarocq_optimizations := Optimizations.no_optimizations;
     inline_recursors := false;
     remap_literals := ERemapLiterals.no_literals |}.
