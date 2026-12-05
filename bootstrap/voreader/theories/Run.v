(** * Loops

    A loop that iterates a step function until it stops, by well-founded recursion on a
    measure that every step decreases. The accessibility proof is erased: compiled by
    CertiRocq, [run] is a plain loop, without fuel. *)

From Stdlib Require Import Wf_nat ZArith Uint63 Lia.

Section Run.

  Context {S R : Type} (step : S -> S + R) (measure : S -> nat)
    (step_decreases : forall s s', step s = inl s' -> measure s' < measure s).

  Definition run_body (s : S) (rec : forall s', ltof S measure s' s -> R) : R :=
    match step s as o return step s = o -> R with
    | inl s' => fun H => rec s' (step_decreases s s' H)
    | inr r => fun _ => r
    end eq_refl.

  Definition run : S -> R := Fix (well_founded_ltof S measure) (fun _ => R) run_body.

  Lemma run_eq s : run s = match step s with inl s' => run s' | inr r => r end.
  Proof.
    unfold run at 1. rewrite Fix_eq.
    - unfold run_body. generalize (step_decreases s).
      destruct (step s); reflexivity.
    - intros x f g Hfg. unfold run_body. generalize (step_decreases x).
      destruct (step x); intros; [apply Hfg|reflexivity].
  Qed.

  (** Reasoning about [run]: an invariant [P] relating the state to the eventual
      result, established for the final step and preserved backwards by each step. *)
  Lemma run_ind (P : S -> R -> Prop) :
    (forall s r, step s = inr r -> P s r) ->
    (forall s s', step s = inl s' -> P s' (run s') -> P s (run s')) ->
    forall s, P s (run s).
  Proof.
    intros Hstop Hstep s.
    induction s as [s IH] using (well_founded_induction (well_founded_ltof S measure)).
    rewrite run_eq. destruct (step s) eqn:E.
    - apply Hstep; [assumption|]. apply IH. apply step_decreases, E.
    - apply Hstop, E.
  Qed.

End Run.

(** The same loop, for any well-founded order decreased by the steps (e.g. a
    lexicographic order, when no measure in [nat] decreases). *)
Section RunWf.

  Context {S R : Type} (lt : S -> S -> Prop) (lt_wf : well_founded lt) (step : S -> S + R)
    (step_decreases : forall s s', step s = inl s' -> lt s' s).

  Definition run_wf_body (s : S) (rec : forall s', lt s' s -> R) : R :=
    match step s as o return step s = o -> R with
    | inl s' => fun H => rec s' (step_decreases s s' H)
    | inr r => fun _ => r
    end eq_refl.

  Definition run_wf : S -> R := Fix lt_wf (fun _ => R) run_wf_body.

  Lemma run_wf_eq s : run_wf s = match step s with inl s' => run_wf s' | inr r => r end.
  Proof.
    unfold run_wf at 1. rewrite Fix_eq.
    - unfold run_wf_body. generalize (step_decreases s).
      destruct (step s); reflexivity.
    - intros x f g Hfg. unfold run_wf_body. generalize (step_decreases x).
      destruct (step x); intros; [apply Hfg|reflexivity].
  Qed.

  Lemma run_wf_ind (P : S -> R -> Prop) :
    (forall s r, step s = inr r -> P s r) ->
    (forall s s', step s = inl s' -> P s' (run_wf s') -> P s (run_wf s')) ->
    forall s, P s (run_wf s).
  Proof.
    intros Hstop Hstep s.
    induction s as [s IH] using (well_founded_induction lt_wf).
    rewrite run_wf_eq. destruct (step s) eqn:E.
    - apply Hstep; [assumption|]. apply IH. apply step_decreases, E.
    - apply Hstop, E.
  Qed.

End RunWf.

(** The lexicographic order on pairs of [nat] *)
Definition lex2 (a b : nat * nat) : Prop :=
  fst a < fst b \/ (fst a = fst b /\ snd a < snd b).

Lemma lex2_wf : well_founded lex2.
Proof.
  intros [a b]. revert b.
  induction a as [a IHa] using (well_founded_induction lt_wf).
  intros b. induction b as [b IHb] using (well_founded_induction lt_wf).
  constructor. intros [a' b'] [H|[E H]]; simpl in *.
  - apply IHa, H.
  - subst a'. apply IHb, H.
Qed.

(** Bounded recursion: [ifix fail F n] is the fixpoint of [F] in which at most [n]
    nested calls are made, after which [fail] is called: [F^n fail]. The bound is a
    primitive integer, which each call decrements. By structural recursion on the
    accessibility of the bound, which is erased: compiled by CertiRocq, a call of the
    recursion costs a subtraction and the closure of the next call. The argument [a] is
    explicit, so that [ifix_acc m acc] is that closure rather than the unfolding of the
    next [F]. *)
Section IFix.

  Context {A B : Type} (fail : A -> B) (F : (A -> B) -> A -> B).

  Definition int_measure (i : int) : nat := Z.to_nat (Uint63.to_Z i).

  Lemma pred_decreases (n : int) :
    PrimInt63.eqb n 0 = false -> ltof int int_measure (PrimInt63.sub n 1) n.
  Proof.
    intros E. unfold ltof, int_measure. apply Uint63.eqb_false_spec in E.
    assert (Uint63.to_Z n <> 0%Z) by (intros H; apply E, Uint63.to_Z_inj; exact H).
    rewrite Uint63Axioms.sub_spec, Uint63.to_Z_1, Z.mod_small
      by (generalize (Uint63.to_Z_bounded n); lia).
    generalize (Uint63.to_Z_bounded n). lia.
  Qed.

  Fixpoint ifix_acc (n : int) (acc : Acc (ltof int int_measure) n) (a : A) {struct acc} : B :=
    match PrimInt63.eqb n 0 as b return PrimInt63.eqb n 0 = b -> B with
    | true => fun _ => fail a
    | false => fun E =>
      F (ifix_acc (PrimInt63.sub n 1)
           match acc with Acc_intro _ H => H _ (pred_decreases n E) end) a
    end eq_refl.

  Definition ifix (n : int) : A -> B := ifix_acc n (well_founded_ltof int int_measure n).

End IFix.
