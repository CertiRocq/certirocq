(* Set library utilities. Part of the CertiRocq project.
 * Author: Anonymized, 2016
 *)

From Stdlib Require Import PArith.PArith MSets.MSetInterface MSets.MSetPositive Classes.Morphisms Sets.Ensembles
     Relations.Relations Lists.List SetoidList Permutation micromega.Lia.
Require Import compcert.lib.Coqlib LambdaANF.tactics.
From CertiRocq.LambdaANF Require Import Ensembles_util List_util functions.

(** Sets of positives as binary tries, as [PTree]: membership and insertion follow the bits
    of the element, without comparing positives (the red-black trees of [MSetRBT] compared
    them bit by bit at each node). [MSetPositive.PositiveSet], whose specifications are
    restated with [Logic.eq] in place of [E.eq], which [subst] and [inv] do not unfold. The
    elements are sorted by [E.lt], which compares the bits from the least significant one. *)
Module PS <: MSetInterface.S.
  Module P := MSetPositive.PositiveSet.
  Module E := P.E.
  Definition elt := E.t.
  Definition t := P.t.
  Definition empty : t := P.empty.
  Definition is_empty : t -> bool := P.is_empty.
  Definition mem : elt -> t -> bool := P.mem.
  Definition add : elt -> t -> t := P.add.
  Definition singleton : elt -> t := P.singleton.
  Definition remove : elt -> t -> t := P.remove.
  Definition union : t -> t -> t := P.union.
  Definition inter : t -> t -> t := P.inter.
  Definition diff : t -> t -> t := P.diff.
  Definition equal : t -> t -> bool := P.equal.
  Definition subset : t -> t -> bool := P.subset.
  Definition fold : forall B : Type, (elt -> B -> B) -> t -> B -> B := P.fold.
  Arguments fold {B} _ _ _.
  Definition for_all : (elt -> bool) -> t -> bool := P.for_all.
  Definition exists_ : (elt -> bool) -> t -> bool := P.exists_.
  Definition filter : (elt -> bool) -> t -> t := P.filter.
  Definition partition : (elt -> bool) -> t -> t * t := P.partition.
  Definition cardinal : t -> nat := P.cardinal.
  Definition elements : t -> list elt := P.elements.
  Definition choose : t -> option elt := P.choose.
  Definition In : elt -> t -> Prop := P.In.
  #[global] Instance In_compat : Proper (Logic.eq ==> Logic.eq ==> iff) In := P.In_compat.
  Definition Equal s s' := forall a : elt, In a s <-> In a s'.
  Definition Subset s s' := forall a : elt, In a s -> In a s'.
  Definition Empty s := forall a : elt, ~ In a s.
  Definition For_all (P : elt -> Prop) s := forall x, In x s -> P x.
  Definition Exists (P : elt -> Prop) s := exists x, In x s /\ P x.
  Definition eq := Equal.
  #[global] Instance eq_equiv : Equivalence Equal := P.eq_equiv.
  Definition eq_dec : forall x y : t, {Equal x y} + {~ Equal x y} := P.eq_dec.
  Definition mem_spec : forall s x, mem x s = true <-> In x s := P.mem_spec.
  Definition equal_spec : forall s s', equal s s' = true <-> Equal s s' := P.equal_spec.
  Definition subset_spec : forall s s', subset s s' = true <-> Subset s s' := P.subset_spec.
  Definition empty_spec : Empty empty := P.empty_spec.
  Definition is_empty_spec : forall s, is_empty s = true <-> Empty s := P.is_empty_spec.
  Definition add_spec : forall s x y, In y (add x s) <-> y = x \/ In y s := P.add_spec.
  Definition remove_spec : forall s x y, In y (remove x s) <-> In y s /\ y <> x := P.remove_spec.
  Definition singleton_spec : forall x y, In y (singleton x) <-> y = x := P.singleton_spec.
  Definition union_spec : forall s s' x, In x (union s s') <-> In x s \/ In x s' := P.union_spec.
  Definition inter_spec : forall s s' x, In x (inter s s') <-> In x s /\ In x s' := P.inter_spec.
  Definition diff_spec : forall s s' x, In x (diff s s') <-> In x s /\ ~ In x s' := P.diff_spec.
  Definition fold_spec : forall s (A : Type) (i : A) (f : elt -> A -> A),
    fold f s i = fold_left (fun a e => f e a) (elements s) i := P.fold_spec.
  Definition cardinal_spec : forall s, cardinal s = length (elements s) := P.cardinal_spec.
  Definition filter_spec : forall s x f, Proper (Logic.eq ==> Logic.eq) f ->
    (In x (filter f s) <-> In x s /\ f x = true) := P.filter_spec.
  Definition for_all_spec : forall s f, Proper (Logic.eq ==> Logic.eq) f ->
    (for_all f s = true <-> For_all (fun x => f x = true) s) := P.for_all_spec.
  Definition exists_spec : forall s f, Proper (Logic.eq ==> Logic.eq) f ->
    (exists_ f s = true <-> Exists (fun x => f x = true) s) := P.exists_spec.
  Definition partition_spec1 : forall s f, Proper (Logic.eq ==> Logic.eq) f ->
    Equal (fst (partition f s)) (filter f s) := P.partition_spec1.
  Definition partition_spec2 : forall s f, Proper (Logic.eq ==> Logic.eq) f ->
    Equal (snd (partition f s)) (filter (fun x => negb (f x)) s) := P.partition_spec2.
  Definition elements_spec1 : forall s x, InA Logic.eq x (elements s) <-> In x s :=
    P.elements_spec1.
  Definition elements_spec2w : forall s, NoDupA Logic.eq (elements s) := P.elements_spec2w.
  Definition choose_spec1 : forall s x, choose s = Some x -> In x s := P.choose_spec1.
  Definition choose_spec2 : forall s, choose s = None -> Empty s := P.choose_spec2.
  Definition compare : t -> t -> comparison := P.compare.
  Definition min_elt : t -> option elt := P.min_elt.
  Definition max_elt : t -> option elt := P.max_elt.
  Definition lt : t -> t -> Prop := P.lt.
  #[global] Instance lt_strorder : StrictOrder lt := P.lt_strorder.
  #[global] Instance lt_compat : Proper (Equal ==> Equal ==> iff) lt := P.lt_compat.
  Definition compare_spec : forall s s', CompSpec eq lt s s' (compare s s') := P.compare_spec.
  Definition elements_spec2 : forall s, Sorted E.lt (elements s) := P.elements_spec2.
  Definition min_elt_spec1 : forall s x, min_elt s = Some x -> In x s := P.min_elt_spec1.
  Definition min_elt_spec2 : forall s x y, min_elt s = Some x -> In y s -> ~ E.lt y x :=
    P.min_elt_spec2.
  Definition min_elt_spec3 : forall s, min_elt s = None -> Empty s := P.min_elt_spec3.
  Definition max_elt_spec1 : forall s x, max_elt s = Some x -> In x s := P.max_elt_spec1.
  Definition max_elt_spec2 : forall s x y, max_elt s = Some x -> In y s -> ~ E.lt x y :=
    P.max_elt_spec2.
  Definition max_elt_spec3 : forall s, max_elt s = None -> Empty s := P.max_elt_spec3.
  Definition choose_spec3 : forall s s' x y, choose s = Some x -> choose s' = Some y ->
    Equal s s' -> x = y := P.choose_spec3.
End PS.

Import PS.

(** Some set lemmas that might be useful *)
Lemma Subset_add s s' e :
  Subset s s' ->
  Subset (add e s) (add e s').
Proof.
  intros H e' HIn. eapply add_spec in HIn.
  inv HIn; eapply add_spec; eauto.
Qed.

Lemma Subset_union_l s s' s'' :
  Subset s s' ->
  Subset (union s'' s) (union s'' s').
Proof.
  intros H e' HIn. eapply union_spec in HIn.
  inv HIn; eapply union_spec; eauto.
Qed.

Lemma Subset_union_r s s' s'' :
  Subset s s' ->
  Subset (union s s'') (union s' s'').
Proof.
  intros H e' HIn. eapply union_spec in HIn.
  inv HIn; eapply union_spec; eauto.
Qed.

Lemma Subset_refl s :
  Subset s s.
Proof.
  intros H e; eauto.
Qed.

Lemma Subset_union_mon_l s s' s'' :
  Subset s s' ->
  Subset s (union s' s'').
Proof.
  intros H e' HIn.
  eapply union_spec; eauto.
Qed.

Lemma Subset_union_mon_r s s' s'' :
  Subset s s' ->
  Subset s (union s'' s').
Proof.
  intros H e' HIn.
  eapply union_spec; eauto.
Qed.

Definition union_list (s : PS.t) (l : list elt) : PS.t :=
  List.fold_left (fun set e => add e set) l s.

Lemma union_list_spec (s : PS.t) (l : list elt) :
  forall (x : elt), In x (union_list s l) <->
                    In x s \/ List.In x l.
Proof.
  revert s; induction l as [| x xs IHxs ]; simpl;
  intros s e; split; intros H; eauto.
  - inv H; eauto. contradiction.
  - eapply IHxs in H. inversion H as [H1 | H2]; eauto.
    eapply add_spec in H1; inv H1; eauto.
  - inversion H as [H1 | [ H2 | H3 ]]; subst;
    eapply IHxs; solve [ left; eapply add_spec; eauto
                       | right; eauto ].
Qed.

Definition diff_list (s : PS.t) (l : list elt) : PS.t :=
  List.fold_left (fun set e => remove e set) l s.

Lemma diff_list_spec (s : PS.t) (l : list elt) :
  forall (x : elt), In x (diff_list s l) <->
                    In x s /\ ~ List.In x l.
Proof.
  revert s; induction l as [| x xs IHxs ]; simpl;
  intros s e; split; intros H; eauto.
  - inv H; eauto.
  - eapply IHxs in H. inversion H as [H1 H2]; eauto.
    eapply remove_spec in H1; inv H1; split; eauto.
    intros [Hc | Hc]; congruence.
  - eapply IHxs. inversion H as [H1 H2]. split.
    * eapply remove_spec. split; eauto.
    * intros Hc. eauto.
Qed.


Lemma Subset_union_list s s' l :
  Subset s s' ->
  Subset (union_list s l) (union_list s' l).
Proof.
  intros H e' HIn. eapply union_list_spec in HIn.
  inv HIn; eapply union_list_spec; eauto.
Qed.

Lemma eq_lists (l1 l2 : list elt) :
  Sorted.Sorted E.lt l1 ->
  Sorted.Sorted E.lt l2 ->
  SetoidList.NoDupA Logic.eq l1 ->
  SetoidList.NoDupA Logic.eq l2 ->
  (forall x, SetoidList.InA Logic.eq x l1 <-> SetoidList.InA Logic.eq x l2) ->
  l1 = l2.
Proof.
  intros Hs1 Hs2 _ _ Helem.
  assert (Heq : SetoidList.eqlistA Logic.eq l1 l2).
  { eapply SetoidList.SortA_equivlistA_eqlistA; eauto.
    - exact eq_equivalence.
    - exact E.lt_strorder.
    - exact E.lt_compat. }
  clear -Heq. induction Heq; congruence.
Qed.

Lemma elements_eq s1 s2 :
  Equal s1 s2 ->
  elements s1 = elements s2.
Proof.
  intros H. apply eq_lists.
  apply elements_spec2. apply elements_spec2.
  apply elements_spec2w. apply elements_spec2w.
  intros x'; split; intros H';
  eapply elements_spec1; eapply elements_spec1 in H';
  eapply H; eauto.
Qed.

Ltac apply_set_specs_ctx :=
  match goal with
    | [ H : In _ (add _ _) |- _ ] =>
      apply add_spec in H; inv H
    | [ H : In _ (remove _ _) |- _ ] =>
      apply remove_spec in H; inv H
    | [ H : In _  (singleton _ ) |- _ ] =>
      apply singleton_spec in H; subst
    | [ H : In _ (union _ _) |- _ ] =>
      apply union_spec in H; inv H
    | [ H : In _ (diff _ _) |- _ ] =>
      apply diff_spec in H; inv H
    | [ H : In _ (diff_list _ _) |- _ ] =>
      apply diff_list_spec in H; inv H
    | [ H : In _ (union_list _ _) |- _ ] =>
      apply union_list_spec in H; inv H
  end.

Ltac apply_set_specs :=
  match goal with
    | [ |- In _ (add _ _) ] =>
      apply add_spec
    | [ |- In _ (remove _ _) ] =>
      apply remove_spec; split
    | [ |- In _  (singleton _ ) ] =>
      apply singleton_spec
    | [ |- In _ (union _ _) ] =>
      apply union_spec
    | [ |- In _ (diff _ _) ] =>
      apply diff_spec; split
    | [ |- In _ (diff_list _ _) ] =>
      apply diff_list_spec; split
    | [ |- In _ (union_list _ _) ] =>
      apply union_list_spec
  end.

Lemma Subset_Equal s s' :
  Subset s s' ->
  Subset s' s ->
  Equal s s'.
Proof.
  intros H1 H2 x. split; eauto.
Qed.

Lemma Equal_Subset_l s s' :
  Equal s s' ->
  Subset s s'.
Proof.
  intros H1 x Hin. apply H1; eauto.
Qed.

Lemma Equal_Subset_r s s' :
  Equal s s' ->
  Subset s' s.
Proof.
  intros H1 x Hin. apply H1; eauto.
Qed.

Lemma union_assoc s1 s2 s3 :
  Equal (union (union s1 s2) s3) (union s1 (union s2 s3)).
Proof.
  split; intros HIn; repeat apply_set_specs_ctx; apply_set_specs; eauto;
  solve [ right; apply_set_specs; eauto | left; apply_set_specs; eauto ].
Qed.

Lemma union_sym s1 s2 :
  Equal (union s1 s2) (union s2 s1).
Proof.
  split; intros HIn; repeat apply_set_specs_ctx; apply_set_specs; eauto;
  solve [ right; apply_set_specs; eauto | left; apply_set_specs; eauto ].
Qed.


(* Equality morphisms *)

#[global] Instance Proper_In x :  Proper (Equal ==> iff) (In x).
Proof.
  constructor; intros Hin; eapply H; eauto.
Qed.

#[global] Instance Proper_union_r x :  Proper (Equal ==> Equal) (union x).
Proof.
  constructor; intros Hin; apply_set_specs_ctx; apply_set_specs; eauto;
  right; apply H; eauto.
Qed.

#[global] Instance Proper_union_l :  Proper (Equal ==> Logic.eq ==> Equal) union.
Proof.
  constructor; intros; apply_set_specs_ctx; apply_set_specs; eauto;
  left; apply H; eauto.
Qed.

#[global] Instance Proper_elements :  Proper (Equal ==> Logic.eq) elements.
Proof.
  intros x y Heq; eauto. eapply elements_eq. eassumption.
Qed.

#[global] Instance Proper_carinal :  Proper (Equal ==> Logic.eq) cardinal.
Proof.
  intros x y Heq; eauto. rewrite !cardinal_spec, Heq. reflexivity.
Qed.

#[global] Instance union_proper_l :  Proper (PS.Equal ==> eq ==> PS.Equal) PS.union.
Proof.
  intros x y Heq1 x' y' Heq2; subst.
  intros z; split; intros Hin; eapply PS.union_spec in Hin;
  inv Hin; eapply PS.union_spec; now firstorder.
Qed.

#[global] Instance diff_proper_l :  Proper (PS.Equal ==> eq ==> PS.Equal) PS.diff.
Proof.
  intros x y Heq1 x' y' Heq2; subst.
  intros z; split; intros Hin; eapply PS.diff_spec in Hin;
  inv Hin; eapply PS.diff_spec; now firstorder.
Qed.

#[global] Instance diff_proper_r :  Proper (eq ==> PS.Equal ==> PS.Equal) PS.diff.
Proof.
  intros x y Heq1 x' y' Heq2; subst.
  intros z; split; intros Hin; eapply PS.diff_spec in Hin;
  inv Hin; eapply PS.diff_spec; now firstorder.
Qed.


Lemma PS_nonempty_add (S : PS.t) :
  PS.cardinal S > 0 ->
  exists x S', ~ PS.In x S' /\ PS.Equal S (PS.add x S').
Proof.
  intros Hsize. destruct (PS.elements S) as [| e l] eqn:Helem.
  - rewrite PS.cardinal_spec, Helem in Hsize; eauto. simpl in *. lia.
  - eexists e, (PS.remove e S). split.

    intros Hin. eapply PS.remove_spec in Hin.
    inv Hin; eauto.

    intros x. split; intros Hin.
    destruct (Coqlib.peq x e); subst.
    + eapply PS.add_spec. now left.
    + eapply PS.add_spec. right.
      eapply PS.remove_spec. split; eauto.
    + eapply PS.add_spec in Hin. inv Hin; subst.
      eapply PS.elements_spec1. rewrite Helem.
      now constructor.
      eapply PS.remove_spec in H. inv H; eauto.
Qed.

Lemma PS_add_elements S x :
  ~ PS.In x S ->
  Permutation (x :: PS.elements S) (PS.elements (PS.add x S)).
Proof.
  intros Hnin.
  eapply NoDup_Permutation.
  - constructor. intros Hin. eapply Hnin.
    eapply PS.elements_spec1. eapply In_InA; try eassumption.
    now eauto with typeclass_instances.
    eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  - eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  - intros y. split.
    + intros Hin. inv Hin.

      assert (HinA : InA Logic.eq y (PS.elements (PS.add y S))).
      { eapply PS.elements_spec1. eapply PS.add_spec. now left. }
      edestruct InA_alt as [[z [Heq1 Hin]] _]. eassumption.
      subst. eassumption.

      eapply In_InA in H.
      assert (HinA : InA Logic.eq y (PS.elements (PS.add x S))).
      { eapply PS.elements_spec1. eapply PS.add_spec. right.
        eapply PS.elements_spec1 in H. eassumption. }

      edestruct InA_alt as [[z [Heq1 Hin]] _]. eassumption. subst.
      subst. eassumption.

      now eauto with typeclass_instances.
    + intros Hin.
      eapply In_InA in Hin.

      eapply PS.elements_spec1 in Hin.
      eapply PS.add_spec in Hin. inv Hin.
      now constructor.
      constructor 2.

      assert (HinA : InA Logic.eq y (PS.elements S)).
      { eapply PS.elements_spec1. eassumption. }

      edestruct InA_alt as [[z [Heq1 Hin]] _]. eassumption.
      subst. eassumption.

      now eauto with typeclass_instances.
Qed.

Lemma PS_cardinal_empty S :
  PS.cardinal S = 0 -> PS.Equal S PS.empty.
Proof.
  intros Heq x. rewrite PS.cardinal_spec in Heq.
  split; intros Hin.
  - eapply PS.elements_spec1 in Hin.
    destruct (PS.elements S) as [| x1 l1 ]. now inv Hin.
    now inv Heq.
  - inv Hin.
Qed.

Lemma PS_cardinal_add (S : PS.t) x :
  ~ PS.In x S ->
  1 + PS.cardinal S = PS.cardinal (PS.add x S).
Proof.
  intros Hnin. rewrite !PS.cardinal_spec.
  erewrite (@Permutation_length _ (PS.elements (PS.add x S)));
    [| symmetry; now apply PS_add_elements ].
  reflexivity.
Qed.

Lemma PS_ind (P : PS.t -> Prop) {_ : Proper (PS.Equal ==> iff) P} :
  P PS.empty ->
  (forall x S, ~ PS.In x S -> P S -> P (PS.add x S)) ->
  (forall S, P S).
Proof.
  intros Hemp IH S.
  assert (Hs: PS.cardinal S = PS.cardinal S) by reflexivity.
  revert Hs.
  generalize (PS.cardinal S) at 1. intros n.
  revert S. induction n; intros S Heq.
  - eapply H. eapply PS_cardinal_empty. now eauto. eassumption.
  - edestruct PS_nonempty_add as (e & S' & HninS & HeqS).
    rewrite <- Heq. lia.
    eapply H. eassumption. eapply IH.
    eassumption. eapply IHn.
    rewrite HeqS in Heq. simpl in Heq.
    rewrite <- PS_cardinal_add in Heq. lia.
    eassumption.
Qed.


(** * Coercion from set *)

Definition FromSet (s : PS.t) : Ensemble positive :=
  FromList (elements s).

Lemma FromSet_sound (S : Ensemble positive) (s : PS.t) x :
  S <--> FromSet s ->
  x \in S -> In x s.
Proof.
  intros Heq Hin. eapply Heq in Hin.
  unfold FromSet, FromList, Ensembles.In in Hin.
  eapply In_InA in Hin. eapply PS.elements_spec1 in Hin.
  eassumption.
  now eapply PS.E.eq_equiv.
Qed.

Lemma FromSet_complete (S : Ensemble positive) (s : PS.t) x :
  S <--> FromSet s ->
  In x s -> x \in S.
Proof.
  intros Heq Hin.
  eapply Heq. unfold FromSet, FromList, Ensembles.In.
  eapply PS.elements_spec1 in Hin. eapply InA_alt in Hin.
  edestruct Hin as [y [Heq' Hin']]. subst. eassumption.
Qed.

Lemma FromSet_union s1 s2 :
  FromSet (PS.union s1 s2) <--> FromSet s1 :|: FromSet s2.
Proof.
  unfold FromSet, FromList. split; intros x Hin; unfold Ensembles.In in *; simpl in *.
  - eapply In_InA with (eqA := Logic.eq) in Hin; eauto with typeclass_instances.
    eapply PS.elements_spec1 in Hin. eapply PS.union_spec in Hin.
    inv Hin; [ left | right ]; unfold In; simpl.
    + assert (HinA: InA Logic.eq x (PS.elements s1)).
      { eapply PS.elements_spec1. eassumption. }
      eapply InA_alt in HinA. destruct HinA as [y [Heq Hin]]. subst; eauto.
    + assert (HinA: InA Logic.eq x (PS.elements s2)).
      { eapply PS.elements_spec1. eassumption. }
      eapply InA_alt in HinA. destruct HinA as [y [Heq Hin]]. subst; eauto.
  - assert (HinA: InA Logic.eq x (PS.elements (PS.union s1 s2))).
    { eapply PS.elements_spec1. eapply PS.union_spec.
      inv Hin; unfold Ensembles.In in *; simpl in *.
      + eapply In_InA with (eqA := Logic.eq) in H; eauto with typeclass_instances.
        eapply PS.elements_spec1 in H. now left.
      + eapply In_InA with (eqA := Logic.eq) in H; eauto with typeclass_instances.
        eapply PS.elements_spec1 in H. now right. }
    eapply InA_alt in HinA. destruct HinA as [y [Heq Hin']]. subst; eauto.
Qed.

Lemma FromSet_diff s1 s2 :
  FromSet (PS.diff s1 s2) <--> FromSet s1 \\ FromSet s2.
Proof.
  unfold FromSet, FromList. split; intros x Hin; unfold Ensembles.In in *; simpl in *.
  - eapply In_InA with (eqA := Logic.eq) in Hin; eauto with typeclass_instances.
    eapply PS.elements_spec1 in Hin. eapply PS.diff_spec in Hin.
    inv Hin. constructor.
    + assert (HinA: InA Logic.eq x (PS.elements s1)).
      { eapply PS.elements_spec1. eassumption. }
      eapply InA_alt in HinA. destruct HinA as [y [Heq Hin]]. subst; eauto.
    + intros Hin. simpl in Hin. unfold Ensembles.In in Hin.
      eapply In_InA with (eqA := Logic.eq) in Hin; eauto with typeclass_instances.
      eapply PS.elements_spec1 in Hin; eauto.
  - assert (HinA: InA Logic.eq x (PS.elements (PS.diff s1 s2))).
    { eapply PS.elements_spec1. eapply PS.diff_spec.
      inv Hin; unfold Ensembles.In in *; simpl in *. split.
      + eapply In_InA with (eqA := Logic.eq) in H; eauto with typeclass_instances.
        eapply PS.elements_spec1 in H. eassumption.
      + intros Hin. eapply PS.elements_spec1 in Hin.
        eapply InA_alt in Hin. destruct Hin as [y [Heq Hin]].
        subst; eauto. }
    eapply InA_alt in HinA. destruct HinA as [y [Heq Hin']]. subst; eauto.
Qed.

Lemma FromSet_add x s :
  FromSet (PS.add x s) <-->  x |: FromSet s.
Proof.
  unfold FromSet, FromList. split; intros z Hin; unfold Ensembles.In in *; simpl in *.
  - eapply In_InA with (eqA := Logic.eq) in Hin; eauto with typeclass_instances.
    eapply PS.elements_spec1 in Hin. eapply PS.add_spec in Hin.
    inv Hin; [ left | right ]; unfold In; simpl.
    + reflexivity.
    + assert (HinA: InA Logic.eq z (PS.elements s)).
      { eapply PS.elements_spec1. eassumption. }
      eapply InA_alt in HinA. destruct HinA as [y [Heq Hin]]. subst; eauto.
  - assert (HinA: InA Logic.eq z (PS.elements (PS.add x s))).
    { eapply PS.elements_spec1. eapply PS.add_spec.
      inv Hin; unfold Ensembles.In in *; simpl in *.
      + left. inv H. reflexivity.
      + eapply In_InA with (eqA := Logic.eq) in H; eauto with typeclass_instances.
        eapply PS.elements_spec1 in H. now right. }
    eapply InA_alt in HinA. destruct HinA as [y [Heq Hin']]. subst; eauto.
Qed.

Lemma FromSet_union_list s l:
  FromSet (union_list s l) <--> FromSet s :|: FromList l.
Proof.
  revert s; induction l; intros s; simpl.
  - rewrite FromList_nil, Union_Empty_set_neut_r.
    reflexivity.
  - rewrite IHl, FromSet_add, FromList_cons, Union_assoc, (Union_commut (FromSet s) [set a]).
    reflexivity.
Qed.

Lemma FromSet_empty :
  FromSet PS.empty <--> Empty_set _.
Proof.
  split; intros x Hin; now inv Hin.
Qed.

Lemma FromSet_singleton x :
  FromSet (PS.singleton x) <--> [set x].
Proof.
  split; intros z Hin; unfold FromSet, FromList, Ensembles.In in *.
  - eapply In_InA in Hin. eapply PS.elements_spec1 in Hin.
    eapply PS.singleton_spec in Hin. subst. reflexivity.
    now eauto with typeclass_instances.
  - inv Hin. eapply InA_In.  eapply PS.elements_spec1.
    eapply PS.singleton_spec. reflexivity.
Qed.


Lemma FromSet_cardinal_empty s :
  PS.cardinal s = 0 -> FromSet s <--> Empty_set _.
Proof.
  rewrite PS.cardinal_spec. intros Hc.
  split; intros x Hin; try now inv Hin.
  unfold FromSet, Ensembles.In, FromList in Hin.
  eapply In_InA with (eqA := Logic.eq) in Hin;
    eauto with typeclass_instances.
  destruct (PS.elements s); try congruence.
  now inv Hin. now inv Hc.
Qed.

#[global] Instance Decidable_FromSet (s : PS.t) : Decidable (FromSet s).
Proof.
  unfold FromSet.
  eapply Ensembles_util.Decidable_FromList.
Qed.


#[global] Instance Proper_From_set : Proper (PS.Equal ==> Same_set _) FromSet.
Proof.
  constructor.
  - intros z Hin. eapply FromSet_sound in Hin; [| reflexivity ].
    eapply FromSet_complete. reflexivity. eapply H. eassumption.
  - intros z Hin. eapply FromSet_sound in Hin; [| reflexivity ].
    eapply FromSet_complete. reflexivity. eapply H. eassumption.
Qed.

Lemma Same_set_From_set (s1 s2 : PS.t) :
  FromSet s1 <--> FromSet s2 -> PS.Equal s1 s2.
Proof.
  intros Heq z. split.
  - intros Hin. eapply FromSet_complete in Hin; [| reflexivity ].
    eapply FromSet_sound. reflexivity. eapply Heq. eassumption.
  - intros Hin. eapply FromSet_complete in Hin; [| reflexivity ].
    eapply FromSet_sound. reflexivity. eapply Heq. eassumption.
Qed.

(** Coercion from Ensemble to PS.t *)

Class ToMSet (S : Ensemble positive) :=
  {
    mset : PS.t;
    mset_eq : S <--> FromSet mset
  }.

#[global] Instance ToMSet_EmptySet : ToMSet (Empty_set _).
Proof.
  econstructor.
  symmetry. eapply FromSet_empty.
Defined.

#[global] Instance ToMSet_Singleton x : ToMSet [set x].
Proof.
  econstructor.
  symmetry. eapply FromSet_singleton.
Defined.

#[global] Instance ToMSet_Same_set (S1 S2 : Ensemble positive) :
  S1 <--> S2 ->
  ToMSet S1 ->
  ToMSet S2.
Proof.
  intros Heq [mset mset_eq]. rewrite Heq in mset_eq.
  econstructor. eassumption.
Qed.

#[global] Instance ToMSet_image'_Singleton {A} (f : A -> option positive) (x : A) :
  ToMSet (image' f [set x]).
Proof.
  destruct (f x) eqn:Heq.
  econstructor. rewrite image'_Singleton_Some; eauto.
  symmetry. eapply FromSet_singleton.
  econstructor. rewrite image'_Singleton_None; eauto.
  symmetry. eapply FromSet_empty.
Defined.

#[global] Instance ToMSet_Union S1 {H1 : ToMSet S1} S2 {H2 : ToMSet S2} : ToMSet (S1 :|: S2).
Proof.
  destruct H1 as [m1 Heq1]. destruct H2 as [m2 Heq2].
  econstructor. symmetry. rewrite FromSet_union.
  rewrite Heq1, Heq2. reflexivity.
Qed.

#[global] Instance ToMSet_Setminus S1 {H1 : ToMSet S1} S2 {H2 : ToMSet S2} : ToMSet (S1 \\ S2).
Proof.
  destruct H1 as [m1 Heq1]. destruct H2 as [m2 Heq2].
  econstructor. symmetry. rewrite FromSet_diff.
  rewrite Heq1, Heq2. reflexivity.
Qed.

#[global] Instance ToMSet_Intersection (S1 : Ensemble positive) `{ToMSet S1}
         (S2 : Ensemble positive) `{ToMSet S2} : ToMSet (S1 :&: S2).
Proof.
  destruct H as [m1 Hm1]; destruct H0 as [m2 Hm2].
  eexists (PS.inter m1 m2).
  split.
  - intros x H. destruct H as [y Hs1 Hs2].
    eapply FromSet_complete. reflexivity.
    eapply PS.inter_spec. split.
    eapply FromSet_sound. eapply Hm1; eauto. eassumption.
    eapply FromSet_sound. eapply Hm2; eauto. eassumption.
  - intros x H.
    eapply FromSet_sound in H; [| reflexivity ].
    eapply PS.inter_spec in H. inv H. constructor.
    eapply FromSet_complete. eapply Hm1; eauto. eassumption.
    eapply FromSet_complete. eapply Hm2; eauto. eassumption.
Qed.

#[global] Instance ToMSetFromList l : ToMSet (FromList l).
Proof.
  eexists (union_list PS.empty l).
  rewrite FromSet_union_list. rewrite FromSet_empty.
  rewrite Union_Empty_set_neut_l. reflexivity.
Defined.

#[global] Instance Decidable_ToMSet S {HM : ToMSet S} : Decidable S.
Proof.
  constructor. intros x.
  destruct HM as [m Heq].
  destruct (PS.mem x m) eqn:Hin.
  - eapply PS.mem_spec in Hin.
    left. eapply Heq. unfold FromSet, FromList, In.
    eapply InA_In. eapply PS.elements_spec1. eassumption.
  - right. intros Hc.
    eapply Heq in Hc.
    unfold FromSet, FromList, Ensembles.In in Hc.
    eapply In_InA with (eqA := Logic.eq)in Hc;
      eauto with typeclass_instances.
    eapply PS.elements_spec1 in Hc.
    eapply PS.mem_spec in Hc. congruence.
Qed.

Lemma ToMSet_add x S :
  ToMSet (x |: S) ->
  ~ x \in S ->
  ToMSet S.
Proof.
  intros [m Hm] Hnin.
  eapply Build_ToMSet with (mset := PS.remove x m).
  split; intros y Hin.
  - unfold FromSet, FromList, In in *. simpl.
    eapply InA_In. eapply PS.elements_spec1.
    eapply PS.remove_spec. split.
    + unfold FromSet, FromList, In. simpl.
      eapply PS.elements_spec1. eapply In_InA.
      now eauto with typeclass_instances.
      eapply Hm. now right.
    + intros Hc; subst; eauto.
  - unfold FromSet, FromList, Ensembles.In in *. simpl in *.
    eapply In_InA with (eqA := Logic.eq) in Hin; eauto with typeclass_instances.
    eapply PS.elements_spec1 in Hin. eapply PS.remove_spec in Hin.
    inv Hin.
    eapply PS.elements_spec1 in H. eapply InA_In in H.
    eapply Hm in H. inv H; eauto.
    inv H1. exfalso; eauto.
Qed.

Lemma Ensemble_ind (P : Ensemble positive -> Prop) {_ : Proper (Same_set _ ==> iff) P} :
  P (Empty_set _) ->
  (forall x S {_ : ToMSet S}, ~ x \in S -> P S -> P (x |: S)) ->
  (forall S {_ : ToMSet S}, P S).
Proof.
  intros Hbase IH S HS.
  eapply H. eapply HS.
  eapply PS_ind with (S := mset).
  - intros x y Heq. eapply H.
    unfold FromSet. rewrite Heq. reflexivity.
  - rewrite FromSet_empty. eassumption.
  - intros z S1 Hnin HP.
    rewrite FromSet_add. eapply IH; try eassumption.
    econstructor. reflexivity.
    intros Hc. eapply Hnin. unfold FromSet, FromList, Ensembles.In in Hc.
    simpl in Hc. eapply In_InA in Hc. eapply PS.elements_spec1 in Hc.
    eassumption. eauto with typeclass_instances.
Qed.


Definition PS_map f s :=
  PS.fold (fun x s => PS.add (f x) s) s PS.empty.

Definition PS_map_opt f s :=
  PS.fold (fun x s => match f x with
                     | Some y => PS.add y s
                     | None => s
                   end) s PS.empty.

Lemma FromSet_elements m :
  FromSet m <--> FromList (PS.elements m).
Proof.
  split.
  - intros x H.
    eapply FromSet_sound in H; try eassumption; [| reflexivity ].
    unfold In, FromList.
    eapply InA_In. eapply PS.elements_spec1. eassumption.
  - intros x H.
    unfold Ensembles.In, FromList in H.
    eapply In_InA in H. eapply PS.elements_spec1 in H.
    eapply FromSet_complete. reflexivity. eassumption.
    tci.
Qed.

Lemma PS_cardinal_empty_l s :
  FromSet s <--> Empty_set _ ->
  PS.cardinal s = 0.
Proof.
  intros Heq.
  replace 0 with (@List.length elt nil) by reflexivity.
  rewrite !PS.cardinal_spec. eapply Same_set_FromList_length'.
  eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  constructor; eauto.
  rewrite <- !FromSet_elements. rewrite Heq. repeat normalize_sets.
  reflexivity.
Qed.

Lemma PS_cardinal_singleton s x :
  FromSet s <--> [set x] ->
  PS.cardinal s = 1.
Proof.
  intros Heq.
  replace 1 with (List.length (cons x nil)) by reflexivity.
  rewrite !PS.cardinal_spec. eapply Same_set_FromList_length'.
  eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  constructor; eauto. now constructor.
  rewrite <- !FromSet_elements. rewrite Heq. repeat normalize_sets.
  reflexivity.
Qed.

Lemma PS_fold_left_map s l b :
  image b (FromList l) :|: FromSet s <-->
        FromSet
        (fold_left (fun (a : PS.t) (e : PS.elt) => PS.add (b e) a) l s).
Proof with (now eauto with Ensembles_DB).
  revert s; induction l; intros s; eauto.
  - rewrite FromList_nil, image_Empty_set...
  - rewrite FromList_cons. simpl.
    rewrite image_Union, (Union_commut (image _ _ )), <- Union_assoc.
    rewrite image_Singleton. rewrite <- FromSet_add.
    now apply IHl.
Qed.

Lemma PS_fold_left_map_opt s l (b : positive -> option positive) :
  image' b (FromList l) :|: FromSet s <-->
         FromSet
         (fold_left (fun s x  => match b x with
                                | Some y => PS.add y s
                                | None => s
                              end)  l s).
Proof with (now eauto with Ensembles_DB).
  revert s; induction l; intros s; eauto.
  - rewrite FromList_nil, image'_Empty_set...
  - rewrite FromList_cons. simpl.
    rewrite image'_Union, (Union_commut (image' _ _ )), <- Union_assoc.
    destruct (b a) eqn:Hbs.
    + rewrite image'_Singleton_Some; eauto.
      rewrite <- FromSet_add.
      now apply IHl.
    + rewrite image'_Singleton_None; eauto.
      rewrite Union_Empty_set_neut_l.
      eapply IHl.
Qed.


#[global] Instance ImageToMSet b S `{_: ToMSet S} : ToMSet (image b S).
Proof.
  destruct H as [m Hm].
  exists (PS_map b m).  rewrite Hm. unfold PS_map.
  rewrite FromSet_elements.
  rewrite PS.fold_spec.
  rewrite FromSet_elements in Hm.
  generalize (PS.elements m) Hm. clear Hm.
  intros l Heq.
  rewrite <- PS_fold_left_map. rewrite FromSet_empty.
  now eauto with Ensembles_DB.
Qed.

#[global] Instance Image'ToMSet b S `{_: ToMSet S} : ToMSet (image' b S).
Proof.
  destruct H as [m Hm].
  exists (PS_map_opt b m).  rewrite Hm. unfold PS_map_opt.
  rewrite FromSet_elements.
  rewrite PS.fold_spec.
  rewrite FromSet_elements in Hm.
  generalize (PS.elements m) Hm. clear Hm.
  intros l Heq.
  rewrite <- PS_fold_left_map_opt. rewrite FromSet_empty.
  now eauto with Ensembles_DB.
Qed.


Lemma PS_elements_subset S1 {HS1 : ToMSet S1} S2 {HS2 : ToMSet S2} :
  S1 \subset S2 ->
  (PS.cardinal (@mset S1 _)) <= (PS.cardinal (@mset S2 _)).
Proof.
  rewrite !PS.cardinal_spec. intros Hin.
  eapply Same_set_FromList_length.
  eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  rewrite <- !FromSet_elements. unfold mset.
  destruct HS1 as [m1 HS1].
  destruct HS2 as [m2 HS2].
  rewrite <- HS1, <- HS2. eassumption.
Qed.

Definition disjoint (s1 s2 : PS.t) : Prop :=
  PS.Equal (PS.inter s1 s2) PS.empty.

Lemma disjoint_spec (s1 s2 : PS.t) x :
  disjoint s1 s2 ->
  PS.In x s1->
  ~ PS.In x s2.
Proof.
  intros Hd Hin1 Hin2.
  assert (Hin3 : PS.In x (PS.inter s1 s2)).
  { eapply PS.inter_spec; eauto. }
  unfold disjoint in Hd. rewrite Hd in Hin3.
  inv Hin3.
Qed.

Lemma disjoint_spec' (s1 s2 : PS.t) x :
  disjoint s1 s2 ->
  PS.In x s2 ->
  ~ PS.In x s1.
Proof.
  intros Hd Hin1 Hin2.
  assert (Hin3 : PS.In x (PS.inter s1 s2)).
  { eapply PS.inter_spec; eauto. }
  unfold disjoint in Hd. rewrite Hd in Hin3.
  inv Hin3.
Qed.

Lemma FromSet_intersection (s1 s2 : PS.t) :
  FromSet (PS.inter s1 s2) <--> FromSet s1 :&: FromSet s2.
Proof.
  split; intros x Hin.
  eapply FromSet_sound in Hin; [| reflexivity ].
  eapply PS.inter_spec in Hin. destruct Hin as [Hin1 Hin2].
  constructor; (eapply FromSet_complete; [ reflexivity | eassumption ]).
  inv Hin.
  eapply FromSet_complete. reflexivity.
  eapply PS.inter_spec.
  split; (eapply FromSet_sound; [ reflexivity | eassumption ]).
Qed.

Lemma FromSet_disjoint (s1 s2 : PS.t) :
  disjoint s1 s2 <-> Disjoint _ (FromSet s1) (FromSet s2).
Proof.
  split; intros Hd.
  - constructor. intros x Hin.
    eapply FromSet_intersection in Hin.
    unfold disjoint in Hd. rewrite Hd in Hin.
    eapply FromSet_empty in Hin. inv Hin.
  - inv Hd. unfold disjoint. intros y.
    specialize (H y). split; intros Hin; [| now inv Hin ].
    exfalso. eapply H.
    eapply FromSet_intersection.
    eapply FromSet_complete; [| eassumption ].
    reflexivity.
Qed.

Lemma PS_union_elements s1 s2 :
  disjoint s1 s2 ->
  Permutation (PS.elements s1 ++ PS.elements s2) (PS.elements (PS.union s1 s2)).
Proof.
  intros Hnin.
  eapply NoDup_Permutation.
  - eapply NoDup_app.
    eapply NoDupA_NoDup. now eapply PS.elements_spec2w.
    eapply NoDupA_NoDup. now eapply PS.elements_spec2w.
    eapply FromSet_disjoint. eassumption.
  - eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  - intros y. split.
    + intros Hin.
      eapply InA_In.
      eapply PS.elements_spec1. eapply PS.union_spec.
      eapply Coqlib.in_app in Hin.
      inv Hin.
      * left. eapply PS.elements_spec1.
        eapply In_InA. eauto with typeclass_instances.
        eassumption.
      * right. eapply PS.elements_spec1.
        eapply In_InA. eauto with typeclass_instances.
        eassumption.
    + intros HIn.
      eapply In_InA in HIn.
      eapply PS.elements_spec1 in HIn.
      eapply PS.union_spec in HIn.
      eapply Coqlib.in_app.
      inv HIn.
      * left. eapply InA_In. eapply PS.elements_spec1.
        eassumption.
      * right. eapply InA_In. eapply PS.elements_spec1.
        eassumption.
      * eauto with typeclass_instances.
Qed.

Lemma PS_cardinal_union s1 s2 :
  disjoint s1 s2 ->
  PS.cardinal s1 + PS.cardinal s2 = PS.cardinal (PS.union s1 s2).
Proof.
  intros Hd.
  rewrite !PS.cardinal_spec.
  erewrite (@Permutation_length _ (PS.elements (PS.union s1 s2))).
  rewrite <- length_app. reflexivity.
  symmetry. eapply PS_union_elements. eassumption.
Qed.



(** Existence of function inverse -- requires [ToMSet] *)


Lemma inverse_exists S {Hs : ToMSet S} (b : positive -> positive) :
  injective_subdomain S b ->
  exists b', injective_subdomain (image b S) b' /\
        inverse_subdomain S b b'.
Proof.
  pose (P := fun S => forall (_ : ToMSet S),
                 injective_subdomain S b ->
                 exists b', injective_subdomain (image b S) b' /\
                       inverse_subdomain S b b').
  assert (Hs' := Hs). revert Hs.
  eapply Ensemble_ind with (P := P).
  - intros S1 S2 Heq. unfold P; split.
    intros Hs1 Hinj. setoid_rewrite <- Heq.
    eapply Hs1. eapply ToMSet_Same_set. symmetry. eassumption.
    eassumption.
    intros Hs1 Hinj. setoid_rewrite Heq.
    eapply Hs1. eapply ToMSet_Same_set. eassumption.
    eassumption.
  - unfold P. intros _.
    intros _. eexists id.
    split.

    rewrite image_Empty_set. clear. now firstorder.

    split.
    rewrite image_Empty_set. clear. now firstorder.
    clear; now firstorder.

  - intros x S0 Hs0 Hnin IH Hs Hinj. edestruct IH as [b' [Hinj' [Hfeq1 Hfeq2]]].
    eassumption. eapply injective_subdomain_antimon. eassumption. now eauto with Ensembles_DB.

    eexists (b' {(b x) ~> x}). split.

    + rewrite image_Union, image_Singleton.
      eapply injective_subdomain_extend. eassumption.
      intros [y [Hc Heqcy]]; subst. inv Hc.
      destruct H as [z [Hc Heqcz]]. subst.
      eapply H0.

      replace (b' (b z)) with z. reflexivity.

      replace (b' (b z)) with ((b' ∘ b) z) by reflexivity.
      rewrite Hfeq2. reflexivity. eassumption.
    + assert (Hfeq : f_eq id (id { b x ~> b x } )).
      { clear. intros y.
        destruct (peq y (b x)).
        - subst. rewrite extend_gss. reflexivity.
        - rewrite extend_gso; eauto. }

      assert (Hfeq' : f_eq id (id { x ~> x } )).
      { clear. intros y.
        destruct (peq y x).
        - subst. rewrite extend_gss. reflexivity.
        - rewrite extend_gso; eauto. }
      split.
      * rewrite compose_extend.
        rewrite Hfeq.
        rewrite image_Union, image_Singleton.
        eapply f_eq_subdomain_extend. eassumption.
      * eapply transitivity.
        eapply compose_extend_l. eassumption. now left.
        rewrite Hfeq'.
        eapply f_eq_subdomain_extend. eassumption.
  - eassumption.
Qed.

Lemma PS_add_elements_in S x :
  PS.In x S ->
  Permutation (PS.elements S) (PS.elements (PS.add x S)).
Proof.
  intros Hnin.
  eapply NoDup_Permutation.
  - eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  - eapply NoDupA_NoDup. eapply PS.elements_spec2w.
  - intros y. split.
    + intros Hin.
      assert (HinA : InA Logic.eq y (PS.elements (PS.add x S))).
      { eapply PS.elements_spec1. eapply PS.add_spec. right.
        eapply PS.elements_spec1. eapply In_InA; tci. }
      eapply InA_In; eauto.
    + intros Hin. eapply In_InA in Hin; tci.

      eapply PS.elements_spec1 in Hin.
      eapply PS.add_spec in Hin. inv Hin.
      eapply InA_In.
      eapply PS.elements_spec1. eassumption.
      eapply InA_In.
      eapply PS.elements_spec1. eassumption.
Qed.

Lemma PS_cardinal_add_in x s:
  PS.In x s ->
  PS.cardinal (PS.add x s) = PS.cardinal s.
Proof.
  intros Hnin. rewrite !PS.cardinal_spec.
  erewrite (@Permutation_length _ (PS.elements (PS.add x s)));
    [| symmetry; now apply PS_add_elements_in ].
  reflexivity.
Qed.


Lemma PS_union_list f l s1 s2 :
  PS.cardinal s1 <= PS.cardinal s2 ->
  (forall x, PS.In x s2 -> PS.In (f x) s1) ->
  PS.cardinal (union_list s1 (map f l)) <= PS.cardinal (union_list s2 l).
Proof.
  revert s1 s2. induction l; intros s1 s2 Hleq Hin.
  - eassumption.
  - simpl. eapply IHl.
    destruct (PS.mem a s2) eqn:Heq.
    + eapply mem_spec in Heq.
      rewrite PS_cardinal_add_in with (x := a); eauto.
      eapply Hin in Heq.
      rewrite PS_cardinal_add_in with (x := f a); eauto.
    + rewrite <- PS_cardinal_add with (x := a); eauto.
      destruct (PS.mem (f a) s1) eqn:Heq'.
      eapply mem_spec in Heq'. rewrite PS_cardinal_add_in with (x := f a); eauto.
      rewrite <- PS_cardinal_add with (x := f a); eauto.
      lia.
      intros Hc. eapply mem_spec in Hc. congruence.
      intros Hc. eapply mem_spec in Hc. congruence.
    + intros x Hina. eapply add_spec in Hina. inv Hina.

      eapply add_spec. now left.

      eapply Hin in H.
      eapply add_spec. now right.
Qed.

Lemma PS_union_list_corr f l  :
  PS.cardinal (union_list PS.empty (map f l)) <= PS.cardinal (union_list PS.empty l).
Proof.
  eapply PS_union_list.
  reflexivity.

  intros x Hin. inv Hin.
Qed.

Lemma PS_cardinal_map f l :
  PS.cardinal (@mset (FromList (map f l)) _) <= PS.cardinal (@mset (FromList l) _).
Proof.
  unfold mset. unfold ToMSetFromList. simpl.
  eapply PS_union_list_corr.
Qed.

Lemma PS_union_list_eq f l s1 s2 :
  injective_subdomain (FromList l :|: FromSet s2) f ->
  PS.cardinal s1 = PS.cardinal s2 ->
  (FromSet s1 <--> image f (FromSet s2)) ->
  PS.cardinal (union_list s1 (map f l)) = PS.cardinal (union_list s2 l).
Proof.
  revert s1 s2. induction l; intros s1 s2 Hinj Heq Hin.
  - eassumption.
  - simpl. eapply IHl.
    + eapply injective_subdomain_antimon. eassumption. normalize_sets; sets.
      rewrite FromSet_add. sets.
    + destruct (PS.mem a s2) eqn:Heq'.
      * eapply mem_spec in Heq'.
        rewrite PS_cardinal_add_in with (x := a); eauto.

        eapply (FromSet_complete (FromSet s2) s2 a) in Heq'; [| reflexivity ].
        eapply In_image in Heq'. eapply Hin in Heq'.
        eapply FromSet_sound in Heq'; [| reflexivity ].
        rewrite PS_cardinal_add_in with (x := f a); eauto.
      * rewrite <- PS_cardinal_add with (x := a); eauto.
        destruct (PS.mem (f a) s1) eqn:Heq''.
        { exfalso. eapply mem_spec in Heq''.
          eapply FromSet_complete in Heq''; [| symmetry; eassumption ].
          edestruct Heq'' as [z' [Hin1 Heq2]].
          assert (Heq1 : z' = a).
          { eapply Hinj. right. eassumption. left. normalize_sets; sets.
            eassumption. }
          subst. eapply FromSet_sound in Hin1; [| reflexivity ].
          eapply mem_spec in Hin1. congruence. }
        rewrite <- PS_cardinal_add with (x := f a); eauto.
        intros Hc. eapply mem_spec in Hc. congruence.
        intros Hc. eapply mem_spec in Hc. congruence.
    + rewrite ! FromSet_add. rewrite image_Union, image_Singleton, Hin.
      reflexivity.
Qed.

Lemma PS_union_list_eq_corr f l  :
  injective_subdomain (FromList l) f ->
  PS.cardinal (union_list PS.empty (map f l)) = PS.cardinal (union_list PS.empty l).
Proof.
  intros Hinj.
  eapply PS_union_list_eq.
  rewrite FromSet_empty, Union_Empty_set_neut_r. eassumption.
  reflexivity. rewrite FromSet_empty, image_Empty_set. reflexivity.
Qed.

Lemma PS_cardinal_map_eq f l :
  injective_subdomain (FromList l) f ->
  PS.cardinal (@mset (FromList (map f l)) _) = PS.cardinal (@mset (FromList l) _).
Proof.
  unfold mset. unfold ToMSetFromList. simpl.
  eapply PS_union_list_eq_corr.
Qed.

Lemma FromList_length_cardinal l S {Hs : ToMSet S} :
  FromList l \subset S ->
  NoDup l ->
  length l <= PS.cardinal mset.
Proof.
  intros Hyp1 Hyp2. rewrite (@mset_eq S) in Hyp1.
  rewrite FromSet_elements in Hyp1. rewrite PS.cardinal_spec.
  eapply Same_set_FromList_length; eauto.
Qed.

Lemma FromList_length_cardinal' l m :
  FromList l \subset (FromSet m) ->
  NoDup l ->
  length l <= PS.cardinal m.
Proof.
  intros Hyp1 Hyp2.
  rewrite FromSet_elements in Hyp1. rewrite PS.cardinal_spec.
  eapply Same_set_FromList_length; eauto.
Qed.
