(** * Maps indexed by primitive integers

    The heap of a marshalled value, numbered by primitive integers (63 bits): a binary
    trie, in which the key [0] is at the root and the keys [2j+1] and [2j+2] are the key
    [j] of the left and right subtrees (as in Braun trees), so that the consecutive keys
    of a heap make a balanced tree. The primitive operations used ([=?], [land], [lsr],
    [-]) are machine instructions once compiled by CertiRocq. *)

From Stdlib Require Import ZArith Lia Uint63.

Local Open Scope uint63_scope.

Inductive tree (A : Type) : Type :=
| Leaf : tree A
| Node : tree A -> option A -> tree A -> tree A.
Arguments Leaf {A}.
Arguments Node {A}.

Section Ops.
  Context {A : Type}.

  (** The key of the subtree in which a non-zero key [i] is *)
  Definition child (i : int) : int := (i - 1) >> 1.
  Definition goes_left (i : int) : bool := (i land 1) =? 1.

  Fixpoint get (t : tree A) (i : int) : option A :=
    match t with
    | Leaf => None
    | Node l v r =>
      if i =? 0 then v
      else if goes_left i then get l (child i) else get r (child i)
    end.

  (** Each level halves the key: 64 levels suffice for the keys of 63 bits. *)
  Fixpoint set_aux (fuel : nat) (t : tree A) (i : int) (x : A) : tree A :=
    match fuel with
    | O => t
    | S fuel =>
      match t with
      | Leaf =>
        if i =? 0 then Node Leaf (Some x) Leaf
        else if goes_left i then Node (set_aux fuel Leaf (child i) x) None Leaf
        else Node Leaf None (set_aux fuel Leaf (child i) x)
      | Node l v r =>
        if i =? 0 then Node l (Some x) r
        else if goes_left i then Node (set_aux fuel l (child i) x) v r
        else Node l v (set_aux fuel r (child i) x)
      end
    end.

  Definition set (t : tree A) (i : int) (x : A) : tree A := set_aux 64 t i x.

End Ops.

(** ** Specification *)

Lemma to_Z_child i : to_Z i <> 0%Z -> to_Z (child i) = ((to_Z i - 1) / 2)%Z.
Proof.
  intros H. unfold child. rewrite lsr_spec, sub_spec.
  change (to_Z 1) with 1%Z. change (to_Z 1) with 1%Z.
  pose proof (to_Z_bounded i). rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma goes_left_spec i : goes_left i = Z.odd (to_Z i).
Proof.
  unfold goes_left. destruct (eqbP (i land 1) 1) as [E|E];
    rewrite land_spec' in E; change (to_Z 1) with (Z.ones 1) in E;
    rewrite Z.land_ones in E by lia; change (Z.ones 1) with 1%Z in E;
    rewrite Zmod_odd in E; destruct (Z.odd (to_Z i)); simpl in *; congruence.
Qed.

Lemma eqb_Z a b : (a =? b) = Z.eqb (to_Z a) (to_Z b).
Proof. destruct (eqbP a b); symmetry; [apply Z.eqb_eq|apply Z.eqb_neq]; assumption. Qed.

Lemma eqb0_spec i : (i =? 0) = Z.eqb (to_Z i) 0.
Proof.
  destruct (eqbP i 0) as [E|E]; change (to_Z 0) with 0%Z in E;
    symmetry; [apply Z.eqb_eq|apply Z.eqb_neq]; assumption.
Qed.

(** Two keys that go the same way and have the same child key are equal. *)
Lemma child_inj i j :
  to_Z i <> 0%Z -> to_Z j <> 0%Z -> goes_left i = goes_left j ->
  child i = child j -> i = j.
Proof.
  intros Hi Hj Hl Hc. apply to_Z_inj.
  rewrite !goes_left_spec in Hl. apply (f_equal to_Z) in Hc.
  rewrite !to_Z_child in Hc by assumption.
  assert (Ha : ((to_Z i - 1) mod 2 = (to_Z j - 1) mod 2)%Z).
  { rewrite !Zmod_odd, !Z.odd_sub, Hl. reflexivity. }
  pose proof (Z.div_mod (to_Z i - 1) 2 ltac:(lia)).
  pose proof (Z.div_mod (to_Z j - 1) 2 ltac:(lia)). lia.
Qed.

Lemma neq_goes_left i j : goes_left i <> goes_left j -> Z.eqb (to_Z i) (to_Z j) = false.
Proof. intros H. apply Z.eqb_neq. intros E. apply to_Z_inj in E. subst. contradiction. Qed.

Section Spec.
  Context {A : Type}.

  Lemma gempty i : get (@Leaf A) i = None.
  Proof. reflexivity. Qed.

  Lemma child_bound i n : to_Z i <> 0%Z -> (to_Z i + 1 < 2 ^ Z.of_nat (S n))%Z ->
    (to_Z (child i) + 1 < 2 ^ Z.of_nat n)%Z.
  Proof.
    intros H Hb. rewrite to_Z_child by assumption. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hb by lia.
    pose proof (to_Z_bounded i).
    assert ((to_Z i - 1) / 2 < 2 ^ Z.of_nat n - 1)%Z; [apply Z.div_lt_upper_bound|]; lia.
  Qed.

  Definition dest (t : tree A) : tree A * option A * tree A :=
    match t with Leaf => (Leaf, None, Leaf) | Node l v r => (l, v, r) end.

  Lemma get_dest t j :
    get t j = let '(l, v, r) := dest t in
              if j =? 0 then v else if goes_left j then get l (child j) else get r (child j).
  Proof. destruct t; simpl; [destruct (j =? 0), (goes_left j)|]; reflexivity. Qed.

  Lemma set_aux_S n t i x :
    set_aux (S n) t i x =
    let '(l, v, r) := dest t in
    if i =? 0 then Node l (Some x) r
    else if goes_left i then Node (set_aux n l (child i) x) v r
    else Node l v (set_aux n r (child i) x).
  Proof. destruct t; reflexivity. Qed.

  Lemma get_set_aux n (t : tree A) i x j :
    (to_Z i + 1 < 2 ^ Z.of_nat n)%Z ->
    get (set_aux n t i x) j = if i =? j then Some x else get t j.
  Proof.
    revert t i j. induction n as [|n IH]; intros t i j Hb.
    { pose proof (to_Z_bounded i). simpl in Hb. lia. }
    rewrite set_aux_S, (get_dest t j). destruct (dest t) as [[l v] r].
    rewrite !eqb_Z. change (to_Z 0) with 0%Z.
    destruct (Z.eqb_spec (to_Z i) 0) as [Ei|Ei].
    - cbn [get]. rewrite eqb_Z. change (to_Z 0) with 0%Z. rewrite Ei.
      destruct (Z.eqb_spec (to_Z j) 0); destruct (Z.eqb_spec 0 (to_Z j));
        try reflexivity; lia.
    - destruct (goes_left i) eqn:Gi; cbn [get]; rewrite eqb_Z; change (to_Z 0) with 0%Z;
        (destruct (Z.eqb_spec (to_Z j) 0) as [Ej|Ej];
         [rewrite (proj2 (Z.eqb_neq (to_Z i) (to_Z j))) by lia; reflexivity|]);
        destruct (goes_left j) eqn:Gj;
        try (rewrite (neq_goes_left i j) by congruence; reflexivity);
        (rewrite IH by (apply child_bound; assumption); rewrite eqb_Z;
         destruct (Z.eqb_spec (to_Z (child i)) (to_Z (child j))) as [C|C];
         [apply to_Z_inj in C;
          pose proof (child_inj i j Ei Ej (eq_trans Gi (eq_sym Gj)) C); subst j;
          rewrite Z.eqb_refl; reflexivity
         |destruct (Z.eqb_spec (to_Z i) (to_Z j)) as [E|E]; [|reflexivity];
          apply to_Z_inj in E; subst j; contradiction]).
  Qed.

  Lemma gss (t : tree A) i x : get (set t i x) i = Some x.
  Proof.
    unfold set. rewrite get_set_aux, eqb_refl; [reflexivity|].
    pose proof (to_Z_bounded i). change (2 ^ Z.of_nat 64)%Z with (2 * wB)%Z. lia.
  Qed.

  Lemma gso (t : tree A) i j x : i <> j -> get (set t i x) j = get t j.
  Proof.
    intros H. unfold set. rewrite get_set_aux.
    - destruct (eqbP i j) as [E|]; [apply to_Z_inj in E; contradiction|reflexivity].
    - pose proof (to_Z_bounded i). change (2 ^ Z.of_nat 64)%Z with (2 * wB)%Z. lia.
  Qed.

  Lemma gsspec (t : tree A) i j x :
    get (set t i x) j = if i =? j then Some x else get t j.
  Proof.
    destruct (eqbP i j) as [E|E].
    - apply to_Z_inj in E; subst; apply gss.
    - apply gso. intros ->. apply E; reflexivity.
  Qed.
End Spec.
