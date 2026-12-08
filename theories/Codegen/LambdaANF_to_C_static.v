(* Facts about the functions of [LambdaANF_to_C] that do not involve execution: lists of
   variables, the layout of the roots, the layout of a switch, and the analyses. *)

From Stdlib Require Import ZArith.ZArith Lists.List SetoidList Bool.Bool micromega.Lia
     Sorting.Permutation.
From compcert Require Import lib.Coqlib lib.Maps lib.Integers common.AST
     cfrontend.Ctypes cfrontend.Clight.
From CertiRocq.Common Require Import compM Pipeline_utils.
From CertiRocq.LambdaANF Require Import Ensembles_util set_util List_util term term_util
     identifiers.
From CertiRocq.Codegen Require Import LambdaANF_to_C.

Import ListNotations.

(** * Lists of variables *)

Lemma in_list_In x l : in_list x l = true <-> In x l.
Proof.
  unfold in_list. rewrite existsb_exists. split.
  - intros (y & Hy & Heq). apply Pos.eqb_eq in Heq. subst. auto.
  - intros H. exists x. split; auto. apply Pos.eqb_refl.
Qed.

Lemma in_list_not_In x l : in_list x l = false <-> ~ In x l.
Proof.
  rewrite <- in_list_In. destruct (in_list x l); split; congruence.
Qed.

Lemma index_of_nth x : forall l j, index_of x l = Some j -> nth_error l j = Some x.
Proof.
  induction l as [| y l IH]; simpl; intros j H; [discriminate |].
  destruct (Pos.eqb x y) eqn:Heq.
  - inv H. apply Pos.eqb_eq in Heq. subst. reflexivity.
  - destruct (index_of x l) as [j' |]; simpl in H; inv H. simpl. auto.
Qed.

Lemma index_of_In x : forall l, In x l -> exists j, index_of x l = Some j.
Proof.
  induction l as [| y l IH]; simpl; intros H; [contradiction |].
  destruct (Pos.eqb x y) eqn:Heq; eauto.
  destruct H as [-> | H]; [rewrite Pos.eqb_refl in Heq; discriminate |].
  destruct (IH H) as [j Hj]. rewrite Hj. simpl. eauto.
Qed.

Lemma nth_error_NoDup {A} (l : list A) i j x :
  NoDup l -> nth_error l i = Some x -> nth_error l j = Some x -> i = j.
Proof.
  intros Hnd Hi Hj. rewrite NoDup_nth_error in Hnd. apply Hnd; [| congruence].
  apply nth_error_Some. congruence.
Qed.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) : forall k l1 l2,
    Forall2 R l1 l2 -> Forall2 R (firstn k l1) (firstn k l2).
Proof.
  induction k as [| k IH]; intros l1 l2 H; [constructor |].
  destruct H; simpl; constructor; auto.
Qed.

Lemma Forall2_skipn {A B} (R : A -> B -> Prop) : forall k l1 l2,
    Forall2 R l1 l2 -> Forall2 R (skipn k l1) (skipn k l2).
Proof.
  induction k as [| k IH]; intros l1 l2 H; [exact H |].
  destruct H as [| x y l1 l2 Hxy Hl]; simpl; [constructor | apply IH; exact Hl].
Qed.

Lemma Forall_firstn {A} (P : A -> Prop) : forall k l, Forall P l -> Forall P (firstn k l).
Proof.
  induction k as [| k IH]; intros l H; [constructor |].
  destruct H; simpl; constructor; auto.
Qed.

Lemma Forall_skipn {A} (P : A -> Prop) : forall k l, Forall P l -> Forall P (skipn k l).
Proof.
  induction k as [| k IH]; intros l H; [exact H |].
  destruct H as [| x l Hx Hl]; simpl; [constructor | apply IH; exact Hl].
Qed.

Lemma NoDup_norepet {A} (l : list A) : NoDup l -> list_norepet l.
Proof. induction 1; constructor; auto. Qed.

Lemma skipn_In {A} (x : A) k l : In x (skipn k l) -> In x l.
Proof.
  intros H. rewrite <- (firstn_skipn k l). apply in_or_app. now right.
Qed.

Lemma NoDup_firstn_skipn {A} (x : A) : forall k l,
    NoDup l -> In x (firstn k l) -> In x (skipn k l) -> False.
Proof.
  induction k as [| k IH]; intros l Hnd H1 H2; [contradiction |].
  destruct l as [| a l]; [contradiction |]. inversion Hnd as [| ? ? Ha Hnd']; subst.
  simpl in H1, H2. destruct H1 as [-> | H1].
  - apply Ha. eapply skipn_In. exact H2.
  - eapply IH; eauto.
Qed.

Lemma firstn_In {A} (x : A) : forall k l, In x (firstn k l) -> In x l.
Proof.
  induction k; intros l H; [contradiction |].
  destruct l; simpl in *; [contradiction |]. destruct H; auto.
Qed.

Lemma NoDup_firstn {A} : forall k (l : list A), NoDup l -> NoDup (firstn k l).
Proof.
  induction k; intros l H; [constructor |].
  destruct l; simpl; [constructor |]. inv H. constructor; auto.
  intros Hin. apply firstn_In in Hin. contradiction.
Qed.

Lemma filter_length_le {A} (f : A -> bool) l : (length (List.filter f l) <= length l)%nat.
Proof. induction l; simpl; [lia | destruct (f a); simpl; lia]. Qed.

Lemma filter_partition_length {A} (f : A -> bool) l :
  (length (List.filter f l) + length (List.filter (fun x => negb (f x)) l) = length l)%nat.
Proof. induction l; simpl; [lia | destruct (f a); simpl; lia]. Qed.

(* Two lists without duplicates and with the same elements have the same length *)
Lemma NoDup_same_length {A} (l1 l2 : list A) :
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 <-> In x l2) -> length l1 = length l2.
Proof.
  intros H1 H2 H. apply Permutation_length. apply NoDup_Permutation; auto.
Qed.

(* A list of witnesses for the elements of [l] *)
Lemma list_choice {A B} : forall (l : list A) (R : nat -> A -> B -> Prop),
    (forall j a, nth_error l j = Some a -> exists b, R j a b) ->
    exists l', length l' = length l /\
               forall j a b, nth_error l j = Some a -> nth_error l' j = Some b -> R j a b.
Proof.
  induction l as [| a l IH]; intros R H.
  - exists []. split; auto. intros j a b Hj. destruct j; discriminate.
  - destruct (H 0%nat a eq_refl) as [b Hb].
    destruct (IH (fun j => R (S j))) as (l' & Hlen & Hl').
    { intros j a' Hj. apply (H (S j)). exact Hj. }
    exists (b :: l'). split; [simpl; congruence |].
    intros j a' b' Hj Hj'. destruct j; simpl in *.
    + inv Hj. inv Hj'. auto.
    + eauto.
Qed.

(** * The layout of the roots *)

Section Place.

  Context (live : var -> bool).

  (* The variables of the first [k] positions of [old] that stay in place *)
  Definition kept (k : nat) (old : list var) : list var := List.filter live (firstn k old).

  Lemma kept_length k old : (length (kept k old) <= k)%nat.
  Proof.
    unfold kept. etransitivity; [apply filter_length_le |]. apply firstn_le_length.
  Qed.

  Lemma place_length : forall k old new,
      (k - length (kept k old) <= length new)%nat ->
      length (place k old new live) = k.
  Proof.
    induction k as [| k IH]; intros old new H; [reflexivity |].
    destruct old as [| x old]; simpl in *.
    - destruct new as [| y new]; simpl in *; [lia |]. f_equal. apply IH.
      unfold kept. rewrite firstn_nil. simpl. lia.
    - unfold kept in H. simpl in H. destruct (live x) eqn:Hx; simpl in *.
      + f_equal. apply IH. unfold kept. lia.
      + pose proof (kept_length k old). unfold kept in *.
        destruct new as [| y new]; simpl in *; [lia |]. f_equal. apply IH. unfold kept. lia.
  Qed.

  (* A live variable in the first [k] positions keeps its position *)
  Lemma place_kept : forall k old new p x,
      (k - length (kept k old) <= length new)%nat ->
      nth_error old p = Some x -> (p < k)%nat -> live x = true ->
      nth_error (place k old new live) p = Some x.
  Proof.
    induction k as [| k IH]; intros old new p x H Hp Hlt Hx; [lia |].
    destruct old as [| y old]; [destruct p; discriminate |].
    unfold kept in H. simpl in *. destruct (live y) eqn:Hy; simpl in H.
    - destruct p as [| p]; simpl in *; [congruence |].
      apply IH; auto; try (unfold kept in *; lia).
    - pose proof (kept_length k old). unfold kept in *.
      destruct new as [| z new]; simpl in H; [lia |].
      destruct p as [| p]; simpl in *; [congruence |].
      apply IH; auto; try (unfold kept in *; lia).
  Qed.

  Lemma place_In : forall k old new x,
      In x (place k old new live) -> In x (kept k old) \/ In x new.
  Proof.
    induction k as [| k IH]; intros old new x H; [contradiction |].
    destruct old as [| y old]; simpl in *.
    - destruct new as [| z new]; [contradiction |]. destruct H as [-> | H]; [right; now left |].
      destruct (IH _ _ _ H) as [Hk | Hn]; [| right; now right].
      unfold kept in Hk. rewrite firstn_nil in Hk. contradiction.
    - unfold kept. simpl. destruct (live y) eqn:Hy.
      + destruct H as [-> | H]; [left; now left |].
        destruct (IH _ _ _ H); [left; now right | now right].
      + destruct new as [| z new]; [contradiction |]. destruct H as [-> | H]; [right; now left |].
        destruct (IH _ _ _ H); [now left | right; now right].
  Qed.

  (* All of [new] is placed when it fills the free positions exactly *)
  Lemma place_new : forall k old new x,
      (length new <= k - length (kept k old))%nat ->
      In x new -> In x (place k old new live).
  Proof.
    induction k as [| k IH]; intros old new x H Hin.
    - destruct new; [contradiction | simpl in H; lia].
    - destruct old as [| y old]; simpl in *.
      + destruct new as [| z new]; [contradiction |]. destruct Hin as [-> | Hin]; [now left |].
        right. apply IH; auto. unfold kept in *. rewrite firstn_nil in *. simpl in *. lia.
      + unfold kept in H. simpl in H. destruct (live y) eqn:Hy; simpl in H.
        * right. apply IH; auto.
        * destruct new as [| z new]; [contradiction |].
          destruct Hin as [-> | Hin]; [now left |]. right. apply IH; auto. simpl in H.
          unfold kept. lia.
  Qed.

  Lemma place_NoDup : forall k old new,
      NoDup old -> NoDup new ->
      (forall x, In x new -> ~ In x (kept k old)) ->
      NoDup (place k old new live).
  Proof.
    induction k as [| k IH]; intros old new Ho Hn Hd; [constructor |].
    destruct old as [| y old]; simpl.
    - destruct new as [| z new]; [constructor |]. inv Hn. constructor.
      + intros Hin. apply place_In in Hin. destruct Hin as [Hin | Hin]; auto.
        unfold kept in Hin. rewrite firstn_nil in Hin. contradiction.
      + apply IH; auto. intros x _ Hin.
        unfold kept in Hin. rewrite firstn_nil in Hin. contradiction.
    - inv Ho. unfold kept in Hd. simpl in Hd. destruct (live y) eqn:Hy.
      + constructor.
        * intros Hin. apply place_In in Hin. destruct Hin as [Hin | Hin].
          -- unfold kept in Hin. apply filter_In in Hin. destruct Hin as [Hin _].
             apply firstn_In in Hin. contradiction.
          -- apply (Hd y Hin). now left.
        * apply IH; auto. intros x Hx Hin. apply (Hd x Hx). now right.
      + destruct new as [| z new]; [constructor |]. inv Hn. constructor.
        * intros Hin. apply place_In in Hin. destruct Hin as [Hin | Hin]; auto.
          apply (Hd z); [now left | exact Hin].
        * apply IH; auto. intros x Hx Hin. apply (Hd x); [now right | exact Hin].
  Qed.

End Place.

Section RootLayout.

  (* The roots for the variables [live]: the same variables, each once, and a variable
     that was a root in the first positions keeps its position *)
  Lemma root_layout_spec st live :
    NoDup (st_slots st) -> NoDup live ->
    let slots := root_layout st live in
    length slots = length live /\
    NoDup slots /\
    (forall x, In x slots <-> In x live) /\
    (forall p x, nth_error (st_slots st) p = Some x -> (p < length live)%nat -> In x live ->
                 nth_error slots p = Some x).
  Proof.
    intros Ho Hl. unfold root_layout.
    set (lv := fun x => in_list x live).
    set (k := length live).
    set (stay := List.filter lv (firstn k (st_slots st))).
    set (new := List.filter (fun x => negb (in_list x stay)) live).
    assert (Hstay : stay = kept lv k (st_slots st)) by reflexivity.
    assert (Hsd : NoDup stay).
    { apply NoDup_filter. apply NoDup_firstn; auto. }
    assert (Hsl : forall x, In x stay -> In x live).
    { intros x Hx. apply filter_In in Hx. destruct Hx as [_ Hx]. now apply in_list_In. }
    assert (Hnew : (length new + length stay = k)%nat).
    { pose proof (filter_partition_length (fun x => in_list x stay) live) as Hp.
      fold new in Hp. fold k in Hp. rewrite <- Hp.
      rewrite (Nat.add_comm (length (List.filter _ live))). f_equal.
      apply NoDup_same_length; auto.
      - now apply NoDup_filter.
      - intros x. rewrite filter_In, in_list_In. split; [intros H; split; auto | tauto]. }
    assert (Hlen : (k - length (kept lv k (st_slots st)) <= length new)%nat).
    { rewrite <- Hstay. lia. }
    assert (Hnd : forall x, In x new -> ~ In x (kept lv k (st_slots st))).
    { intros x Hx. rewrite <- Hstay. apply filter_In in Hx. destruct Hx as [_ Hx].
      apply negb_true_iff in Hx. now apply in_list_not_In. }
    assert (Hnl : forall x, In x new -> In x live).
    { intros x Hx. apply filter_In in Hx. tauto. }
    simpl. repeat split.
    - apply place_length; auto.
    - apply place_NoDup; auto. now apply NoDup_filter.
    - intros Hin. apply place_In in Hin. destruct Hin as [Hin | Hin]; auto.
    - intros Hin. destruct (in_dec Pos.eq_dec x stay) as [Hs | Hs].
      + rewrite Hstay in Hs. unfold kept in Hs. apply filter_In in Hs. destruct Hs as [Hs _].
        destruct (In_nth_error _ _ Hs) as [p Hp].
        assert (Hpk : (p < k)%nat).
        { assert (p < length (firstn k (st_slots st)))%nat by (apply nth_error_Some; congruence).
          pose proof (firstn_le_length k (st_slots st)). lia. }
        eapply nth_error_In. apply place_kept; eauto.
        * rewrite nth_error_firstn in Hp. destruct (Nat.ltb p k) eqn:E; [exact Hp | discriminate].
        * now apply in_list_In.
      + apply place_new.
        * rewrite <- Hstay. lia.
        * apply filter_In. split; auto. apply negb_true_iff. now apply in_list_not_In.
    - intros p x Hp Hlt Hx. apply place_kept; auto. now apply in_list_In.
  Qed.

End RootLayout.

(** * Equality of statements *)

Lemma option_beq_sound {A} (f : A -> A -> bool) a b :
  (forall x y, f x y = true -> x = y) -> option_beq f a b = true -> a = b.
Proof. intros Hf H. destruct a, b; simpl in H; try discriminate; [f_equal; auto | reflexivity]. Qed.

Lemma attr_beq_sound a b : attr_beq a b = true -> a = b.
Proof.
  destruct a as [v n], b as [v' n']. unfold attr_beq. simpl. intros H.
  apply andb_true_iff in H as [H1 H2]. apply eqb_prop in H1.
  apply (option_beq_sound N.eqb) in H2; [| intros; apply N.eqb_eq; auto]. congruence.
Qed.

Lemma callconv_beq_sound a b : callconv_beq a b = true -> a = b.
Proof.
  destruct a as [v u s], b as [v' u' s']. unfold callconv_beq. simpl. intros H.
  repeat rewrite andb_true_iff in H. destruct H as [[H1 H2] H3].
  apply eqb_prop in H2, H3.
  apply (option_beq_sound Z.eqb) in H1; [| intros; apply Z.eqb_eq; auto]. congruence.
Qed.

Fixpoint type_beq_sound a b {struct a} : type_beq a b = true -> a = b.
Proof.
  destruct a, b; simpl; intros H; try discriminate; repeat rewrite andb_true_iff in H.
  - reflexivity.
  - destruct H as [[H1 H2] H3]. apply attr_beq_sound in H3.
    destruct i, i0; try discriminate; destruct s, s0; try discriminate; congruence.
  - destruct H as [H1 H2]. apply attr_beq_sound in H2. destruct s, s0; try discriminate; congruence.
  - destruct H as [H1 H2]. apply attr_beq_sound in H2. destruct f, f0; try discriminate; congruence.
  - destruct H as [H1 H2]. apply attr_beq_sound in H2. apply type_beq_sound in H1. congruence.
  - destruct H as [[H1 H2] H3]. apply attr_beq_sound in H3. apply type_beq_sound in H1.
    apply Z.eqb_eq in H2. congruence.
  - destruct H as [[H1 H2] H3]. apply callconv_beq_sound in H3. apply type_beq_sound in H2.
    assert (l = l0).
    { revert l0 H1. induction l as [| v l IH]; intros [| v' l'] Hl; try discriminate; [reflexivity |].
      apply andb_true_iff in Hl as [Hv Hl].
      f_equal; [apply type_beq_sound; exact Hv | apply IH; exact Hl]. }
    congruence.
  - destruct H as [H1 H2]. apply attr_beq_sound in H2. apply Pos.eqb_eq in H1. congruence.
  - destruct H as [H1 H2]. apply attr_beq_sound in H2. apply Pos.eqb_eq in H1. congruence.
Qed.

Lemma unop_beq_sound a b : unop_beq a b = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Lemma binop_beq_sound a b : binop_beq a b = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Lemma int_unsigned_inj n n' : Int.unsigned n = Int.unsigned n' -> n = n'.
Proof. intros H. rewrite <- (Int.repr_unsigned n), <- (Int.repr_unsigned n'). congruence. Qed.

Lemma int64_unsigned_inj n n' : Int64.unsigned n = Int64.unsigned n' -> n = n'.
Proof. intros H. rewrite <- (Int64.repr_unsigned n), <- (Int64.repr_unsigned n'). congruence. Qed.

Fixpoint expr_beq_sound a b {struct a} : expr_beq a b = true -> a = b.
Proof.
  destruct a, b; simpl; intros H; try discriminate; repeat rewrite andb_true_iff in H;
    repeat match goal with
           | H : _ /\ _ |- _ => destruct H
           | H : type_beq _ _ = true |- _ => apply type_beq_sound in H
           | H : expr_beq _ _ = true |- _ => apply expr_beq_sound in H
           | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H
           | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
           | H : unop_beq _ _ = true |- _ => apply unop_beq_sound in H
           | H : binop_beq _ _ = true |- _ => apply binop_beq_sound in H
           end; subst; try reflexivity.
  - f_equal. apply int_unsigned_inj; assumption.
  - f_equal. apply int64_unsigned_inj; assumption.
Qed.

Lemma exprs_beq_sound l l' : exprs_beq l l' = true -> l = l'.
Proof.
  revert l'. induction l as [| a l IH]; intros [| a' l'] H; simpl in H; try discriminate;
    [reflexivity |].
  apply andb_true_iff in H as [Ha Hl]. f_equal; [apply expr_beq_sound | apply IH]; assumption.
Qed.

Fixpoint stmt_beq_sound s s' {struct s} : stmt_beq s s' = true -> s = s'.
Proof.
  destruct s as [| | | | | | | | | | | a ls | |], s' as [| | | | | | | | | | | a' ls' | |];
    simpl; intros H; try discriminate; repeat rewrite andb_true_iff in H;
    repeat match goal with
           | H : _ /\ _ |- _ => destruct H
           | H : stmt_beq _ _ = true |- _ => apply stmt_beq_sound in H
           | H : expr_beq _ _ = true |- _ => apply expr_beq_sound in H
           | H : exprs_beq _ _ = true |- _ => apply exprs_beq_sound in H
           | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H
           | H : option_beq Pos.eqb _ _ = true |- _ =>
             apply (option_beq_sound Pos.eqb) in H; [| intros; apply Pos.eqb_eq; assumption]
           | H : option_beq expr_beq _ _ = true |- _ =>
             apply (option_beq_sound expr_beq) in H; [| exact expr_beq_sound]
           end; subst; try reflexivity.
  (* the cases of a switch *)
  match goal with H : _ ls ls' = true |- _ => rename H into Hls end.
  f_equal. revert ls' Hls. induction ls as [| z s ls IH]; intros [| z' s' ls'] Hls;
    try discriminate; [reflexivity |].
  repeat rewrite andb_true_iff in Hls. destruct Hls as [[Hz Hs] Hls].
  apply (option_beq_sound Z.eqb) in Hz; [| intros; apply Z.eqb_eq; assumption].
  apply stmt_beq_sound in Hs. subst. f_equal. apply IH. exact Hls.
Qed.

(** * The layout of a switch *)

(* The first case of [l] with the key [z] is [s] *)
Definition first_key (l : list (Z * statement)) (z : Z) (s : statement) : Prop :=
  exists pre post, l = pre ++ (z, s) :: post /\ forall z' s', In (z', s') pre -> z' <> z.

Lemma first_key_head l z s : first_key ((z, s) :: l) z s.
Proof. exists [], l. split; [reflexivity | intros z' s' []]. Qed.

Lemma first_key_cons l z s z0 s0 :
  z0 <> z -> first_key l z s -> first_key ((z0, s0) :: l) z s.
Proof.
  intros Hne (pre & post & -> & Hpre). exists ((z0, s0) :: pre), post. split; [reflexivity |].
  intros z' s' [Heq | Hin]; [congruence | eauto].
Qed.

Lemma first_key_not_nil z s : ~ first_key [] z s.
Proof. intros (pre & post & H & _). destruct pre; discriminate. Qed.

Lemma first_key_inv z0 s0 l z s :
  first_key ((z0, s0) :: l) z s -> (z0 = z /\ s0 = s) \/ (z0 <> z /\ first_key l z s).
Proof.
  intros (pre & post & H & Hpre). destruct pre as [| [z1 s1] pre]; simpl in H.
  - injection H as -> ->. now left.
  - injection H as -> -> ->. right. split; [apply (Hpre z1 s1); now left |].
    exists pre, post. split; [reflexivity |]. intros z' s' Hin. apply (Hpre z' s'). now right.
Qed.

Lemma NoDup_app_not_in {A} (l1 l2 : list A) x : NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  induction l1 as [| a l1 IH]; simpl; intros Hnd Hin; [contradiction |].
  inversion Hnd as [| ? ? Ha Hnd']; subst. destruct Hin as [-> | Hin].
  - intros Hx. apply Ha. apply in_or_app. now right.
  - now apply IH.
Qed.

(** ** The first case of each key *)

Lemma first_cases_in l : forall seen z s,
    first_key l z s -> ~ In z seen -> In (z, s) (first_cases seen l).
Proof.
  induction l as [| [z0 s0] l IH]; intros seen z s Hk Hseen.
  - destruct Hk as (pre & post & H & _). destruct pre; discriminate.
  - simpl. apply first_key_inv in Hk as [[-> ->] | [Hne Hk]].
    + destruct (existsb (Z.eqb z) seen) eqn:He.
      * apply existsb_exists in He as (z' & Hz' & Heq). apply Z.eqb_eq in Heq. subst. contradiction.
      * now left.
    + destruct (existsb (Z.eqb z0) seen); [now apply IH |].
      right. apply IH; [exact Hk |]. intros [-> | Hin]; [congruence | contradiction].
Qed.

Lemma first_cases_keys l : forall seen,
    NoDup (map fst (first_cases seen l)) /\
    (forall z, In z (map fst (first_cases seen l)) -> ~ In z seen).
Proof.
  induction l as [| [z0 s0] l IH]; intros seen; simpl.
  - split; [constructor | intros _ []].
  - destruct (existsb (Z.eqb z0) seen) eqn:He; [apply IH |].
    destruct (IH (z0 :: seen)) as [Hnd Hout]. simpl. split.
    + constructor; [| exact Hnd]. intros Hin. apply (Hout z0 Hin). now left.
    + intros z [<- | Hin] Hz.
      * assert (existsb (Z.eqb z0) seen = true); [| congruence].
        apply existsb_exists. exists z0. split; [exact Hz | apply Z.eqb_refl].
      * apply (Hout z Hin). now right.
Qed.

Lemma first_cases_length l : forall seen, (length (first_cases seen l) <= length l)%nat.
Proof.
  induction l as [| [z0 s0] l IH]; intros seen; simpl; [lia |].
  pose proof (IH seen). pose proof (IH (z0 :: seen)).
  destruct (existsb (Z.eqb z0) seen); simpl; lia.
Qed.

(** ** The groups of cases *)

Lemma partition_perm {A} (f : A -> bool) l : forall l1 l2,
    partition f l = (l1, l2) -> Permutation l (l1 ++ l2).
Proof.
  induction l as [| a l IH]; intros l1 l2 H; simpl in H.
  - injection H as <- <-. constructor.
  - destruct (partition f l) as [m1 m2]. specialize (IH m1 m2 eq_refl).
    destruct (f a); injection H as <- <-; simpl.
    + now constructor.
    + apply Permutation_cons_app. exact IH.
Qed.

(* The groups have the keys of the cases, and each case is in the group of its body *)
Lemma group_cases_spec fuel : forall l, (length l <= fuel)%nat ->
    Permutation (flat_map fst (group_cases fuel l)) (map fst l) /\
    (forall z s, In (z, s) l -> exists zs, In (zs, s) (group_cases fuel l) /\ In z zs).
Proof.
  induction fuel as [| fuel IH]; intros l Hlen.
  - destruct l; [| simpl in Hlen; lia]. split; [constructor | intros _ _ []].
  - destruct l as [| [z s] l]; [split; [constructor | intros _ _ []] |]. simpl.
    destruct (partition (fun c => stmt_beq (snd c) s) l) as [same other] eqn:Hp.
    pose proof (partition_perm _ _ _ _ Hp) as Hperm.
    assert (Hlo : (length other <= fuel)%nat).
    { apply Permutation_length in Hperm. rewrite length_app in Hperm. simpl in Hlen. lia. }
    destruct (IH other Hlo) as [IHperm IHin]. split.
    + simpl. constructor. rewrite IHperm, <- map_app. symmetry. apply Permutation_map. exact Hperm.
    + intros z' s' [Heq | Hin].
      * injection Heq as -> ->. exists (z' :: map fst same). split; [now left | now left].
      * apply (Permutation_in _ Hperm) in Hin. apply in_app_or in Hin as [Hin | Hin].
        -- assert (Hs : stmt_beq s' s = true).
           { rewrite partition_as_filter in Hp. injection Hp as Hsame _. subst same.
             apply filter_In in Hin as [_ Hin]. exact Hin. }
           apply stmt_beq_sound in Hs. subst s'.
           exists (z :: map fst same). split; [now left |].
           right. apply in_map_iff. exists (z', s). auto.
        -- destruct (IHin z' s' Hin) as (zs & Hzs & Hz). exists zs. split; [now right | exact Hz].
Qed.

Lemma pick_spec n gs : forall d rest,
    pick n gs = Some (d, rest) -> exists zs, Permutation gs ((zs, d) :: rest).
Proof.
  induction gs as [| [zs0 s0] gs IH]; intros d rest H; simpl in H; [discriminate |].
  destruct (pick n gs) as [[d' rest'] |] eqn:Hp.
  - injection H as <- <-. destruct (IH d' rest' eq_refl) as (zs & Hperm).
    exists zs. rewrite Hperm. apply perm_swap.
  - destruct (Nat.eqb (length zs0) n); [| discriminate].
    injection H as <- <-. exists zs0. reflexivity.
Qed.

Lemma pick_none n gs : pick n gs = None -> forall g, In g gs -> length (fst g) <> n.
Proof.
  induction gs as [| g0 gs IH]; intros H g Hin; [contradiction |]. simpl in H.
  destruct (pick n gs) as [[d' rest'] |]; [discriminate |].
  destruct (Nat.eqb (length (fst g0)) n) eqn:Hn; [discriminate |].
  destruct Hin as [<- | Hin]; [apply Nat.eqb_neq; exact Hn | now apply IH].
Qed.

Lemma max_keys_attained gs : gs <> [] -> exists g, In g gs /\ length (fst g) = max_keys gs.
Proof.
  induction gs as [| g0 gs IH]; intros Hne; [congruence |]. simpl.
  destruct gs as [| g1 gs].
  - exists g0. simpl. split; [now left | lia].
  - destruct IH as (g & Hg & Hlen); [discriminate |].
    destruct (Nat.max_spec (length (fst g0)) (max_keys (g1 :: gs))) as [[_ ->] | [_ ->]].
    + exists g. split; [now right | exact Hlen].
    + exists g0. split; [now left | reflexivity].
Qed.

Lemma pick_max gs : gs <> [] -> exists d rest, pick (max_keys gs) gs = Some (d, rest).
Proof.
  intros Hne. destruct (pick (max_keys gs) gs) as [[d rest] |] eqn:Hp; [eauto |].
  destruct (max_keys_attained gs Hne) as (g & Hg & Hlen).
  exfalso. exact (pick_none _ _ Hp g Hg Hlen).
Qed.

(** ** The cases of the switch *)

(* The cases [ls] run [s] and then [ls'], after empty cases *)
Inductive reaches : labeled_statements -> statement -> labeled_statements -> Prop :=
| reaches_here o s ls : reaches (LScons o s ls) s ls
| reaches_skip o ls s ls' : reaches ls s ls' -> reaches (LScons o Sskip ls) s ls'.

Lemma case_labels_reaches zs s r : zs <> [] -> reaches (case_labels zs s r) s r.
Proof.
  induction zs as [| z zs IH]; intros Hne; [congruence |].
  destruct zs as [| z' zs]; simpl; [constructor |].
  apply reaches_skip. apply IH. discriminate.
Qed.

Lemma case_labels_found zs s r z :
  In z zs -> exists ls, select_switch_case z (case_labels zs s r) = Some ls /\ reaches ls s r.
Proof.
  induction zs as [| z0 zs IH]; intros Hin; [contradiction |].
  destruct zs as [| z1 zs].
  - destruct Hin as [<- | []]. simpl. rewrite zeq_true.
    eexists. split; [reflexivity | constructor].
  - change (case_labels (z0 :: z1 :: zs) s r)
      with (LScons (Some z0) Sskip (case_labels (z1 :: zs) s r)).
    simpl select_switch_case. destruct (zeq z0 z) as [-> | Hne].
    + eexists. split; [reflexivity |]. apply reaches_skip.
      exact (case_labels_reaches (z1 :: zs) s r ltac:(discriminate)).
    + apply IH. destruct Hin as [-> | Hin]; [congruence | exact Hin].
Qed.

Lemma case_labels_other zs s r z :
  ~ In z zs -> select_switch_case z (case_labels zs s r) = select_switch_case z r.
Proof.
  induction zs as [| z0 zs IH]; intros Hnin; [reflexivity |].
  assert (Hne : z0 <> z) by (intros ->; apply Hnin; now left).
  destruct zs as [| z1 zs].
  - simpl. rewrite zeq_false by exact Hne. reflexivity.
  - change (case_labels (z0 :: z1 :: zs) s r)
      with (LScons (Some z0) Sskip (case_labels (z1 :: zs) s r)).
    simpl select_switch_case. rewrite zeq_false by exact Hne.
    apply IH. intros Hin. apply Hnin. now right.
Qed.

Lemma case_labels_default zs s r :
  select_switch_default (case_labels zs s r) = select_switch_default r.
Proof.
  induction zs as [| z0 zs IH]; [reflexivity |].
  destruct zs as [| z1 zs]; [reflexivity |].
  change (case_labels (z0 :: z1 :: zs) s r)
    with (LScons (Some z0) Sskip (case_labels (z1 :: zs) s r)).
  simpl select_switch_default. exact IH.
Qed.

(* The cases of the groups [rest], then the default case [d] *)
Definition emit (rest : list (list Z * statement)) (d : statement) : labeled_statements :=
  fold_right (fun g ls => case_labels (fst g) (snd g) ls) (LScons None d LSnil) rest.

Lemma emit_cons zs s rest d : emit ((zs, s) :: rest) d = case_labels zs s (emit rest d).
Proof. reflexivity. Qed.

Lemma emit_found rest d z zs s :
  NoDup (flat_map fst rest) -> In (zs, s) rest -> In z zs ->
  exists ls ls', select_switch_case z (emit rest d) = Some ls /\ reaches ls s ls'.
Proof.
  induction rest as [| [zs0 s0] rest IH]; intros Hnd Hin Hz; [contradiction |].
  simpl in Hnd. rewrite emit_cons.
  destruct (in_dec Z.eq_dec z zs0) as [Hz0 | Hz0].
  - destruct Hin as [Heq | Hin].
    + injection Heq as -> ->.
      destruct (case_labels_found zs s (emit rest d) z Hz0) as (ls & Hls & Hr). eauto.
    + exfalso. apply (NoDup_app_not_in _ _ z Hnd Hz0). apply in_flat_map. exists (zs, s). auto.
  - rewrite case_labels_other by exact Hz0.
    destruct Hin as [Heq | Hin]; [injection Heq as -> ->; contradiction |].
    apply IH; auto. eapply NoDup_app_remove_l; eauto.
Qed.

Lemma emit_default rest d z :
  ~ In z (flat_map fst rest) -> select_switch z (emit rest d) = LScons None d LSnil.
Proof.
  intros Hnin. unfold select_switch.
  assert (Hcase : select_switch_case z (emit rest d) = None).
  { induction rest as [| [zs0 s0] rest IH]; [reflexivity |].
    simpl in Hnin. rewrite emit_cons.
    rewrite case_labels_other; [apply IH |]; intros Hin; apply Hnin; apply in_or_app; auto. }
  rewrite Hcase. clear Hnin Hcase.
  induction rest as [| [zs0 s0] rest IH]; [reflexivity |].
  rewrite emit_cons, case_labels_default. exact IH.
Qed.

(* The switch on the key of the first case with the key [z] runs its body *)
Lemma select_switch_labeled l z s :
  first_key l z s -> exists ls, reaches (select_switch z (labeled l)) s ls.
Proof.
  intros Hk. unfold labeled.
  pose proof (first_cases_in l [] z s Hk (fun H => H)) as Hin.
  destruct (first_cases_keys l []) as [Hnd _].
  pose proof (first_cases_length l []) as Hlen.
  destruct (group_cases_spec (length l) (first_cases [] l) Hlen) as [Hperm Hgrp].
  set (gs := group_cases (length l) (first_cases [] l)) in *.
  destruct (Hgrp z s Hin) as (zs & Hzs & Hz).
  destruct (pick_max gs) as (d & rest & Hpick); [intros Hgs; rewrite Hgs in Hzs; contradiction |].
  rewrite Hpick. fold (emit rest d).
  destruct (pick_spec _ _ _ _ Hpick) as (zd & Hp).
  assert (Hnd' : NoDup (zd ++ flat_map fst rest)).
  { change (zd ++ flat_map fst rest) with (flat_map fst ((zd, d) :: rest)).
    eapply Permutation_NoDup; [| exact Hnd]. rewrite <- Hp. symmetry. exact Hperm. }
  apply (Permutation_in _ Hp) in Hzs. destruct Hzs as [Heq | Hzs].
  - injection Heq as -> ->. exists LSnil. rewrite emit_default; [constructor |].
    exact (NoDup_app_not_in _ _ z Hnd' Hz).
  - destruct (emit_found rest d z zs s (NoDup_app_remove_l _ _ Hnd') Hzs Hz)
      as (ls & ls' & Hsel & Hr).
    exists ls'. unfold select_switch. rewrite Hsel. exact Hr.
Qed.

Lemma first_key_single z0 s0 z s : first_key [(z0, s0)] z s -> s0 = s.
Proof.
  intros (pre & post & H & _). destruct pre as [| p pre]; simpl in H.
  - congruence.
  - destruct pre; discriminate.
Qed.

(* Two constructors of a case that passed the test of the generator have different keys *)
Lemma clashes_false cenv t r cs t' e' r' :
  clashes cenv t r cs = false ->
  In (t', e') cs -> t' <> t ->
  ctor_rep_of cenv t' = Ret r' ->
  match r', r with
  | Constant o, Constant o' | Block o _, Block o' _ => o <> o'
  | _, _ => True
  end.
Proof.
  intros Hc Hin Hne Hrep.
  assert (Hno : forall o o', r' = Constant o /\ r = Constant o' \/
                             (exists a a', r' = Block o a /\ r = Block o' a') -> o <> o').
  { intros o o' Hr ->.
    assert (Ht : clashes cenv t r cs = true); [| congruence].
    apply existsb_exists. exists (t', e'). split; [exact Hin |]. cbn [fst].
    apply andb_true_iff. split; [apply negb_true_iff, Pos.eqb_neq; exact Hne |].
    rewrite Hrep. destruct Hr as [[-> ->] | (a & a' & -> & ->)]; apply Z.eqb_refl. }
  destruct r' as [o | o a], r as [o' | o' a']; try exact I; apply Hno;
    [left | right; exists a, a']; split; reflexivity.
Qed.

(** * The analyses *)

Section Analyses.

  Context (prims : M.t primitive) (fenv : M.t nat).

  Lemma alloc_need_case y cs t e :
    In (t, e) cs -> (alloc_need prims e <= alloc_need prims (Ecase y cs))%nat.
  Proof.
    simpl. induction cs as [| [t' e'] cs IH]; intros H; [contradiction |].
    destruct H as [H | H].
    - inv H. apply Nat.le_max_l.
    - etransitivity; [apply IH; auto | apply Nat.le_max_r].
  Qed.

  Lemma max_roots_case y cs t e :
    In (t, e) cs -> (max_roots prims fenv e <= max_roots prims fenv (Ecase y cs))%nat.
  Proof.
    simpl. induction cs as [| [t' e'] cs IH]; intros H; [contradiction |].
    destruct H as [H | H].
    - inv H. apply Nat.le_max_l.
    - etransitivity; [apply IH; auto | apply Nat.le_max_r].
  Qed.

  Lemma uses_now_case y cs t e x :
    In (t, e) cs -> PS.In x (uses_now prims e) -> PS.In x (uses_now prims (Ecase y cs)).
  Proof.
    simpl. intros H Hx. apply PS.add_spec. right.
    induction cs as [| [t' e'] cs IH]; [contradiction |].
    apply PS.union_spec. destruct H as [H | H].
    - inv H. now left.
    - right. auto.
  Qed.

  Lemma uses_now_case_var y cs : PS.In y (uses_now prims (Ecase y cs)).
  Proof. simpl. apply PS.add_spec. now left. Qed.

  Lemma calls_itself_case f n y cs t e :
    In (t, e) cs -> calls_itself f n e = true -> calls_itself f n (Ecase y cs) = true.
  Proof.
    simpl. induction cs as [| [t' e'] cs IH]; intros H Hc; [contradiction |].
    apply orb_true_iff. destruct H as [H | H].
    - inv H. now left.
    - right. auto.
  Qed.

  (** The variables that are live *)

  Lemma live_vars_spec e x :
    In x (live_vars fenv e) <-> (occurs_free e x /\ M.get x fenv = None).
  Proof.
    unfold live_vars, is_fun. rewrite filter_In.
    assert (Hfv : In x (PS.elements (exp_fv e)) <-> occurs_free e x).
    { split; intros H; apply (exp_fv_correct e); exact H. }
    rewrite Hfv. destruct (M.get x fenv); simpl; split; intros [? ?]; split; auto; discriminate.
  Qed.

  Lemma live_vars_NoDup e : NoDup (live_vars fenv e).
  Proof.
    unfold live_vars. apply NoDup_filter.
    pose proof (PS.elements_spec2w (exp_fv e)) as H.
    induction H; constructor; auto.
    intros Hin. apply H. apply InA_alt. eauto.
  Qed.

  Lemma live_after_spec x e y :
    In y (live_after fenv x e) <-> (occurs_free e y /\ M.get y fenv = None /\ y <> x).
  Proof.
    unfold live_after. rewrite filter_In, live_vars_spec, negb_true_iff, Pos.eqb_neq. tauto.
  Qed.

  Lemma live_after_NoDup x e : NoDup (live_after fenv x e).
  Proof. unfold live_after. apply NoDup_filter. apply live_vars_NoDup. Qed.

End Analyses.

(** The variables that an expression binds *)

Lemma bound_vars_bound : forall e z, In z (bound_vars e) -> bound_var e z.
Proof.
  induction e using exp_ind'; simpl; intros z H; try contradiction.
  - destruct H as [-> | H]; [constructor | constructor; auto].
  - apply in_app_or in H. destruct H as [H | H].
    + apply Bound_Ecase with (c := c) (e := e); [apply IHe; exact H | now left].
    + specialize (IHe0 z H). inv IHe0.
      match goal with
      | [ Hb : bound_var ?e1 z, Hi : In (?c1, ?e1) l |- _ ] =>
        apply Bound_Ecase with (c := c1) (e := e1); [exact Hb | now right]
      end.
  - destruct H as [-> | H]; [constructor | constructor; auto].
  - destruct H as [-> | H]; [constructor | constructor; auto].
  - destruct H as [-> | H]; [constructor | constructor; auto].
  - destruct H as [-> | H]; [constructor | constructor; auto].
Qed.

(** The arities of the functions *)

(** * Lists of values *)

Lemma nthN_nth_error {A} : forall (l : list A) n v,
    nthN l n = Some v -> nth_error l (N.to_nat n) = Some v.
Proof.
  induction l as [| a l IH]; intros n v H; [destruct n; discriminate |].
  destruct n as [| p]; [exact H |].
  cbn [nthN] in H. apply IH in H.
  replace (N.to_nat (N.pos p)) with (S (N.to_nat (N.pos p - 1))) by lia. exact H.
Qed.

Lemma set_lists_nth {A} : forall xs (vs : list A) rho rho' j x v,
    NoDup xs -> set_lists xs vs rho = Some rho' ->
    nth_error xs j = Some x -> nth_error vs j = Some v -> M.get x rho' = Some v.
Proof.
  induction xs as [| y xs IH]; intros vs rho rho' j x v Hnd Hset Hx Hv.
  - destruct j; discriminate.
  - destruct vs as [| w vs]; [discriminate |]. simpl in Hset.
    destruct (set_lists xs vs rho) as [rho1 |] eqn:Hrho1; [| discriminate].
    injection Hset as <-. inversion Hnd as [| ? ? Hy Hnd']; subst.
    destruct j as [| j]; simpl in Hx, Hv.
    + injection Hx as ->. injection Hv as ->. apply M.gss.
    + rewrite M.gso; [eapply IH; eauto |]. intros ->. apply Hy. eapply nth_error_In; eauto.
Qed.

(** * Spare identifiers *)

Lemma idents_from_length : forall n p, length (idents_from p n) = n.
Proof. induction n; intros p; simpl; auto. Qed.

Lemma idents_from_ge : forall n p x, In x (idents_from p n) -> (p <= x)%positive.
Proof.
  induction n as [| n IH]; intros p x H; [contradiction |].
  destruct H as [<- | H]; [lia |]. apply IH in H. lia.
Qed.

Lemma idents_from_NoDup : forall n p, NoDup (idents_from p n).
Proof.
  induction n as [| n IH]; intros p; simpl; constructor; auto.
  intros H. apply idents_from_ge in H. lia.
Qed.

Lemma fun_arities_find fds : forall f,
    M.get f (fun_arities fds) =
    match find_def f fds with
    | Some (_, xs, _) => Some (length xs)
    | None => None
    end.
Proof.
  induction fds as [g t xs e fds IH |]; intros f; simpl.
  - destruct (M.elt_eq f g) as [-> | Hne].
    + now rewrite M.gss.
    + rewrite M.gso; auto.
  - apply M.gempty.
Qed.

Lemma fun_arities_name fds f :
  M.get f (fun_arities fds) <> None <-> name_in_fundefs fds f.
Proof.
  rewrite fun_arities_find. split.
  - destruct (find_def f fds) as [[[t xs] e] |] eqn:H; [| congruence].
    intros _. eapply find_def_name_in_fundefs; eauto.
  - intros H. apply name_in_fundefs_find_def_is_Some in H.
    destruct H as (t & xs & e & ->). discriminate.
Qed.

(** * Headers *)

Local Open Scope Z_scope.

(* The low 8 bits of a header are the ordinal *)
(* A string has at least the word of its padding *)
Lemma string_words_not_nil s : string_words s <> [].
Proof.
  unfold string_words. generalize (map Uint63.to_Z (PrimStringAxioms.to_list s)) 0%nat 0.
  induction l as [| c cs IH]; intros i w; cbn [string_words_aux]; [discriminate |].
  destruct (Nat.eqb i 7); [discriminate | apply IH].
Qed.

Lemma header_tag ord n :
  0 <= ord <= max_block_ordinal -> 0 <= n ->
  Int64.unsigned (Int64.and (Int64.repr (block_header ord n)) (Int64.repr 255)) = ord.
Proof.
  intros Hord Hn. unfold max_block_ordinal in Hord.
  change 255 with (two_p 8 - 1). rewrite <- Int64.zero_ext_and by lia.
  rewrite Int64.zero_ext_mod by (compute; split; congruence).
  rewrite Int64.unsigned_repr_eq.
  change Int64.modulus with (two_p 8 * two_p 56).
  rewrite <- Zmod_div_mod; [| reflexivity | reflexivity | exists (two_p 56); ring].
  unfold block_header. rewrite Z.shiftl_mul_pow2 by lia.
  change (2 ^ 10) with (4 * two_p 8). rewrite Z.mul_assoc, Z.add_comm, Z_mod_plus_full.
  apply Z.mod_small. change (two_p 8) with 256. lia.
Qed.

(** * Variables of the analyses *)

Section Uses.

  Context (prims : M.t primitive).

  (* The variables that [uses_now] returns are free or bound in the expression *)
  Lemma uses_now_vars : forall e z,
      PS.In z (uses_now prims e) -> occurs_free e z \/ bound_var e z.
  Proof.
    induction e using exp_ind'; simpl; intros z H.
    - apply union_list_spec in H. destruct H as [H | H].
      + destruct (IHe z H) as [Hf | Hb]; [| right; now constructor].
        destruct (Pos.eq_dec v z) as [-> | Hne]; [right; constructor | left; now constructor].
      + left. now constructor.
    - apply PS.add_spec in H. destruct H as [-> | H]; [left; constructor |].
      apply PS.empty_spec in H. contradiction.
    - apply PS.add_spec in H. destruct H as [-> | H]; [left; constructor |].
      apply PS.union_spec in H. destruct H as [H | H].
      + destruct (IHe z H) as [Hf | Hb].
        * left. now apply Free_Ecase2.
        * right. eapply Bound_Ecase; [exact Hb | now left].
      + assert (H' : PS.In z (uses_now prims (Ecase v l))) by (simpl; apply PS.add_spec; now right).
        destruct (IHe0 z H') as [Hf | Hb].
        * left. now apply Free_Ecase3.
        * right. inv Hb. eapply Bound_Ecase; [eassumption | right; eassumption].
    - apply PS.add_spec in H. destruct H as [-> | H]; [left; constructor |].
      destruct (IHe z H) as [Hf | Hb]; [| right; now constructor].
      destruct (Pos.eq_dec v z) as [-> | Hne]; [right; constructor | left; now constructor].
    - apply PS.add_spec in H. destruct H as [-> | H].
      + left. constructor. now left.
      + apply union_list_spec in H. destruct H as [H | H].
        * apply PS.empty_spec in H. contradiction.
        * left. constructor. now right.
    - apply PS.empty_spec in H. contradiction.
    - apply PS.add_spec in H. destruct H as [-> | H]; [left; constructor |].
      apply union_list_spec in H. destruct H as [H | H].
      + apply PS.empty_spec in H. contradiction.
      + left. now constructor.
    - destruct (IHe z H) as [Hf | Hb]; [| right; now constructor].
      destruct (Pos.eq_dec v z) as [-> | Hne]; [right; constructor | left; now constructor].
    - destruct (allocates prims p).
      + apply union_list_spec in H. destruct H as [H | H].
        * apply PS.empty_spec in H. contradiction.
        * left. now constructor.
      + apply union_list_spec in H. destruct H as [H | H].
        * destruct (IHe z H) as [Hf | Hb]; [| right; now constructor].
          destruct (Pos.eq_dec v z) as [-> | Hne]; [right; constructor | left; now constructor].
        * left. now constructor.
    - apply PS.singleton_spec in H. subst. left. constructor.
  Qed.

End Uses.

(** * The depth of an expression *)

(* The length of the longest path of [e]: an evaluation of [e] takes at most this much
   fuel outside the functions that it calls *)
Fixpoint depth (e : exp) : nat :=
  match e with
  | Econstr _ _ _ e' | Eproj _ _ _ _ e' | Eletapp _ _ _ _ e' | Eprim_val _ _ e'
  | Eprim _ _ _ e' | Efun _ e' => S (depth e')
  | Ecase _ cs =>
    S ((fix go (cs : list (ctor_tag * exp)) : nat :=
          match cs with
          | [] => 0%nat
          | (_, e') :: cs' => Nat.max (depth e') (go cs')
          end) cs)
  | Eapp _ _ _ | Ehalt _ => 1%nat
  end.

Lemma depth_case y cs t e : In (t, e) cs -> (depth e < depth (Ecase y cs))%nat.
Proof.
  cbn [depth]. induction cs as [| [t0 e0] cs IH]; intros Hin; [contradiction |].
  destruct Hin as [Heq | Hin].
  - injection Heq as -> ->. lia.
  - specialize (IH Hin). lia.
Qed.

(* The largest depth of a function of [fds] *)
Fixpoint depth_fundefs (fds : fundefs) : nat :=
  match fds with
  | Fcons _ _ _ e fds' => Nat.max (depth e) (depth_fundefs fds')
  | Fnil => 0%nat
  end.

Lemma depth_find_def f fds t xs e :
  find_def f fds = Some (t, xs, e) -> (depth e <= depth_fundefs fds)%nat.
Proof.
  induction fds as [f0 t0 xs0 e0 fds IH |]; cbn [find_def depth_fundefs]; intros H.
  - destruct (M.elt_eq f f0); [injection H as _ _ ->; lia | specialize (IH H); lia].
  - discriminate.
Qed.
