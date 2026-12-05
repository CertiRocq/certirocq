(** * Cursors over chunked input

    The contents of a file, as a list of primitive strings (chunks), the size of which is
    bounded by [PrimString.max_length]. A cursor is a position in such a list: the
    current chunk, the offset in it and the following chunks. Reading a byte is a
    constant-time primitive operation; the chunk boundaries are invisible to the
    specification, in which a cursor denotes the list of the bytes that remain,
    [view c].

    Bytes are primitive integers (the [char63] of [PrimString]), between 0 and 255. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** Primitive integers as natural numbers *)

Notation to_nat i := (Z.to_nat (to_Z i)).

Lemma wB_value : wB = 9223372036854775808%Z.
Proof. reflexivity. Qed.

(** [lia] with the bounds of the primitive integers of the goal and the hypotheses *)
Ltac int_lia :=
  repeat match goal with
  | |- context [to_Z ?a] =>
    lazymatch goal with _ : (0 <= to_Z a < wB)%Z |- _ => fail | _ => pose proof (to_Z_bounded a) end
  | _ : context [to_Z ?a] |- _ =>
    lazymatch goal with _ : (0 <= to_Z a < wB)%Z |- _ => fail | _ => pose proof (to_Z_bounded a) end
  end; rewrite ?wB_value in *; lia.

Lemma to_nat_add a b : (to_Z a + to_Z b < wB)%Z -> to_nat (a + b) = (to_nat a + to_nat b)%nat.
Proof.
  intros H. pose proof (to_Z_bounded a); pose proof (to_Z_bounded b).
  rewrite Uint63.add_spec, Z.mod_small by lia. apply Z2Nat.inj_add; lia.
Qed.

Lemma to_nat_sub a b : (to_Z b <= to_Z a)%Z -> to_nat (a - b) = (to_nat a - to_nat b)%nat.
Proof.
  intros H. pose proof (to_Z_bounded a); pose proof (to_Z_bounded b).
  rewrite Uint63.sub_spec, Z.mod_small by lia. apply Z2Nat.inj_sub; lia.
Qed.

Lemma to_Z_nat a : to_Z a = Z.of_nat (to_nat a).
Proof. pose proof (to_Z_bounded a). lia. Qed.

Lemma leb_nat a b : (a <=? b) = Nat.leb (to_nat a) (to_nat b).
Proof.
  pose proof (to_Z_bounded a); pose proof (to_Z_bounded b).
  destruct (lebP a b), (Nat.leb_spec (to_nat a) (to_nat b)); lia.
Qed.

Lemma ltb_nat a b : (a <? b) = Nat.ltb (to_nat a) (to_nat b).
Proof.
  pose proof (to_Z_bounded a); pose proof (to_Z_bounded b).
  destruct (ltbP a b), (Nat.ltb_spec (to_nat a) (to_nat b)); lia.
Qed.

Lemma eqb_nat a b : (a =? b) = Nat.eqb (to_nat a) (to_nat b).
Proof.
  pose proof (to_Z_bounded a); pose proof (to_Z_bounded b).
  destruct (eqbP a b), (Nat.eqb_spec (to_nat a) (to_nat b)); lia.
Qed.

Lemma to_nat_0 : to_nat 0 = 0%nat.
Proof. reflexivity. Qed.

Lemma to_nat_1 : to_nat 1 = 1%nat.
Proof. reflexivity. Qed.

Lemma max_length_value : to_Z max_length = 16777211%Z.
Proof. reflexivity. Qed.

(** The lengths of primitive strings are far from overflowing. *)
Lemma length_bound s : (to_Z (length s) <= 16777211)%Z.
Proof.
  rewrite <- max_length_value. pose proof (length_spec s). pose proof (to_list_length s).
  pose proof (to_Z_bounded (length s)); pose proof (to_Z_bounded max_length). lia.
Qed.

(** The axioms of primitive strings, stated with [Z.to_nat] of the standard library
    rather than its copy in [Corelib.BinNums.IntDef] (convertible, but not syntactically
    equal, which rewriting needs). *)
Lemma length_nat s : to_nat (length s) = List.length (to_list s).
Proof. apply length_spec. Qed.

Lemma get_nat s i : get s i = nth (to_nat i) (to_list s) 0.
Proof. apply get_spec. Qed.

Lemma sub_nat s o n : to_list (sub s o n) = firstn (to_nat n) (skipn (to_nat o) (to_list s)).
Proof. apply PrimStringAxioms.sub_spec. Qed.

Lemma cat_nat s1 s2 : to_list (cat s1 s2) = firstn (to_nat max_length) (to_list s1 ++ to_list s2).
Proof. apply cat_spec. Qed.

(** ** Lists *)

Lemma skipn_nth {A} k (l : list A) d :
  (k < List.length l)%nat -> skipn k l = nth k l d :: skipn (S k) l.
Proof.
  revert l. induction k as [|k IH]; intros [|x l] H; simpl in *; try lia.
  - reflexivity.
  - apply IH. lia.
Qed.

Lemma app_firstn_skipn_all {A} (l1 l2 : list A) n :
  (List.length l1 <= n)%nat ->
  firstn n (l1 ++ l2) = l1 ++ firstn (n - List.length l1) l2 /\
  skipn n (l1 ++ l2) = skipn (n - List.length l1) l2.
Proof.
  intros H. rewrite firstn_app, skipn_app, firstn_all2, skipn_all2 by lia. split; reflexivity.
Qed.

(** ** Cursors *)

Record cursor := mkCursor { cur : string; off : int; rest : list string }.

Definition chunks_view (l : list string) : list char63 := concat (map to_list l).

Definition view (c : cursor) : list char63 :=
  skipn (to_nat (off c)) (to_list (cur c)) ++ chunks_view (rest c).

Definition of_chunks (l : list string) : cursor := mkCursor ""%pstring 0 l.

Lemma view_of_chunks l : view (of_chunks l) = chunks_view l.
Proof. reflexivity. Qed.

Lemma chunks_view_nil : chunks_view [] = [].
Proof. reflexivity. Qed.

Lemma chunks_view_cons s l : chunks_view (s :: l) = to_list s ++ chunks_view l.
Proof. reflexivity. Qed.

(** The number of bytes left in the current chunk *)
Definition avail (c : cursor) : int :=
  if off c <=? length (cur c) then length (cur c) - off c else 0.

Lemma avail_spec c :
  to_nat (avail c) = (List.length (to_list (cur c)) - to_nat (off c))%nat.
Proof.
  unfold avail. rewrite leb_nat. destruct (Nat.leb_spec (to_nat (off c)) (to_nat (length (cur c)))).
  - rewrite to_nat_sub by int_lia. rewrite length_nat. reflexivity.
  - rewrite length_nat in *. rewrite to_nat_0. lia.
Qed.

Lemma view_avail c :
  view c = skipn (to_nat (off c)) (to_list (cur c)) ++ chunks_view (rest c) /\
  List.length (skipn (to_nat (off c)) (to_list (cur c))) = to_nat (avail c).
Proof. split; [reflexivity|]. rewrite length_skipn, avail_spec. reflexivity. Qed.

(** *** Reading a byte *)

Fixpoint next_chunk (l : list string) : option (int * cursor) :=
  match l with
  | [] => None
  | s :: l' =>
    if 0 <? length s then Some (get s 0, mkCursor s 1 l') else next_chunk l'
  end.

Definition next (c : cursor) : option (int * cursor) :=
  if off c <? length (cur c) then
    Some (get (cur c) (off c), mkCursor (cur c) (off c + 1) (rest c))
  else next_chunk (rest c).

Lemma next_chunk_spec l :
  match next_chunk l with
  | None => chunks_view l = []
  | Some (b, c') => chunks_view l = b :: view c'
  end.
Proof.
  induction l as [|s l IH]; simpl; [reflexivity|].
  rewrite ltb_nat, to_nat_0, length_nat.
  destruct (Nat.ltb_spec 0 (List.length (to_list s))) as [H|H].
  - unfold view; cbn [cur off rest]. rewrite chunks_view_cons, to_nat_1, get_nat, to_nat_0.
    destruct (to_list s); [simpl in H; lia|reflexivity].
  - destruct (to_list s) eqn:E; simpl in H; [|lia].
    destruct (next_chunk l) as [[b c']|]; rewrite chunks_view_cons, E; exact IH.
Qed.

Lemma next_spec c :
  match next c with
  | None => view c = []
  | Some (b, c') => view c = b :: view c'
  end.
Proof.
  unfold next. rewrite ltb_nat, length_nat.
  destruct (Nat.ltb_spec (to_nat (off c)) (List.length (to_list (cur c)))) as [H|H].
  - unfold view; cbn [cur off rest]. rewrite get_nat.
    rewrite to_nat_add.
    + rewrite to_nat_1, Nat.add_1_r, (@skipn_nth char63 _ _ 0 H). reflexivity.
    + pose proof (length_bound (cur c)); pose proof (length_nat (cur c)).
      change (to_Z 1) with 1%Z. int_lia.
  - unfold view. rewrite skipn_all2 by lia. simpl. apply next_chunk_spec.
Qed.

(** Reading consumes a byte. *)
Lemma next_length c b c' :
  next c = Some (b, c') -> List.length (view c') < List.length (view c).
Proof.
  intros H. pose proof (next_spec c) as S. rewrite H in S. rewrite S. simpl. lia.
Qed.

(** *** Splitting off a prefix *)

Fixpoint split_chunks (n : int) (l : list string) : option (list string * cursor) :=
  match l with
  | [] => if n =? 0 then Some ([], of_chunks []) else None
  | s :: l' =>
    if n <=? length s then Some ([sub s 0 n], mkCursor s n l')
    else
      match split_chunks (n - length s) l' with
      | Some (pre, c') => Some (s :: pre, c')
      | None => None
      end
  end.

(** [split n c] is the cursor of the next [n] bytes and the cursor of the bytes after. *)
Definition split (n : int) (c : cursor) : option (cursor * cursor) :=
  let a := avail c in
  if n <=? a then
    Some (of_chunks [sub (cur c) (off c) n], mkCursor (cur c) (off c + n) (rest c))
  else
    match split_chunks (n - a) (rest c) with
    | Some (pre, c') => Some (of_chunks (sub (cur c) (off c) a :: pre), c')
    | None => None
    end.

Lemma split_chunks_spec n l :
  match split_chunks n l with
  | Some (pre, c') =>
    chunks_view pre = firstn (to_nat n) (chunks_view l) /\
    view c' = skipn (to_nat n) (chunks_view l) /\
    (to_nat n <= List.length (chunks_view l))%nat
  | None => (List.length (chunks_view l) < to_nat n)%nat
  end.
Proof.
  revert n. induction l as [|s l IH]; intros n; simpl.
  - rewrite eqb_nat, to_nat_0. destruct (Nat.eqb_spec (to_nat n) 0) as [E|E].
    + rewrite E. repeat split; reflexivity.
    + simpl. lia.
  - rewrite leb_nat, length_nat.
    destruct (Nat.leb_spec (to_nat n) (List.length (to_list s))) as [H|H].
    + rewrite !chunks_view_cons, chunks_view_nil. unfold view; cbn [cur off rest].
      rewrite sub_nat, to_nat_0, skipn_O, app_nil_r, firstn_app, skipn_app.
      replace (to_nat n - List.length (to_list s))%nat with 0%nat by lia.
      rewrite firstn_O, skipn_O, app_nil_r, length_app. repeat split; first [reflexivity|lia].
    + specialize (IH (n - length s)).
      rewrite to_nat_sub, length_nat in IH by (rewrite <- length_nat in H; int_lia).
      destruct (split_chunks (n - length s) l) as [[pre c']|].
      * destruct IH as (IH1 & IH2 & IH3). rewrite !chunks_view_cons.
        destruct (app_firstn_skipn_all (to_list s) (chunks_view l) (to_nat n)) as [F K]; [lia|]. rewrite F, K.
        rewrite IH1, IH2, length_app. repeat split; first [reflexivity|lia].
      * rewrite chunks_view_cons, length_app. lia.
Qed.

Lemma split_spec n c :
  match split n c with
  | Some (p, c') =>
    view p = firstn (to_nat n) (view c) /\ view c' = skipn (to_nat n) (view c) /\
    (to_nat n <= List.length (view c))%nat
  | None => (List.length (view c) < to_nat n)%nat
  end.
Proof.
  destruct (view_avail c) as [V L].
  unfold split. rewrite leb_nat.
  destruct (Nat.leb_spec (to_nat n) (to_nat (avail c))) as [H|H].
  - rewrite view_of_chunks, chunks_view_cons, chunks_view_nil, app_nil_r, sub_nat, V.
    unfold view; cbn [cur off rest].
    rewrite to_nat_add by (pose proof (length_bound (cur c)); pose proof (avail_spec c);
                           pose proof (length_nat (cur c)); int_lia).
    rewrite firstn_app, skipn_app, L.
    replace (to_nat n - to_nat (avail c))%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r, skipn_O, skipn_skipn, Nat.add_comm, length_app, L.
    repeat split; first [reflexivity|lia].
  - pose proof (split_chunks_spec (n - avail c) (rest c)) as S.
    rewrite to_nat_sub in S by int_lia.
    destruct (split_chunks (n - avail c) (rest c)) as [[pre c']|].
    + destruct S as (S1 & S2 & S3).
      rewrite view_of_chunks, chunks_view_cons, S1, sub_nat, V.
      rewrite (firstn_all2 (n := to_nat (avail c))) by lia.
      destruct (app_firstn_skipn_all (skipn (to_nat (off c)) (to_list (cur c)))
                  (chunks_view (rest c)) (to_nat n)) as [F K]; [lia|].
      rewrite F, K, S2, L, length_app. repeat split; first [reflexivity|lia].
    + rewrite V, length_app. lia.
Qed.

(** *** Taking a string *)

(** The rest of the current chunk (without copy if it is read from its start) *)
Definition first_chunk (c : cursor) : string :=
  if andb (off c =? 0) (length (cur c) =? avail c) then cur c
  else sub (cur c) (off c) (avail c).

Lemma first_chunk_spec c : to_list (first_chunk c) = skipn (to_nat (off c)) (to_list (cur c)).
Proof.
  destruct (view_avail c) as [_ L]. unfold first_chunk.
  destruct (andb (off c =? 0) (length (cur c) =? avail c)) eqn:E.
  - apply andb_prop in E as [E1 _]. rewrite eqb_nat, to_nat_0 in E1.
    apply Nat.eqb_eq in E1. rewrite E1. reflexivity.
  - rewrite sub_nat, firstn_all2; [reflexivity|]. lia.
Qed.

(** The contents of a cursor as a list of chunks: only the current chunk is copied, if
    it is not read from its start. *)
Definition chunks (c : cursor) : list string := first_chunk c :: rest c.

Lemma chunks_spec c : chunks_view (chunks c) = view c.
Proof. unfold chunks. rewrite chunks_view_cons, first_chunk_spec. reflexivity. Qed.

(** [take_chunks n c] is the list of chunks of the next [n] bytes, and the cursor after
    them: unlike [take], it does not concatenate them, which would allocate a string of
    [n] bytes. *)
Definition take_chunks (n : int) (c : cursor) : option (list string * cursor) :=
  match split n c with
  | Some (p, c') => Some (chunks p, c')
  | None => None
  end.

Lemma take_chunks_spec n c :
  match take_chunks n c with
  | Some (l, c') =>
    chunks_view l = firstn (to_nat n) (view c) /\ view c' = skipn (to_nat n) (view c) /\
    (to_nat n <= List.length (view c))%nat
  | None => (List.length (view c) < to_nat n)%nat
  end.
Proof.
  unfold take_chunks. pose proof (split_spec n c) as S.
  destruct (split n c) as [[p c']|]; [|exact S].
  rewrite chunks_spec. exact S.
Qed.

(** The contents of a cursor as a single primitive string (without copy if it is a
    whole chunk). *)
Definition flatten (c : cursor) : string := fold_left cat (rest c) (first_chunk c).

(** The bound on the length of strings, in [Z]: in [nat], it is too large a number. *)
Notation fits l := (Z.of_nat (List.length l) <= 16777211)%Z.

Lemma cat_list s1 s2 :
  fits (to_list s1 ++ to_list s2) -> to_list (cat s1 s2) = to_list s1 ++ to_list s2.
Proof.
  intros H. rewrite cat_nat, firstn_all2; [reflexivity|].
  pose proof max_length_value. int_lia.
Qed.

Lemma fold_cat_spec l s :
  fits (to_list s ++ chunks_view l) -> to_list (fold_left cat l s) = to_list s ++ chunks_view l.
Proof.
  revert s. induction l as [|s' l IH]; intros s H; simpl.
  - rewrite app_nil_r. reflexivity.
  - rewrite chunks_view_cons in *. rewrite !length_app in H. rewrite IH, cat_list, app_assoc.
    + reflexivity.
    + rewrite length_app. lia.
    + rewrite cat_list, !length_app by (rewrite length_app; lia). lia.
Qed.

Lemma flatten_spec c : fits (view c) -> to_list (flatten c) = view c.
Proof.
  intros H. unfold flatten. rewrite fold_cat_spec, first_chunk_spec; [reflexivity|].
  rewrite first_chunk_spec. exact H.
Qed.

(** [take n c] is the string of the next [n] bytes and the cursor after them. Strings
    longer than [max_length] are refused. *)
Definition take (n : int) (c : cursor) : option (string * cursor) :=
  if max_length <? n then None
  else
    match split n c with
    | Some (p, c') => Some (flatten p, c')
    | None => None
    end.

Lemma take_spec n c :
  match take n c with
  | Some (s, c') =>
    to_list s = firstn (to_nat n) (view c) /\ view c' = skipn (to_nat n) (view c) /\
    (to_nat n <= List.length (view c))%nat
  | None => (16777211 < to_Z n)%Z \/ (List.length (view c) < to_nat n)%nat
  end.
Proof.
  unfold take. pose proof max_length_value. destruct (ltbP max_length n); [left; lia|].
  pose proof (split_spec n c) as S. destruct (split n c) as [[p c']|]; [|right; exact S].
  destruct S as (S1 & S2 & S3). rewrite flatten_spec, S1.
  - repeat split; assumption.
  - rewrite S1, length_firstn. int_lia.
Qed.
