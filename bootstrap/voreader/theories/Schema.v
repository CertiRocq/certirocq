(** * Schemas of marshalled values

    The schemas of the values of .vo files, as in checker/values.ml of Rocq, and the
    validation of a heap graph against them, as in checker/validate.ml.

    The schemas are cyclic: they are a table of kinds ([Schemas.schemas], generated from
    values.ml), which refer to each other by their index. [Annot] is erased, [List] and
    [Opt] are the sums that validate.ml checks them as.

    Validation follows the fields of the heap from the root, and checks each pair of a
    schema and a value it reaches. Its specification ([valid]) is coinductive, as
    validate.ml, which records the schemas a pointer has been checked against before
    checking its fields, so that cyclic values are accepted: a set of pairs that contains
    the root, each of which passes its local check ([check]) with fields in the set. The
    validator ([validate]) is a loop over a worklist, with the same memo of the pairs
    seen, so that each block is checked at most once against each schema. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString Inverse_Image.
From CertiRocq.VoReader Require Import Run IntMap Marshal.
Import ListNotations.

Local Open Scope uint63_scope.

Inductive kind : Type :=
| KAny                                     (** not checked *)
| KFail (name : string)                    (** never valid *)
| KTuple (name : string) (fields : list int)
    (** a block of these fields (of any tag) *)
| KSum (name : string) (consts : int) (ctors : list (list int))
    (** a constant constructor [0 <= i < consts], or a block whose tag is the index of
        its constructor in [ctors], with its fields *)
| KArray (elem : int)                      (** a block of any size *)
| KInt
| KString
| KInt64
| KFloat64.

(** ** Local checks *)

(** What validate.ml sees of a value: blocks of size 0 are atoms, the other ones are
    pointers to the heap. *)
Inductive view : Type :=
| VInt (i : int)
| VBlock (tag : int) (fields : list data)
| VString
| VDouble
| VInt64.

Section Check.

  Context {S : Type} (M : int -> option (obj_ S)).

  Definition view_of (d : data) : option view :=
    match d with
    | DInt i => Some (VInt i)
    | DAtom tag => Some (VBlock tag [])
    | DPtr p =>
      match M p with
      | None => None
      | Some (OBlock tag fs) => Some (VBlock tag fs)
      | Some (OString _) => Some VString
      | Some (ODouble _) => Some VDouble
      | Some (OInt64 _) => Some VInt64
      end
    end.

End Check.

(** The fields to check, in reverse order (tail-recursively) *)
Fixpoint zip_rev (vs : list int) (fs : list data) (acc : list (int * data)) :
  option (list (int * data)) :=
  match vs, fs with
  | [], [] => Some acc
  | v :: vs, f :: fs => zip_rev vs fs ((v, f) :: acc)
  | _, _ => None
  end.

Fixpoint map_rev (v : int) (fs : list data) (acc : list (int * data)) : list (int * data) :=
  match fs with
  | [] => acc
  | f :: fs => map_rev v fs ((v, f) :: acc)
  end.

Fixpoint nth_int {A} (i : int) (l : list A) : option A :=
  match l with
  | [] => None
  | x :: l => if i =? 0 then Some x else nth_int (i - 1) l
  end.

(** The tag of strings, and the greatest tag of blocks with fields (no_scan_tag) *)
Definition string_tag : int := 252.
Definition no_scan_tag : int := 251.

(** [val_tuple] of validate.ml *)
Definition check_tuple (vs : list int) (w : view) : option (list (int * data)) :=
  match w with
  | VBlock tag fs => if tag <=? no_scan_tag then zip_rev vs fs [] else None
  | _ => None
  end.

(** The local check of a value against a kind: [None] if it fails, otherwise the fields
    to check, with their schemas. *)
Definition check_kind (k : kind) (w : view) : option (list (int * data)) :=
  match k with
  | KAny => Some []
  | KFail _ => None
  | KTuple _ vs => check_tuple vs w
  | KSum _ cc vvs =>
    match w with
    | VInt i => if i <? cc then Some [] else None
    | VBlock tag _ =>
      if tag <=? no_scan_tag then
        match nth_int tag vvs with Some vs => check_tuple vs w | None => None end
      else None
    | _ => None
    end
  | KArray v =>
    match w with
    | VBlock tag fs => if tag <=? no_scan_tag then Some (map_rev v fs []) else None
    | _ => None
    end
  | KInt => match w with VInt _ => Some [] | _ => None end
  | KString =>
    match w with
    | VString => Some []
    | VBlock tag _ => if tag =? string_tag then Some [] else None
    | _ => None
    end
  | KInt64 => match w with VInt64 => Some [] | _ => None end
  | KFloat64 => match w with VDouble => Some [] | _ => None end
  end.

Section Valid.

  Context (tab : int -> option kind) {S : Type} (M : int -> option (obj_ S)).

  (** The check of [d] against the schema [v] *)
  Definition check (v : int) (d : data) : option (list (int * data)) :=
    match tab v, view_of M d with
    | Some k, Some w => check_kind k w
    | _, _ => None
    end.

  (** A set of pairs of a schema and a value, closed by the local checks *)
  Definition closed (P : int -> data -> Prop) : Prop :=
    forall v d, P v d ->
      exists ch, check v d = Some ch /\ Forall (fun c => P (fst c) (snd c)) ch.

  Definition valid (v : int) (d : data) : Prop :=
    exists P, P v d /\ closed P.

End Valid.

(** ** The validator *)

Inductive vresult : Type :=
| Valid
| Invalid (v : int) (d : data).   (** the first pair that fails its check *)

(** The schemas checked against each pointer *)
Definition memo := tree (list int).

Definition seen_at (seen : memo) (p : int) : list int :=
  match get seen p with Some l => l | None => [] end.

Definition vstate : Type := list (int * data) * memo.

Section Validator.

  (** The table of schemas, of [ntab] entries, and the heap, of [n] objects *)
  Context (tab : int -> option kind) (ntab : int) {S : Type} (M : int -> option (obj_ S))
    (n : int).

  Definition vstep (s : vstate) : vstate + vresult :=
    let '(work, seen) := s in
    match work with
    | [] => inr Valid
    | (v, d) :: work =>
      match d with
      | DPtr p =>
        let l := seen_at seen p in
        if existsb (PrimInt63.eqb v) l then inl (work, seen)
        else if (p <? n) && (v <? ntab) then
          match check tab M v d with
          | Some ch => inl (rev_append ch work, set seen p (v :: l))
          | None => inr (Invalid v d)
          end
        else inr (Invalid v d)
      | _ =>
        match check tab M v d with
        | Some ch => inl (rev_append ch work, seen)
        | None => inr (Invalid v d)
        end
      end
    end.

  (** The measure: the pairs of a pointer and a schema not seen yet, then the length of
      the worklist. Only the proofs compute it. *)
  Definition pairs : list (int * int) :=
    list_prod (map (fun i => of_Z (Z.of_nat i)) (seq 0 (Z.to_nat (to_Z n))))
              (map (fun i => of_Z (Z.of_nat i)) (seq 0 (Z.to_nat (to_Z ntab)))).

  Definition unseen (seen : memo) (pv : int * int) : bool :=
    negb (existsb (PrimInt63.eqb (snd pv)) (seen_at seen (fst pv))).

  Definition vmeasure (s : vstate) : nat * nat :=
    (List.length (filter (unseen (snd s)) pairs), List.length (fst s)).

  Lemma zip_rev_nil vs ch : zip_rev vs [] [] = Some ch -> ch = [].
  Proof. destruct vs; simpl; congruence. Qed.

  Lemma check_atom v d ch :
    match d with DPtr _ => False | _ => True end -> check tab M v d = Some ch -> ch = [].
  Proof.
    unfold check. destruct (tab v) as [k|]; [|discriminate].
    destruct d as [i|p|tag]; try contradiction; intros _; simpl;
      destruct k; simpl; try discriminate;
      repeat match goal with
      | |- (if ?b then _ else _) = _ -> _ => destruct b
      | |- match ?x with _ => _ end = _ -> _ => destruct x
      | |- zip_rev _ [] [] = _ -> _ => apply zip_rev_nil
      end; simpl; congruence.
  Qed.

  Lemma filter_length_lt {A} (f g : A -> bool) l :
    (forall x, In x l -> g x = true -> f x = true) ->
    (exists x, In x l /\ f x = true /\ g x = false) ->
    (List.length (filter g l) < List.length (filter f l))%nat.
  Proof.
    induction l as [|a l IH]; intros Hle [x [Hin [Hf Hg]]]; [destruct Hin|].
    assert (Hle' : forall x, In x l -> g x = true -> f x = true) by (intros; apply Hle; auto with datatypes).
    assert (Hmono : (List.length (filter g l) <= List.length (filter f l))%nat).
    { clear -Hle'. induction l as [|b l IH]; simpl; [lia|].
      specialize (Hle' b) as Hb. destruct (g b) eqn:G, (f b) eqn:F; simpl.
      - apply le_n_S, IH. intros; apply Hle'; auto with datatypes.
      - discriminate (Hb (or_introl eq_refl) eq_refl).
      - apply le_S, IH. intros; apply Hle'; auto with datatypes.
      - apply IH. intros; apply Hle'; auto with datatypes. }
    simpl. destruct Hin as [<-|Hin].
    - rewrite Hf, Hg. simpl. lia.
    - specialize (Hle a (or_introl eq_refl)).
      destruct (g a) eqn:G; [rewrite (Hle eq_refl)|destruct (f a)]; simpl;
        try apply -> Nat.succ_lt_mono; try apply IH; eauto with datatypes; lia.
  Qed.

  Lemma in_seq_int (i m : int) :
    (to_Z i < to_Z m)%Z -> In i (map (fun j => of_Z (Z.of_nat j)) (seq 0 (Z.to_nat (to_Z m)))).
  Proof.
    intros H. apply in_map_iff. exists (Z.to_nat (to_Z i)). split.
    - rewrite Z2Nat.id by (generalize (to_Z_bounded i); lia). apply of_to_Z.
    - apply in_seq. generalize (to_Z_bounded i); lia.
  Qed.

  Lemma seen_at_set seen p q l :
    seen_at (set seen p l) q = if PrimInt63.eqb p q then l else seen_at seen q.
  Proof.
    unfold seen_at. destruct (PrimInt63.eqb p q) eqn:E.
    - apply eqb_spec in E. subst. rewrite gss. reflexivity.
    - rewrite gso; [reflexivity|]. intros ->. rewrite eqb_refl in E. discriminate.
  Qed.

  Lemma vstep_decreases s s' : vstep s = inl s' -> lex2 (vmeasure s') (vmeasure s).
  Proof.
    destruct s as [work seen]. unfold vstep, vmeasure, lex2; simpl.
    destruct work as [|[v d] work]; [discriminate|].
    assert (Hsame : forall ch, check tab M v d = Some ch ->
      match d with DPtr _ => False | _ => True end ->
      @inl _ vresult (rev_append ch work, seen) = inl s' -> lex2 (vmeasure s') (vmeasure (((v, d) :: work), seen))).
    { intros ch C A [= <-]. apply check_atom in C; [|exact A]. subst ch.
      unfold lex2, vmeasure; simpl. right. split; [reflexivity|lia]. }
    destruct d as [i|p|tag].
    - destruct (check tab M v (DInt i)) eqn:C; [|discriminate]. exact (Hsame _ eq_refl I).
    - destruct (existsb (PrimInt63.eqb v) (seen_at seen p)) eqn:E.
      { intros [= <-]. simpl. right. split; [reflexivity|lia]. }
      destruct (p <? n) eqn:Hp; [|discriminate]. destruct (v <? ntab) eqn:Hv; [|discriminate].
      simpl. destruct (check tab M v (DPtr p)); [|discriminate]. intros [= <-]. simpl.
      left. apply filter_length_lt.
      + intros [q w] _. unfold unseen; simpl. rewrite seen_at_set.
        destruct (PrimInt63.eqb p q) eqn:Epq; [|tauto].
        apply eqb_spec in Epq. subst q. simpl. rewrite negb_true_iff, orb_false_iff.
        intros [_ H]. rewrite H. reflexivity.
      + exists (p, v). split; [|split].
        * apply in_prod; apply in_seq_int; [apply ltb_spec in Hp|apply ltb_spec in Hv]; assumption.
        * unfold unseen; simpl. rewrite E. reflexivity.
        * unfold unseen; simpl. rewrite seen_at_set, eqb_refl. simpl. rewrite eqb_refl. reflexivity.
    - destruct (check tab M v (DAtom tag)) eqn:C; [|discriminate]. exact (Hsame _ eq_refl I).
  Qed.

  Definition vrun : vstate -> vresult :=
    run_wf (fun s' s => lex2 (vmeasure s') (vmeasure s))
      (wf_inverse_image _ _ lex2 vmeasure lex2_wf) vstep vstep_decreases.

  (** The validation of [d] against the schema [v] *)
  Definition validate (v : int) (d : data) : vresult := vrun ([(v, d)], Leaf).

End Validator.

(** The table of schemas, as a map. The insertion is a parameter of the loop, so that the
    proofs about it do not make the kernel unfold [set] on unknown keys. *)
Fixpoint table_aux {A} (setf : tree A -> int -> A -> tree A) (i : int) (l : list A)
  (t : tree A) : tree A :=
  match l with
  | [] => t
  | k :: l => table_aux setf (i + 1) l (setf t i k)
  end.

Definition table (l : list kind) : tree kind := table_aux set 0 l Leaf.
