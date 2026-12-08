(** * Correctness of the validator

    [validate] answers [Valid] exactly when the value is [valid] for the schema, when the
    pointers of the heap and the indices of the table are below their bounds: as they
    are for the heaps of the parser and the table of the schemas of .vo files
    ([validate_parse_correct]). *)

From Stdlib Require Import Bool ZArith Lia List Uint63.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal MarshalCorrect Schema Schemas.
Import ListNotations.

Local Open Scope uint63_scope.

(** The checks do not look at the contents of the strings: they are the same on the heap
    of the parser and on the heap of the specification. *)
Lemma check_aget tab h v d : check tab (get h) v d = check tab (aget h) v d.
Proof.
  unfold check, view_of, aget, hobj, heap in *. destruct (tab v); [|reflexivity].
  destruct d as [i|p|tag]; try reflexivity.
  destruct (get h p) as [[]|]; reflexivity.
Qed.

Lemma valid_aget tab h v d : valid tab (get h) v d <-> valid tab (aget h) v d.
Proof.
  unfold valid, closed. split; intros [P [H C]]; exists P; split; try assumption;
    intros v' d' H'; destruct (C v' d' H') as [ch [E F]]; exists ch;
    rewrite ?check_aget in *; rewrite <- ?check_aget in *; auto.
Qed.

Lemma in_rev_append {A} (x : A) l l' : In x (rev_append l l') <-> In x l \/ In x l'.
Proof. rewrite rev_append_rev, in_app_iff, <- in_rev. reflexivity. Qed.

Section Correct.

  Context (tab : int -> option kind) (ntab : int) {S : Type} (M : int -> option (obj_ S))
    (n : int).

  Definition seen_mem (seen : memo) (p v : int) : Prop :=
    existsb (PrimInt63.eqb v) (seen_at seen p) = true.

  Lemma seen_mem_set seen p v p' v' :
    seen_mem (set seen p (v :: seen_at seen p)) p' v' <->
    (p' = p /\ v' = v) \/ seen_mem seen p' v'.
  Proof.
    unfold seen_mem. rewrite seen_at_set.
    destruct (PrimInt63.eqb p p') eqn:E.
    - apply eqb_spec in E. subst p'. simpl. rewrite orb_true_iff, eqb_spec. intuition.
    - split; [tauto|]. intros [[-> _]|H]; [|exact H]. rewrite eqb_refl in E. discriminate.
  Qed.

  (** ** Soundness *)

  (** The pairs known to be valid: the pointers seen, the other values whose check
      passed (with no fields). *)
  Definition good (seen : memo) (c : int * data) : Prop :=
    match snd c with
    | DPtr p => seen_mem seen p (fst c)
    | _ => check tab M (fst c) (snd c) = Some []
    end.

  (** The pairs to check, or known to be valid *)
  Definition covered (s : vstate) (c : int * data) : Prop := In c (fst s) \/ good (snd s) c.

  Definition sinv (s : vstate) : Prop :=
    forall p v, seen_mem (snd s) p v ->
      exists ch, check tab M v (DPtr p) = Some ch /\ Forall (covered s) ch.

  Lemma vstep_covered s s' c : vstep tab ntab M n s = inl s' -> covered s c -> covered s' c.
  Proof.
    destruct s as [work seen]. unfold vstep, covered, good; simpl.
    destruct work as [|[v d] work]; [discriminate|].
    destruct d as [i|p|tag].
    1,3: destruct (check tab M v _) eqn:C; [|discriminate]; intros [= <-]; simpl;
      rewrite in_rev_append; intros [[<-|H]|H]; simpl; auto;
      right; rewrite C; f_equal; (eapply check_atom; [|exact C]); exact I.
    destruct (existsb (PrimInt63.eqb v) (seen_at seen p)) eqn:E.
    { intros [= <-]. simpl. intros [[<-|H]|H]; auto. }
    destruct ((p <? n) && (v <? ntab)); [|discriminate].
    destruct (check tab M v (DPtr p)) eqn:C; [|discriminate]. intros [= <-]. simpl.
    rewrite in_rev_append. destruct c as [v' d'].
    intros [[[= <- <-]|H]|H]; simpl in *.
    - right. apply seen_mem_set. auto.
    - auto.
    - right. destruct d'; try exact H. apply seen_mem_set. auto.
  Qed.

  Lemma vstep_sinv s s' : vstep tab ntab M n s = inl s' -> sinv s -> sinv s'.
  Proof.
    intros St I. pose proof (fun c => vstep_covered s s' c St) as Cov.
    revert St. destruct s as [work seen]. unfold vstep, sinv in *; simpl in *.
    destruct work as [|[v d] work]; [discriminate|].
    assert (Old : forall seen', snd s' = seen' ->
      (forall p v, seen_mem seen' p v -> seen_mem seen p v) ->
      forall p v, seen_mem seen' p v ->
      exists ch, check tab M v (DPtr p) = Some ch /\ Forall (covered s') ch).
    { intros seen' <- Hs p' v' H. destruct (I p' v' (Hs _ _ H)) as [ch [C F]].
      exists ch. split; [exact C|]. eapply Forall_impl; [|exact F]. apply Cov. }
    destruct d as [i|p|tag].
    1,3: destruct (check tab M v _); [|discriminate]; intros [= <-]; apply (Old seen); auto.
    destruct (existsb (PrimInt63.eqb v) (seen_at seen p)) eqn:E.
    { intros [= <-]. apply (Old seen); auto. }
    destruct ((p <? n) && (v <? ntab)); [|discriminate].
    destruct (check tab M v (DPtr p)) as [ch|] eqn:C; [|discriminate]. intros [= <-].
    simpl. intros p' v' H. apply seen_mem_set in H as [[-> ->]|H].
    - exists ch. split; [exact C|]. apply Forall_forall. intros c Hc.
      left. simpl. apply in_rev_append. auto.
    - destruct (I p' v' H) as [ch' [C' F]]. exists ch'. split; [exact C'|].
      eapply Forall_impl; [|exact F]. intros c. apply Cov.
  Qed.

  Theorem validate_sound v d : validate tab ntab M n v d = Valid -> valid tab M v d.
  Proof.
    unfold validate, vrun.
    set (s0 := ([(v, d)], @Leaf (list int))).
    assert (I0 : sinv s0) by (intros p v' H; discriminate H).
    assert (R0 : covered s0 (v, d)) by (left; left; reflexivity).
    revert I0 R0. generalize s0. clear s0. intros s0.
    apply (run_wf_ind _ _ (vstep tab ntab M n) _
      (fun s r => sinv s -> covered s (v, d) -> r = Valid -> valid tab M v d)).
    - intros [work seen] r St I R ->. destruct work as [|[]]; simpl in St.
      2: { destruct d0; repeat match type of St with
           | context [if ?b then _ else _] => destruct b
           | context [match ?x with _ => _ end] => destruct x
           end; discriminate. }
      exists (fun v d => good seen (v, d)). split.
      + destruct R as [[]|R]. exact R.
      + intros v' d' G. unfold good in G; simpl in G. destruct d' as [i|p|tag].
        1,3: exists []; split; [exact G|constructor].
        destruct (I p v' G) as [ch [C F]]. exists ch. split; [exact C|].
        eapply Forall_impl; [|exact F]. intros [] [[]|H]. exact H.
    - intros s s' St IH I R. apply IH.
      + eapply vstep_sinv; eassumption.
      + eapply vstep_covered; eassumption.
  Qed.

  (** ** Completeness *)

  Hypothesis heap_bound : forall p o, M p = Some o -> (to_Z p < to_Z n)%Z.
  Hypothesis table_bound : forall v k, tab v = Some k -> (to_Z v < to_Z ntab)%Z.

  Lemma check_bounds v p ch :
    check tab M v (DPtr p) = Some ch -> (p <? n) && (v <? ntab) = true.
  Proof.
    unfold check. destruct (tab v) as [k|] eqn:T; [|discriminate].
    simpl. destruct (M p) as [o|] eqn:Mp; [|discriminate]. intros _.
    apply andb_true_iff. split; apply ltb_spec; eauto.
  Qed.

  Section Closed.

    Context (P : int -> data -> Prop) (C : closed tab M P).

    Definition cinv (s : vstate) : Prop :=
      Forall (fun c => P (fst c) (snd c)) (fst s) /\
      (forall p v, seen_mem (snd s) p v -> P v (DPtr p)).

    Lemma vstep_cinv s s' : vstep tab ntab M n s = inl s' -> cinv s -> cinv s'.
    Proof.
      intros St [W Sn]. destruct s as [work seen]. simpl in W, Sn.
      destruct work as [|[v d] work]; [discriminate|].
      apply Forall_cons_iff in W as [Hc W]. simpl in Hc.
      destruct (C v d Hc) as [ch [Ch F]].
      assert (Fw : Forall (fun c => P (fst c) (snd c)) (rev_append ch work)).
      { rewrite rev_append_rev. apply Forall_app. split; [apply Forall_rev|]; assumption. }
      simpl in St. destruct d as [i|p|tag].
      - rewrite Ch in St. injection St as <-. split; assumption.
      - destruct (existsb (PrimInt63.eqb v) (seen_at seen p)).
        { injection St as <-. split; assumption. }
        rewrite (check_bounds _ _ _ Ch), Ch in St. injection St as <-. split; [exact Fw|].
        simpl. intros p' v' H. apply seen_mem_set in H as [[-> ->]|H]; auto.
      - rewrite Ch in St. injection St as <-. split; assumption.
    Qed.

    Lemma vstep_cinv_stop s r : vstep tab ntab M n s = inr r -> cinv s -> r = Valid.
    Proof.
      intros St [W Sn]. destruct s as [work seen]. simpl in W, Sn.
      destruct work as [|[v d] work]; simpl in St; [congruence|].
      apply Forall_cons_iff in W as [Hc _]. simpl in Hc.
      destruct (C v d Hc) as [ch [Ch _]].
      destruct d as [i|p|tag].
      - rewrite Ch in St. discriminate.
      - destruct (existsb (PrimInt63.eqb v) (seen_at seen p)); [discriminate|].
        rewrite (check_bounds _ _ _ Ch), Ch in St. discriminate.
      - rewrite Ch in St. discriminate.
    Qed.

  End Closed.

  Lemma cinv_init P v d : P v d -> cinv P ([(v, d)], Leaf).
  Proof. intros H0. split; [repeat constructor; exact H0|]. intros p v' H; discriminate H. Qed.

  Lemma validate_closed P (C : closed tab M P) v d :
    P v d -> validate tab ntab M n v d = Valid.
  Proof.
    intros H0. unfold validate, vrun. generalize (cinv_init P v d H0).
    generalize ([(v, d)], @Leaf (list int)). intros s0.
    apply (run_wf_ind _ _ (vstep tab ntab M n) _ (fun s r => cinv P s -> r = Valid)).
    - intros s r St I. exact (vstep_cinv_stop P C s r St I).
    - intros s s' St IH I. exact (IH (vstep_cinv P C s s' St I)).
  Qed.

  Theorem validate_complete v d : valid tab M v d -> validate tab ntab M n v d = Valid.
  Proof. intros [P [H0 C]]. exact (validate_closed P C v d H0). Qed.

End Correct.

(** ** The table of schemas *)

Lemma table_aux_bound {A} (setf : tree A -> int -> A -> tree A)
  (Hset : forall t i x j, i <> j -> get (setf t i x) j = get t j) (i : int) l t v k :
  (to_Z i + Z.of_nat (List.length l) < wB)%Z ->
  get (table_aux setf i l t) v = Some k ->
  get t v = Some k \/ (to_Z i <= to_Z v < to_Z i + Z.of_nat (List.length l))%Z.
Proof.
  revert i t. induction l as [|k' l IH]; intros i t B G; [auto|].
  cbn [table_aux] in G. rewrite length_cons, Nat2Z.inj_succ in *.
  assert (Hi : to_Z (i + 1) = (to_Z i + 1)%Z).
  { rewrite add_spec, Z.mod_small; [reflexivity|]. rewrite to_Z_1.
    generalize (to_Z_bounded i). lia. }
  apply IH in G; [|rewrite Hi; lia]. clear IH B.
  rewrite Hi in G. destruct G as [G|G]; [|right; lia].
  destruct (PrimInt63.eqb i v) eqn:E.
  - apply eqb_spec in E. subst. right. lia.
  - left. rewrite Hset in G; [exact G|]. intros ->. rewrite eqb_refl in E. discriminate.
Qed.

Lemma table_bound l v k :
  (Z.of_nat (List.length l) < wB)%Z ->
  get (table l) v = Some k -> (to_Z v < Z.of_nat (List.length l))%Z.
Proof.
  intros B G. apply (table_aux_bound set (fun t i x j => gso t i j x)) in G;
    [|rewrite to_Z_0; lia].
  rewrite gempty, to_Z_0 in G. destruct G as [G|G]; [discriminate|lia].
Qed.

(** ** The schemas of .vo files, on the values of the parser *)

Lemma nschemas_length : to_Z nschemas = Z.of_nat (List.length schemas).
Proof. vm_compute. reflexivity. Qed.

(* Small steps: as a single proof, the kernel gets lost in the conversion of the table *)
Lemma schemas_length_bound : (Z.of_nat (List.length schemas) < wB)%Z.
Proof. rewrite <- nschemas_length. apply to_Z_bounded. Qed.

Lemma table_schemas_bound v k :
  get (table schemas) v = Some k -> (to_Z v < Z.of_nat (List.length schemas))%Z.
Proof. apply table_bound, schemas_length_bound. Qed.

Lemma schema_table_bound v k : get schema_table v = Some k -> (to_Z v < to_Z nschemas)%Z.
Proof. rewrite nschemas_length. apply table_schemas_bound. Qed.

Theorem validate_parse_correct c root h n v :
  parse c = Some (root, h, n) ->
  validate (get schema_table) nschemas (get h) n v root = Valid <->
  valid (get schema_table) (aget h) v root.
Proof.
  intros P. rewrite <- valid_aget. split; [apply validate_sound|].
  apply validate_complete; [|apply schema_table_bound].
  intros p o G. apply (parse_domain _ _ _ _ P). unfold aget. rewrite G. discriminate.
Qed.
