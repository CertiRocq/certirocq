(** * Soundness of typed decoding

    What the decoders of Decode.v return is represented by the data they decode, in the
    heap of the specification: [dec_X ... d = Some x -> rep (aget h) d (enc_X x)]
    ([osound]). The decoders that thread the memo of terms keep it sound: the terms
    it maps pointers to are represented by them ([csound]). The main theorems are
    [dec_opaque_table_correct] and [dec_library_correct]. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import IntMap Cursor Marshal OValue Kernel Decode.
Import ListNotations.

Local Open Scope uint63_scope.

(** Destructs the decoding that succeeded in the hypotheses *)
(** Evaluates the comparisons of literals *)
Ltac eval_cmp H :=
  match type of H with
  | context [?op ?a ?b] =>
    match op with PrimInt63.eqb => idtac | PrimInt63.ltb => idtac | PrimInt63.leb => idtac end;
    let v := eval vm_compute in (op a b) in
    match v with
    | true => change (op a b) with true in H
    | false => change (op a b) with false in H
    end
  end.

Ltac crush :=
  repeat match goal with
  | H : _ |- _ => eval_cmp H
  | H : Some _ = Some _ |- _ => injection H as H
  | H : (_, _) = (_, _) |- _ => injection H as H ?
  | H : _ = _ |- _ => discriminate H
  | H : ?x = ?x |- _ => clear H
  | H : match ?c with _ => _ end = Some _ |- _ =>
    let E := fresh "E" in destruct c eqn:E; try discriminate H
  | H : (match ?c with _ => _ end) _ = Some _ |- _ =>
    let E := fresh "E" in destruct c eqn:E; cbv beta in H; try discriminate H
  | H : (if ?b then _ else _) = Some _ |- _ =>
    let E := fresh "E" in destruct b eqn:E; try discriminate H
  | H : (?i =? ?j) = true |- _ => apply eqb_correct in H; try subst i
  | H : _ = ?x |- _ => is_var x; subst x
  | H : ?x = _ |- _ => is_var x; subst x
  end.

Section Sound.

  Context (h : heap).

  Notation M := (aget h).

  Lemma rep_nil_inv vs : Forall2 (rep M) [] vs -> vs = [].
  Proof. intros F; inversion F; reflexivity. Qed.

  Lemma block_rep d tag fs vs :
    block h d = Some (tag, fs) -> Forall2 (rep M) fs vs -> rep M d (VBlock tag vs).
  Proof.
    unfold block. destruct d as [i|p|t]; intros B F.
    - discriminate.
    - destruct (get h p) as [[]|] eqn:G; try discriminate. injection B as <- <-.
      eapply rep_block; [|exact F]. unfold aget. rewrite G. reflexivity.
    - injection B as <- <-. apply rep_nil_inv in F. subst. constructor.
  Qed.

  Lemma fields_rep tag d fs vs :
    fields h tag d = Some fs -> Forall2 (rep M) fs vs -> rep M d (VBlock tag vs).
  Proof.
    unfold fields. intros B F. crush.
    eapply block_rep; eassumption.
  Qed.

  Lemma tuple_rep n d fs vs :
    tuple h n d = Some fs -> Forall2 (rep M) fs vs -> rep M d (VBlock 0 vs).
  Proof. unfold tuple. intros B F. crush. eapply fields_rep; eassumption. Qed.

  (** A decoder is sound when what it returns is represented by what it decodes *)
  Definition osound {A} (enc : A -> oval) (dec : data -> option A) : Prop :=
    forall d x, dec d = Some x -> rep M d (enc x).

  Lemma dec_int_sound : osound enc_int dec_int.
  Proof. intros [] x D; unfold dec_int in D; crush; constructor. Qed.

  Lemma dec_enum_spec n d i : dec_enum n d = Some i -> d = DInt i /\ (to_Z i < to_Z n)%Z.
  Proof.
    unfold dec_enum, dec_int. destruct d as [j| |]; try discriminate.
    destruct (j <? n) eqn:L; try discriminate. intros [= <-].
    split; [reflexivity|]. apply ltb_spec, L.
  Qed.

  Lemma lt2 i : (to_Z i < 2)%Z -> i = 0 \/ i = 1.
  Proof.
    intros H. generalize (to_Z_bounded i). intros.
    destruct (Z.eq_dec (to_Z i) 0); [left|right]; apply to_Z_inj; rewrite ?to_Z_0, ?to_Z_1; lia.
  Qed.

  Lemma lt1 i : (to_Z i < 1)%Z -> i = 0.
  Proof. intros H. generalize (to_Z_bounded i). intros. apply to_Z_inj. rewrite to_Z_0. lia. Qed.

  Lemma dec_bool_sound : osound enc_bool dec_bool.
  Proof.
    intros d b D. unfold dec_bool in D. destruct (dec_enum 2 d) eqn:E; try discriminate.
    injection D as <-. apply dec_enum_spec in E as [-> L].
    destruct (lt2 i L) as [-> | ->]; cbn; constructor.
  Qed.

  Lemma dec_unit_sound : osound (fun _ => enc_unit) dec_unit.
  Proof.
    intros d u D. unfold dec_unit in D. destruct (dec_enum 1 d) eqn:E; try discriminate.
    apply dec_enum_spec in E as [-> L]. rewrite (lt1 i L). constructor.
  Qed.

  (** Strings *)

  Lemma length_bound s : (to_Z (length s) <= to_Z max_length)%Z.
  Proof.
    pose proof (length_spec s) as L. pose proof (to_list_length s) as B.
    rewrite <- L in B. apply Z2Nat.inj_le in B; try apply to_Z_bounded. exact B.
  Qed.

  Lemma max_length_small : (to_Z max_length < 2 ^ 25)%Z.
  Proof. vm_compute. reflexivity. Qed.

  Lemma cat_chunks_spec ss acc s :
    cat_chunks ss acc = Some s -> to_list s = to_list acc ++ chunks_view ss.
  Proof.
    revert acc. induction ss as [|s' ss IH]; intros acc C; simpl in C.
    - injection C as <-. rewrite chunks_view_nil, app_nil_r. reflexivity.
    - destruct (length acc + length s' <=? max_length) eqn:E; try discriminate.
      rewrite (IH _ C), chunks_view_cons, app_assoc. f_equal.
      rewrite cat_spec, firstn_all2; [reflexivity|].
      pose proof (length_bound acc). pose proof (length_bound s').
      pose proof max_length_small.
      pose proof (to_Z_bounded (length acc)). pose proof (to_Z_bounded (length s')).
      apply leb_spec in E. rewrite add_spec, Z.mod_small in E
        by (unfold wB, digits; simpl Z.of_nat; lia).
      rewrite length_app, <- !length_spec, <- Z2Nat.inj_add by lia.
      apply Z2Nat.inj_le; [lia|apply to_Z_bounded|exact E].
  Qed.

  Lemma to_list_empty : to_list ""%pstring = [].
  Proof. reflexivity. Qed.

  Lemma dec_string_sound : osound enc_string (dec_string h).
  Proof.
    intros [i|p|t] s D; unfold dec_string in D; try discriminate.
    destruct (get h p) as [[|ss| |]|] eqn:G; try discriminate.
    unfold enc_string. rewrite (cat_chunks_spec _ _ _ D), to_list_empty.
    apply rep_string. unfold aget. rewrite G. reflexivity.
  Qed.

  (** Options, pairs, arrays *)

  Lemma dec_option_sound {A} (enc : A -> oval) dec :
    osound enc dec -> osound (enc_option enc) (dec_option h dec).
  Proof.
    intros S d o D. unfold dec_option in D. destruct d as [i|p|t]; crush.
    1: constructor.
    all: try destruct l as [|x [|]]; crush; eapply fields_rep; [eassumption|];
      repeat constructor; apply S; assumption.
  Qed.

  Lemma dec_pair_sound {A B} (f : A -> oval) (g : B -> oval) da db :
    osound f da -> osound g db -> osound (enc_pair f g) (dec_pair h da db).
  Proof.
    intros Sa Sb d [a b] D. unfold dec_pair in D. crush.
    try destruct l as [|x [|y [|]]]; crush.
    eapply fields_rep; [eassumption|]. repeat constructor; [apply Sa|apply Sb]; assumption.
  Qed.

  Lemma mapO_aux_spec {A B} (f : A -> option B) l acc r :
    mapO_aux f l acc = Some r ->
    exists l', r = rev acc ++ l' /\ Forall2 (fun a b => f a = Some b) l l'.
  Proof.
    revert acc. induction l as [|x l IH]; intros acc D; simpl in D; crush.
    - exists []. rewrite app_nil_r. split; [reflexivity|constructor].
    - destruct (IH _ D) as [l' [-> F]]. exists (b :: l'). simpl. rewrite <- app_assoc.
      split; [reflexivity|]. constructor; assumption.
  Qed.

  Lemma Forall2_map_r {A B C} (P : A -> C -> Prop) (f : B -> C) l l' :
    Forall2 (fun a b => P a (f b)) l l' -> Forall2 P l (map f l').
  Proof. induction 1; constructor; assumption. Qed.

  Lemma dec_array_sound {A} (enc : A -> oval) dec :
    osound enc dec -> osound (enc_array enc) (dec_array h dec).
  Proof.
    intros S d xs D. unfold dec_array in D. crush.
    destruct (mapO_aux_spec _ _ _ _ D) as [l' [-> F]]. simpl.
    eapply fields_rep; [eassumption|]. apply Forall2_map_r.
    eapply Forall2_impl; [|exact F]. intros. apply S. assumption.
  Qed.

  Lemma dec_list_aux_sound {A} (enc : A -> oval) dec :
    osound enc dec -> forall fuel d acc r, dec_list_aux h dec fuel d acc = Some r ->
    exists l', r = rev acc ++ l' /\ rep M d (enc_list enc l').
  Proof.
    intros S fuel. induction fuel as [|fuel IH]; intros d acc r D; simpl in D;
      destruct d as [i|p|t]; crush;
      try (exists []; rewrite app_nil_r; split; [reflexivity|constructor]).
    all: try destruct l as [|x [|tl [|]]]; crush.
    all: destruct (IH _ _ _ D) as [l' [-> R]]; exists (a :: l'); simpl;
      rewrite <- app_assoc; split; [reflexivity|].
    all: eapply fields_rep; [eassumption|]; repeat constructor; [apply S|]; assumption.
  Qed.

  Lemma dec_list_sound {A} (enc : A -> oval) dec fuel :
    osound enc dec -> osound (enc_list enc) (dec_list h dec fuel).
  Proof.
    intros S d l D. destruct (dec_list_aux_sound enc dec S fuel d [] l D) as [l' [-> R]].
    exact R.
  Qed.

  Lemma dec_set_sound {A} (enc : A -> oval) dec fuel :
    osound enc dec -> osound (enc_set enc) (dec_set h dec fuel).
  Proof.
    intros S. induction fuel as [|fuel IH]; intros d s D; simpl in D;
      destruct d as [i|p|t]; crush; try constructor.
    all: try destruct l as [|? [|? [|? [|? [|]]]]]; crush.
    all: eapply fields_rep; [eassumption|]; repeat constructor;
      [apply IH|apply S|apply IH]; assumption.
  Qed.

  Lemma dec_map_sound {K V} (f : K -> oval) (g : V -> oval) df dg fuel :
    osound f df -> osound g dg -> osound (enc_map f g) (dec_map h df dg fuel).
  Proof.
    intros Sf Sg. induction fuel as [|fuel IH]; intros d s D; simpl in D;
      destruct d as [i|p|t]; crush; try constructor.
    all: try destruct l as [|? [|? [|? [|? [|? [|]]]]]]; crush.
    all: eapply fields_rep; [eassumption|]; repeat constructor;
      [apply IH|apply Sf|apply Sg|apply IH]; assumption.
  Qed.

  (** ** Kernel values *)

  Lemma use_sound {A} (enc : A -> oval) dec d x :
    osound enc dec -> dec d = Some x -> rep M d (enc x).
  Proof. intros S D. exact (S d x D). Qed.

  (** For the pairs whose encoding is unfolded in the goal *)
  Lemma use_pair_sound {A B} (f : A -> oval) (g : B -> oval) da db d a b :
    osound f da -> osound g db -> dec_pair h da db d = Some (a, b) ->
    rep M d (VBlock 0 [f a; g b]).
  Proof. intros Sa Sb D. exact (dec_pair_sound f g da db Sa Sb d (a, b) D). Qed.

  Hint Resolve dec_int_sound dec_bool_sound dec_unit_sound dec_string_sound dec_option_sound
    dec_pair_sound dec_array_sound dec_list_sound dec_set_sound dec_map_sound : sound.

  (** Closes the goals of representation by the soundness of the decodings in the
      hypotheses *)
  Ltac finish :=
    repeat first
      [ assumption
      | match goal with
        | H : ?dec ?d = Some ?x |- rep _ ?d _ =>
          solve [apply (use_sound _ dec d x); [eauto with sound|exact H]]
        | H : dec_pair _ ?da ?db ?d = Some (?a, ?b) |- rep _ ?d (VBlock 0 [_; _]) =>
          solve [eapply (use_pair_sound _ _ da db d a b); [eauto with sound|eauto with sound|exact H]]
        end
      | apply rep_any
      | eapply fields_rep; [eassumption|]
      | eapply block_rep; [eassumption|]
      | eapply tuple_rep; [eassumption|]
      | constructor ].

  Ltac start D := intros d x D; cbv beta delta [osound] in *; crush.

  Section Fuel.

  Context (fuel : nat).

  Lemma dec_id_sound : osound enc_id (dec_id h).
  Proof. exact dec_string_sound. Qed.
  Hint Resolve dec_id_sound : sound.

  Lemma dec_dirpath_sound : osound enc_dirpath (dec_dirpath h fuel).
  Proof. apply dec_list_sound, dec_id_sound. Qed.
  Hint Resolve dec_dirpath_sound : sound.

  Lemma dec_name_sound : osound enc_name (dec_name h).
  Proof. intros d x D; unfold dec_name in D; destruct d; crush; finish. Qed.
  Hint Resolve dec_name_sound : sound.

  Lemma dec_uid_sound : osound enc_uid (dec_uid h fuel).
  Proof. intros d x D; unfold dec_uid in D; crush; finish. Qed.
  Hint Resolve dec_uid_sound : sound.

  Lemma dec_modpath_aux_sound n : osound enc_modpath (dec_modpath_aux h fuel n).
  Proof. induction n as [|n IH]; intros d x D; simpl in D; crush; finish. Qed.

  Lemma dec_modpath_sound : osound enc_modpath (dec_modpath h fuel).
  Proof. apply dec_modpath_aux_sound. Qed.
  Hint Resolve dec_modpath_sound : sound.

  Lemma dec_kername_sound : osound enc_kername (dec_kername h fuel).
  Proof. intros d x D; unfold dec_kername in D; crush; finish. Qed.
  Hint Resolve dec_kername_sound : sound.

  Lemma dec_kerpair_sound : osound enc_kerpair (dec_kerpair h fuel).
  Proof. intros d x D; unfold dec_kerpair in D; crush; finish. Qed.
  Hint Resolve dec_kerpair_sound : sound.

  Lemma dec_inductive_sound : osound enc_inductive (dec_inductive h fuel).
  Proof. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_inductive_sound : sound.

  Lemma dec_constructor_sound : osound enc_constructor (dec_constructor h fuel).
  Proof. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_constructor_sound : sound.

  Lemma dec_level_sound : osound enc_level (dec_level h fuel).
  Proof. intros d x D; unfold dec_level in D; crush; finish. Qed.
  Hint Resolve dec_level_sound : sound.

  Lemma dec_universe_sound : osound enc_universe (dec_universe h fuel).
  Proof. apply dec_list_sound, dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_universe_sound : sound.

  Lemma dec_qvar_sound : osound enc_qvar (dec_qvar h fuel).
  Proof. intros d x D; unfold dec_qvar in D; crush; finish. Qed.
  Hint Resolve dec_qvar_sound : sound.

  Lemma lt3 i : (to_Z i < 3)%Z -> i = 0 \/ i = 1 \/ i = 2.
  Proof.
    intros L. generalize (to_Z_bounded i). intros B.
    destruct (Z.eq_dec (to_Z i) 0) as [E|E]; [left; apply to_Z_inj; exact E|].
    destruct (Z.eq_dec (to_Z i) 1) as [E'|E']; [right; left; apply to_Z_inj; exact E'|].
    right; right. apply to_Z_inj. change (to_Z 2) with 2%Z. lia.
  Qed.

  (** The enumerations of three constructors *)
  Ltac enum3 D :=
    match type of D with
    | context [dec_enum 3 ?d] =>
      let E := fresh "E" in
      destruct (dec_enum 3 d) eqn:E; try discriminate;
      apply dec_enum_spec in E as [-> ?L]; injection D as <-;
      destruct (lt3 _ L) as [-> | [-> | ->]]; constructor
    end.

  Lemma dec_constant_quality_sound : osound enc_constant_quality dec_constant_quality.
  Proof. intros d x D. unfold dec_constant_quality in D. enum3 D. Qed.
  Hint Resolve dec_constant_quality_sound : sound.

  Lemma dec_quality_sound : osound enc_quality (dec_quality h fuel).
  Proof. intros d x D; unfold dec_quality in D; crush; finish. Qed.
  Hint Resolve dec_quality_sound : sound.

  Lemma dec_instance_sound : osound enc_instance (dec_instance h fuel).
  Proof. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_instance_sound : sound.

  Lemma dec_constraint_type_sound : osound enc_constraint_type dec_constraint_type.
  Proof. intros d x D. unfold dec_constraint_type in D. enum3 D. Qed.
  Hint Resolve dec_constraint_type_sound : sound.

  Lemma dec_univ_constraint_sound : osound enc_univ_constraint (dec_univ_constraint h fuel).
  Proof. intros d x D; unfold dec_univ_constraint in D; crush; finish. Qed.
  Hint Resolve dec_univ_constraint_sound : sound.

  Lemma dec_constraints_sound : osound enc_constraints (dec_constraints h fuel).
  Proof. apply dec_set_sound. auto with sound. Qed.
  Hint Resolve dec_constraints_sound : sound.

  Lemma dec_abstract_context_sound :
    osound enc_abstract_context (dec_abstract_context h fuel).
  Proof.
    intros d x D; unfold dec_abstract_context in D; crush; finish.
  Qed.
  Hint Resolve dec_abstract_context_sound : sound.

  Lemma dec_context_set_sound : osound enc_context_set (dec_context_set h fuel).
  Proof. intros d x D; unfold dec_context_set in D; crush; finish. Qed.
  Hint Resolve dec_context_set_sound : sound.

  Lemma dec_sort_sound : osound enc_sort (dec_sort h fuel).
  Proof. intros d x D; unfold dec_sort in D; destruct d; crush; finish. Qed.
  Hint Resolve dec_sort_sound : sound.

  Lemma dec_relevance_sound : osound enc_relevance (dec_relevance h fuel).
  Proof. intros d x D; unfold dec_relevance in D; destruct d; crush; finish. Qed.
  Hint Resolve dec_relevance_sound : sound.

  Lemma dec_annot_sound : osound (enc_binder_annot enc_name) (dec_binder_annot h fuel (dec_name h)).
  Proof. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_annot_sound : sound.

  Lemma dec_annots_sound : osound enc_annots (dec_annots h fuel).
  Proof. apply dec_array_sound. auto with sound. Qed.
  Hint Resolve dec_annots_sound : sound.

  Lemma dec_cast_kind_sound : osound enc_cast_kind dec_cast_kind.
  Proof. intros d x D. unfold dec_cast_kind in D. enum3 D. Qed.
  Hint Resolve dec_cast_kind_sound : sound.

  Lemma dec_case_info_sound : osound enc_case_info (dec_case_info h fuel).
  Proof. intros d x D; unfold dec_case_info in D; crush; finish. Qed.
  Hint Resolve dec_case_info_sound : sound.

  Lemma dec_projection_repr_sound : osound enc_projection_repr (dec_projection_repr h fuel).
  Proof. intros d x D; unfold dec_projection_repr in D; crush; finish. Qed.
  Hint Resolve dec_projection_repr_sound : sound.

  Lemma dec_projection_sound : osound enc_projection (dec_projection h fuel).
  Proof. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_projection_sound : sound.

  Lemma dec_double_sound : osound VDouble (dec_double h).
  Proof.
    intros [i|p|t] z D; unfold dec_double in D; try discriminate.
    destruct (get h p) as [[| |z'|]|] eqn:G; try discriminate. injection D as <-.
    apply rep_double. unfold aget. rewrite G. reflexivity.
  Qed.
  Hint Resolve dec_double_sound : sound.

  Lemma dec_delayed_universes_sound :
    osound enc_delayed_universes (dec_delayed_universes h fuel).
  Proof.
    intros d x D; unfold dec_delayed_universes in D; crush; finish.
  Qed.
  Hint Resolve dec_delayed_universes_sound : sound.

  (** ** Terms *)

  (** The terms and the delta resolvers of the memo are represented by their pointers. *)
  Definition minv (m : memo) : Prop :=
    (forall p c, get (m_constr m) p = Some c -> rep M (DPtr p) (enc_constr c)) /\
    (forall p r, get (m_delta m) p = Some r -> rep M (DPtr p) (enc_delta_resolver r)).

  (** A decoder of terms is sound when it keeps the memo sound *)
  Definition csound {A} (enc : A -> oval) (dec : data -> D A) : Prop :=
    forall d m x m', minv m -> dec d m = Some (x, m') -> rep M d (enc x) /\ minv m'.

  Lemma mapM_aux_sound {A B} (P : A -> B -> Prop) (f : A -> D B) l acc m r m' :
    (forall a m x m', In a l -> minv m -> f a m = Some (x, m') -> P a x /\ minv m') ->
    minv m -> mapM_aux f l acc m = Some (r, m') ->
    exists l', r = rev acc ++ l' /\ Forall2 P l l' /\ minv m'.
  Proof.
    revert acc m. induction l as [|a l IH]; intros acc m S I D; simpl in D.
    - unfold ret in D. injection D as <- <-. exists []. rewrite app_nil_r.
      split; [reflexivity|split; [constructor|assumption]].
    - unfold bind in D. destruct (f a m) as [[y m1]|] eqn:F; [|discriminate].
      destruct (S a m y m1 (or_introl eq_refl) I F) as [Pa I1].
      destruct (IH (y :: acc) m1 (fun a0 m0 x0 m0' H => S a0 m0 x0 m0' (or_intror H)) I1 D)
        as [l' [-> [Fl I']]].
      exists (y :: l'). simpl. rewrite <- app_assoc. split; [reflexivity|split; [constructor; assumption|assumption]].
  Qed.

  Lemma mapM_sound {A B} (P : A -> B -> Prop) (f : A -> D B) l m r m' :
    (forall a m x m', In a l -> minv m -> f a m = Some (x, m') -> P a x /\ minv m') ->
    minv m -> mapM f l m = Some (r, m') -> Forall2 P l r /\ minv m'.
  Proof.
    intros S I D. destruct (mapM_aux_sound P f l [] m r m' S I D) as [l' [-> [F I']]].
    split; assumption.
  Qed.

  Section Node.

    Context (dc : data -> D constr) (DC : csound enc_constr dc).

    Lemma dec_constrs_sound : csound (enc_array enc_constr) (dec_constrs h dc).
    Proof.
      intros d m x m' I D. unfold dec_constrs, bind, lift in D.
      destruct (fields h 0 d) as [fs|] eqn:F; [|discriminate].
      destruct (mapM_sound (fun d c => rep M d (enc_constr c)) dc fs m x m') as [Fa I'];
        [intros a m1 y m2 _ I1 E; exact (DC a m1 y m2 I1 E)|exact I|exact D|].
      split; [|exact I']. eapply fields_rep; [eassumption|]. apply Forall2_map_r, Fa.
    Qed.

    Ltac chain0 :=
      repeat match goal with
      | I : minv ?m, E : dc ?d ?m = Some (?x, ?m') |- _ =>
        destruct (DC d m x m' I E); clear E
      | I : minv ?m, E : dec_constrs _ _ ?d ?m = Some (?x, ?m') |- _ =>
        destruct (dec_constrs_sound d m x m' I E); clear E
      end.

    Definition enc_ctx_body (b : list (binder_annot name) * constr) : oval :=
      VBlock 0 [enc_annots (fst b); enc_constr (snd b)].

    Lemma dec_ctx_body_sound : csound enc_ctx_body (dec_ctx_body h fuel dc).
    Proof.
      intros d m x m' I D. unfold dec_ctx_body, bind, lift, ret, fail in D. crush. chain0.
      split; [|assumption]. eapply tuple_rep; [eassumption|]. finish.
    Qed.

    Lemma dec_prec_sound d m nas tys bds m' :
      minv m -> dec_prec h fuel dc d m = Some ((nas, tys, bds), m') ->
      rep M d (VBlock 0 [enc_annots nas; enc_array enc_constr tys; enc_array enc_constr bds])
      /\ minv m'.
    Proof.
      intros I D. unfold dec_prec, bind, lift, ret, fail in D. crush. chain0.
      split; [|assumption]. eapply tuple_rep; [eassumption|]. finish.
    Qed.

    Lemma block_ptr p tag fs : get h p = Some (OBlock tag fs) -> block h (DPtr p) = Some (tag, fs).
    Proof. intros G. unfold block. rewrite G. reflexivity. Qed.

    (** Uses the soundness of the decodings of terms in the hypotheses *)
    Ltac chain :=
      repeat match goal with
      | I : minv ?m, E : dc ?d ?m = Some (?x, ?m') |- _ =>
        destruct (DC d m x m' I E); clear E
      | I : minv ?m, E : dec_constrs _ _ ?d ?m = Some (?x, ?m') |- _ =>
        destruct (dec_constrs_sound d m x m' I E); clear E
      | I : minv ?m, E : dec_ctx_body _ ?fuel _ ?d ?m = Some (?x, ?m') |- _ =>
        destruct (dec_ctx_body_sound d m x m' I E); clear E
      | I : minv ?m, E : dec_prec _ ?fuel _ ?d ?m = Some ((?a, ?b, ?c), ?m') |- _ =>
        destruct (dec_prec_sound d m a b c m' I E); clear E
      | I : minv ?m, E : mapM ?f ?l ?m = Some (?x, ?m'),
        F : fields _ 0 ?d = Some ?l |- _ =>
        match f with dec_ctx_body _ _ _ => idtac end;
        assert (rep M d (enc_array enc_ctx_body x) /\ minv m') as [? ?]
          by (destruct (mapM_sound (fun d b => rep M d (enc_ctx_body b)) f l m x m') as [Fa I'];
              [intros; eapply dec_ctx_body_sound; eassumption|assumption|assumption|];
              split; [eapply fields_rep; [eassumption|]; apply Forall2_map_r, Fa|exact I']);
        clear E
      end.

    Lemma dec_constr_node_sound p tag fs m c m' :
      get h p = Some (OBlock tag fs) -> minv m ->
      dec_constr_node h fuel dc tag fs m = Some (c, m') ->
      rep M (DPtr p) (enc_constr c) /\ minv m'.
    Proof.
      intros G I D. apply block_ptr in G.
      unfold dec_constr_node, dec_puniverses, bind, lift, ret, fail in D.
      crush; chain.
      all: repeat match goal with q : (_ * _)%type |- _ => destruct q end.
      all: split; [|assumption]; eapply block_rep; try eassumption; finish.
    Qed.

  End Node.

  (** Proven on an abstract tree: the kernel would otherwise unfold [set] before
      [m_constr] when converting their instances *)
  Lemma m_constr_mk t u : m_constr (mkMemo t u) = t.
  Proof. reflexivity. Qed.

  Lemma m_delta_mk t u : m_delta (mkMemo t u) = u.
  Proof. reflexivity. Qed.

  Lemma minv_set m p c :
    minv m -> rep M (DPtr p) (enc_constr c) ->
    minv (mkMemo (set (m_constr m) p c) (m_delta m)).
  Proof.
    intros [I J] R. split; intros q c' Q.
    - rewrite m_constr_mk, gsspec in Q.
      destruct (p =? q) eqn:E.
      + apply eqb_correct in E. subst q. injection Q as <-. exact R.
      + exact (I q c' Q).
    - rewrite m_delta_mk in Q. exact (J q c' Q).
  Qed.

  Lemma minv_set_delta m p r :
    minv m -> rep M (DPtr p) (enc_delta_resolver r) ->
    minv (mkMemo (m_constr m) (set (m_delta m) p r)).
  Proof.
    intros [I J] R. split; intros q r' Q.
    - rewrite m_constr_mk in Q. exact (I q r' Q).
    - rewrite m_delta_mk, gsspec in Q.
      destruct (p =? q) eqn:E.
      + apply eqb_correct in E. subst q. injection Q as <-. exact R.
      + exact (J q r' Q).
  Qed.

  (** The memo is extended by the pointers of the terms decoded from them *)
  Lemma dec_constr_aux_sound n : csound enc_constr (dec_constr_aux h fuel n).
  Proof.
    induction n as [|n IH]; intros d m x m' I D; [discriminate|].
    destruct d as [i|p|t]; try discriminate.
    change (match get (m_constr m) p with
            | Some c => Some (c, m)
            | None =>
              match get h p with
              | Some (OBlock tag fs) =>
                match dec_constr_node h fuel (dec_constr_aux h fuel n) tag fs m with
                | Some (c, m) => Some (c, mkMemo (set (m_constr m) p c) (m_delta m))
                | None => None
                end
              | _ => None
              end
            end = Some (x, m')) in D.
    destruct (get (m_constr m) p) as [c|] eqn:G.
    - injection D as <- <-. split; [exact (proj1 I p c G)|exact I].
    - destruct (get h p) as [[tag fs| | |]|] eqn:B; try discriminate.
      destruct (dec_constr_node h fuel (dec_constr_aux h fuel n) tag fs m) as [[c m1]|] eqn:N;
        try discriminate.
      injection D as <- <-.
      destruct (dec_constr_node_sound _ IH p tag fs m c m1 B I N) as [R I1].
      split; [exact R|exact (minv_set m1 p c I1 R)].
  Qed.

  Lemma dec_constr_sound : csound enc_constr (dec_constr h fuel).
  Proof. apply dec_constr_aux_sound. Qed.

  Ltac chain_constr :=
    repeat match goal with
    | I : minv ?m, E : dec_constr _ _ ?d ?m = Some (?x, ?m') |- _ =>
      destruct (dec_constr_sound d m x m' I E); clear E
    end.

  Lemma dec_rel_declaration_sound :
    csound enc_rel_declaration (dec_rel_declaration h fuel).
  Proof.
    intros d m x m' I D. unfold dec_rel_declaration, bind, lift, ret, fail in D.
    crush; chain_constr.
    all: split; [|assumption]; eapply block_rep; [eassumption|]; finish.
  Qed.

  Lemma dec_opaque_entry_sound :
    csound (enc_option (enc_pair enc_constr enc_delayed_universes)) (dec_opaque_entry h fuel).
  Proof.
    intros d m x m' I D. unfold dec_opaque_entry, bind, lift, ret, fail in D.
    crush; chain_constr.
    all: split; [|assumption]; finish.
  Qed.

  Lemma dec_opaque_table_sound : csound enc_opaque_table (dec_opaque_table h fuel).
  Proof.
    intros d m x m' I D. unfold dec_opaque_table, bind, lift in D.
    destruct (fields h 0 d) as [fs|] eqn:F; [|discriminate].
    destruct (mapM_sound (fun d o => rep M d (enc_option (enc_pair enc_constr
                enc_delayed_universes) o)) (dec_opaque_entry h fuel) fs m x m') as [Fa I'];
      [intros; eapply dec_opaque_entry_sound; eassumption|exact I|exact D|].
    split; [|exact I']. eapply fields_rep; [eassumption|]. apply Forall2_map_r, Fa.
  Qed.

  (** ** Declarations *)

  Lemma use_csound {A} (enc : A -> oval) (f : data -> D A) d m x m' :
    csound enc f -> minv m -> f d m = Some (x, m') -> rep M d (enc x) /\ minv m'.
  Proof. intros S. exact (S d m x m'). Qed.

  Lemma lift_sound {A} (enc : A -> oval) (f : data -> option A) :
    osound enc f -> csound enc (fun d => lift (f d)).
  Proof.
    intros S d m x m' I D. unfold lift in D. destruct (f d) eqn:E; [|discriminate].
    injection D as <- <-. split; [exact (S d _ E)|exact I].
  Qed.

  (** The same, once [lift] is unfolded *)
  Lemma lift_sound' {A} (enc : A -> oval) (f : data -> option A) :
    osound enc f ->
    csound enc (fun d m => match f d with Some x => Some (x, m) | None => None end).
  Proof. apply lift_sound. Qed.

  Lemma dec_enum_sound n : osound enc_int (dec_enum n).
  Proof. intros d i D. apply dec_enum_spec in D as [-> _]. constructor. Qed.
  Hint Resolve dec_enum_sound : sound.

  Hint Resolve dec_constr_sound dec_rel_declaration_sound lift_sound lift_sound' : csound.

  (** Uses the soundness of the decodings that thread the memo in the hypotheses *)
  Ltac chainM :=
    repeat match goal with
    | I : minv ?m, E : ?f ?d ?m = Some (?x, ?m') |- _ =>
      let S := fresh "S" in
      eassert (S : csound _ f) by (eauto 8 with csound sound);
      destruct (S d m x m' I E); clear E S
    end.

  Ltac dsound U :=
    intros d m x m' I D; unfold U, bind, lift, ret, fail in D; crush; chainM;
    try (split; [|assumption]; finish).

  Lemma dec_optionM_sound {A} (enc : A -> oval) f :
    csound enc f -> csound (enc_option enc) (dec_optionM h f).
  Proof. intros S. dsound dec_optionM. Qed.

  Lemma dec_pairM_sound {A B} (e1 : A -> oval) (e2 : B -> oval) f g :
    csound e1 f -> csound e2 g -> csound (enc_pair e1 e2) (dec_pairM h f g).
  Proof. intros S1 S2. dsound dec_pairM. Qed.

  Lemma dec_arrayM_sound {A} (enc : A -> oval) f :
    csound enc f -> csound (enc_array enc) (dec_arrayM h f).
  Proof.
    intros S d m x m' I D. unfold dec_arrayM, bind, lift in D.
    destruct (fields h 0 d) as [fs|] eqn:F; [|discriminate].
    destruct (mapM_sound (fun d a => rep M d (enc a)) f fs m x m') as [Fa I'];
      [intros; eapply S; eassumption|exact I|exact D|].
    split; [|exact I']. eapply fields_rep; [eassumption|]. apply Forall2_map_r, Fa.
  Qed.

  Lemma dec_listM_aux_sound {A} (enc : A -> oval) f :
    csound enc f -> forall n d acc m r m', minv m -> dec_listM_aux h f n d acc m = Some (r, m') ->
    exists l', r = rev acc ++ l' /\ rep M d (enc_list enc l') /\ minv m'.
  Proof.
    intros Sf n. induction n as [|n IH]; intros d acc m r m' I D; simpl in D;
      unfold bind, ret, fail in D; destruct d as [i|p|t]; crush;
      try (exists []; rewrite app_nil_r; split; [reflexivity|split; [constructor|assumption]]).
    all: match goal with E : ?g ?x ?m0 = Some (?a, ?m1), I0 : minv ?m0 |- _ =>
           destruct (Sf _ _ _ _ I0 E) as [R1 I1]; clear E end.
    all: destruct (IH _ _ _ _ _ I1 D) as [l' [-> [R I']]]; eexists (_ :: l'); simpl;
      rewrite <- app_assoc; split; [reflexivity|split; [|exact I']].
    all: eapply tuple_rep; [eassumption|]; repeat constructor; assumption.
  Qed.

  Lemma dec_listM_sound {A} (enc : A -> oval) f :
    csound enc f -> csound (enc_list enc) (dec_listM h fuel f).
  Proof.
    intros S d m l m' I D.
    destruct (dec_listM_aux_sound enc f S fuel d [] m l m' I D) as [l' [-> R]]. exact R.
  Qed.

  Lemma dec_mapM_sound {K V} (ek : K -> oval) (ev : V -> oval) f g :
    osound ek f -> csound ev g -> csound (enc_map ek ev) (dec_mapM h fuel f g).
  Proof.
    intros Sf Sg. unfold dec_mapM. generalize fuel as n.
    induction n as [|n IH]; intros d m x m' I D; simpl in D;
      unfold bind, lift, ret, fail in D; destruct d as [i|p|t]; crush;
      try (split; [constructor|assumption]).
    all: match goal with E : dec_mapM_aux _ _ _ _ _ ?m0 = Some (_, _), I0 : minv ?m0 |- _ =>
           destruct (IH _ _ _ _ I0 E) as [R1 I1]; clear E end.
    all: match goal with E : ?g ?v ?m1 = Some (_, _), I1 : minv ?m1 |- _ =>
           destruct (Sg _ _ _ _ I1 E) as [R2 I2]; clear E end.
    all: match goal with E : dec_mapM_aux _ _ _ _ _ ?m2 = Some (_, _), I2 : minv ?m2 |- _ =>
           destruct (IH _ _ _ _ I2 E) as [R3 I3]; clear E end.
    all: split; [|exact I3]; eapply tuple_rep; [eassumption|];
      repeat constructor; try assumption; apply Sf; assumption.
  Qed.

  Lemma dec_hmapM_sound {K V} (ek : K -> oval) (ev : V -> oval) f g :
    osound ek f -> csound ev g -> csound (enc_hmap ek ev) (dec_hmapM h fuel f g).
  Proof. intros Sf Sg. apply dec_mapM_sound; [apply dec_int_sound|apply dec_mapM_sound; assumption]. Qed.

  Hint Resolve dec_optionM_sound dec_pairM_sound dec_arrayM_sound dec_listM_sound
    dec_mapM_sound dec_hmapM_sound : csound.

  Lemma dec_hmap_sound {K V} (ek : K -> oval) (ev : V -> oval) f g :
    osound ek f -> osound ev g -> osound (enc_hmap ek ev) (dec_hmap h fuel f g).
  Proof. intros Sf Sg. apply dec_map_sound; [apply dec_int_sound|apply dec_map_sound; assumption]. Qed.
  Hint Resolve dec_hmap_sound : sound.

  (** *** Contexts and substitutions *)

  Lemma dec_rel_context_sound : csound enc_rel_context (dec_rel_context h fuel).
  Proof. apply dec_listM_sound, dec_rel_declaration_sound. Qed.
  Hint Resolve dec_rel_context_sound : csound.

  Lemma dec_binder_annot_sound {A} (enc : A -> oval) dec :
    osound enc dec -> osound (enc_binder_annot enc) (dec_binder_annot h fuel dec).
  Proof. intros S. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_binder_annot_sound : sound.

  Lemma dec_named_declaration_sound :
    csound enc_named_declaration (dec_named_declaration h fuel).
  Proof.
    intros d m x m' I D. unfold dec_named_declaration, bind, lift, ret, fail in D.
    crush; chainM.
    all: split; [|assumption]; eapply block_rep; [eassumption|]; finish.
  Qed.
  Hint Resolve dec_named_declaration_sound : csound.

  Lemma dec_named_context_sound : csound enc_named_context (dec_named_context h fuel).
  Proof. apply dec_listM_sound, dec_named_declaration_sound. Qed.
  Hint Resolve dec_named_context_sound : csound.

  Lemma dec_univ_abstracted_sound {A} (enc : A -> oval) f :
    csound enc f -> csound (enc_univ_abstracted enc) (dec_univ_abstracted h fuel f).
  Proof. intros S. dsound dec_univ_abstracted. Qed.
  Hint Resolve dec_univ_abstracted_sound : csound.

  Lemma dec_delta_hint_sound : csound enc_delta_hint (dec_delta_hint h fuel).
  Proof.
    intros d m x m' I D. unfold dec_delta_hint, bind, lift, ret, fail in D.
    crush; chainM.
    all: split; [|assumption]; eapply block_rep; [eassumption|]; finish.
  Qed.
  Hint Resolve dec_delta_hint_sound : csound.

  Lemma dec_delta_resolver_node_sound :
    csound enc_delta_resolver (dec_delta_resolver_node h fuel).
  Proof. dsound dec_delta_resolver_node. Qed.

  (** The memo is extended by the pointers of the delta resolvers decoded from them *)
  Lemma dec_delta_resolver_sound : csound enc_delta_resolver (dec_delta_resolver h fuel).
  Proof.
    intros d m x m' I D. destruct d as [i|p|t];
      try exact (dec_delta_resolver_node_sound _ m x m' I D).
    change (match get (m_delta m) p with
            | Some r => Some (r, m)
            | None =>
              match dec_delta_resolver_node h fuel (DPtr p) m with
              | Some (r, m) => Some (r, mkMemo (m_constr m) (set (m_delta m) p r))
              | None => None
              end
            end = Some (x, m')) in D.
    destruct (get (m_delta m) p) as [r|] eqn:G.
    - injection D as <- <-. split; [exact (proj2 I p r G)|exact I].
    - destruct (dec_delta_resolver_node h fuel (DPtr p) m) as [[r m1]|] eqn:N;
        try discriminate.
      injection D as <- <-.
      destruct (dec_delta_resolver_node_sound _ m r m1 I N) as [R I1].
      split; [exact R|exact (minv_set_delta m1 p r I1 R)].
  Qed.
  Hint Resolve dec_delta_resolver_sound : csound.

  Lemma dec_substitution_sound : csound enc_substitution (dec_substitution h fuel).
  Proof. apply dec_mapM_sound; auto with sound csound. Qed.
  Hint Resolve dec_substitution_sound : csound.

  Lemma dec_abstr_inst_info_sound : osound enc_abstr_inst_info (dec_abstr_inst_info h fuel).
  Proof. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_abstr_inst_info_sound : sound.

  Lemma dec_expand_info_sound : osound enc_expand_info (dec_expand_info h fuel).
  Proof. apply dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_expand_info_sound : sound.

  Lemma dec_abstr_info_sound : csound enc_abstr_info (dec_abstr_info h fuel).
  Proof. dsound dec_abstr_info. Qed.
  Hint Resolve dec_abstr_info_sound : csound.

  Lemma dec_cooking_info_sound : csound enc_cooking_info (dec_cooking_info h fuel).
  Proof. apply dec_pairM_sound; auto with sound csound. Qed.
  Hint Resolve dec_cooking_info_sound : csound.

  (** *** Constants *)

  Lemma dec_opaque_sound : csound enc_opaque (dec_opaque h fuel).
  Proof. dsound dec_opaque. Qed.
  Hint Resolve dec_opaque_sound : csound.

  Lemma dec_constant_def_sound : csound enc_constant_def (dec_constant_def h fuel).
  Proof.
    intros d m x m' I D. unfold dec_constant_def, bind, lift, ret, fail in D.
    crush; chainM.
    all: split; [|assumption]; eapply block_rep; [eassumption|]; finish.
  Qed.
  Hint Resolve dec_constant_def_sound : csound.

  Lemma dec_universes_sound : osound enc_universes (dec_universes h fuel).
  Proof. intros d x D; unfold dec_universes in D; destruct d; crush; finish. Qed.
  Hint Resolve dec_universes_sound : sound.

  Lemma dec_typing_flags_sound : osound enc_typing_flags (dec_typing_flags h).
  Proof. intros d x D; unfold dec_typing_flags in D; crush; finish. Qed.
  Hint Resolve dec_typing_flags_sound : sound.

  Lemma dec_constant_body_sound : csound enc_constant_body (dec_constant_body h fuel).
  Proof. dsound dec_constant_body. Qed.
  Hint Resolve dec_constant_body_sound : csound.

  (** *** Inductive types *)

  Lemma dec_squash_info_sound : osound enc_squash_info (dec_squash_info h fuel).
  Proof. intros d x D; unfold dec_squash_info in D; destruct d; crush; finish. Qed.
  Hint Resolve dec_squash_info_sound : sound.

  Lemma dec_one_inductive_body_sound :
    csound enc_one_inductive_body (dec_one_inductive_body h fuel).
  Proof. dsound dec_one_inductive_body. Qed.
  Hint Resolve dec_one_inductive_body_sound : csound.

  Lemma dec_prim_record_info_sound : csound enc_prim_record_info (dec_prim_record_info h fuel).
  Proof. dsound dec_prim_record_info. Qed.
  Hint Resolve dec_prim_record_info_sound : csound.

  Lemma dec_record_info_sound : csound enc_record_info (dec_record_info h fuel).
  Proof.
    intros d m x m' I D. unfold dec_record_info, bind, lift, ret, fail in D.
    destruct d; crush; chainM; split; try assumption; finish.
  Qed.
  Hint Resolve dec_record_info_sound : csound.

  Lemma dec_recursivity_kind_sound : osound enc_recursivity_kind dec_recursivity_kind.
  Proof. intros d x D. unfold dec_recursivity_kind in D. enum3 D. Qed.
  Hint Resolve dec_recursivity_kind_sound : sound.

  Lemma dec_variance_sound : osound enc_variance dec_variance.
  Proof. intros d x D. unfold dec_variance in D. enum3 D. Qed.
  Hint Resolve dec_variance_sound : sound.

  Lemma dec_template_universes_sound :
    osound enc_template_universes (dec_template_universes h fuel).
  Proof. intros d x D; unfold dec_template_universes in D; crush; finish. Qed.
  Hint Resolve dec_template_universes_sound : sound.

  Lemma dec_mutual_inductive_body_sound :
    csound enc_mutual_inductive_body (dec_mutual_inductive_body h fuel).
  Proof. dsound dec_mutual_inductive_body. Qed.
  Hint Resolve dec_mutual_inductive_body_sound : csound.

  (** *** Modules *)

  Lemma dec_retro_action_sound : osound enc_retro_action (dec_retro_action h fuel).
  Proof. intros d x D; unfold dec_retro_action in D; crush; finish. Qed.
  Hint Resolve dec_retro_action_sound : sound.

  Lemma dec_with_declaration_sound : csound enc_with_declaration (dec_with_declaration h fuel).
  Proof.
    intros d m x m' I D. unfold dec_with_declaration, bind, lift, ret, fail in D.
    crush; chainM.
    all: split; [|assumption]; eapply block_rep; [eassumption|]; finish.
  Qed.
  Hint Resolve dec_with_declaration_sound : csound.

  Lemma dec_module_alg_expr_aux_sound n :
    csound enc_module_alg_expr (dec_module_alg_expr_aux h fuel n).
  Proof.
    induction n as [|n IH]; intros d m x m' I D; [discriminate|].
    simpl in D. unfold bind, lift, ret, fail in D. crush; chainM.
    all: split; [|assumption]; eapply block_rep; [eassumption|]; finish.
  Qed.
  Hint Resolve dec_module_alg_expr_aux_sound : csound.

  Lemma dec_module_expression_aux_sound n :
    csound enc_module_expression (dec_module_expression_aux h fuel n).
  Proof.
    induction n as [|n IH]; intros d m x m' I D; [discriminate|].
    simpl in D. unfold bind, lift, ret, fail in D. crush; chainM.
    all: split; [|assumption]; eapply block_rep; [eassumption|]; finish.
  Qed.

  Lemma dec_module_expression_sound :
    csound enc_module_expression (dec_module_expression h fuel).
  Proof. apply dec_module_expression_aux_sound. Qed.
  Hint Resolve dec_module_expression_sound : csound.

  Lemma dec_modules_sound n :
    csound enc_structure_field_body (dec_structure_field_body_aux h fuel n) /\
    csound enc_structure_body (dec_structure_body_aux h fuel n) /\
    csound enc_module_signature (dec_module_signature_aux h fuel n) /\
    csound enc_module_implementation (dec_module_implementation_aux h fuel n) /\
    csound enc_module_body (dec_module_body_aux h fuel n) /\
    csound enc_module_type_body (dec_module_type_body_aux h fuel n).
  Proof.
    induction n as [|n (S1 & S2 & S3 & S4 & S5 & S6)];
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); intros d m x m' I D;
      try discriminate D.
    all: simpl in D; unfold bind, lift, ret, fail in D.
    all: try destruct d; crush; chainM.
    all: split; [|assumption]; try (eapply block_rep; [eassumption|]); finish.
  Qed.

  Lemma dec_module_body_sound n : csound enc_module_body (dec_module_body_aux h fuel n).
  Proof. apply dec_modules_sound. Qed.
  Hint Resolve dec_module_body_sound : csound.

  (** *** Libraries *)

  Lemma dec_vodigest_sound : osound enc_vodigest (dec_vodigest h).
  Proof. intros d x D; unfold dec_vodigest in D; crush; finish. Qed.
  Hint Resolve dec_vodigest_sound : sound.

  Lemma dec_deps_sound : osound enc_deps (dec_deps h fuel).
  Proof. apply dec_array_sound, dec_pair_sound; auto with sound. Qed.
  Hint Resolve dec_deps_sound : sound.

  Lemma dec_compiled_library_sound :
    csound enc_compiled_library (dec_compiled_library h fuel).
  Proof. dsound dec_compiled_library. Qed.
  Hint Resolve dec_compiled_library_sound : csound.

  Lemma dec_library_sound : csound enc_library (dec_library h fuel).
  Proof. dsound dec_library. Qed.

End Fuel.

Lemma minv_empty : minv empty_memo.
Proof.
  split; intros p c G; unfold empty_memo in G;
    [rewrite m_constr_mk, gempty in G|rewrite m_delta_mk, gempty in G]; discriminate.
Qed.

End Sound.

(** ** Soundness of the decoding of the table of opaque proofs *)

Theorem dec_opaque_table_correct h fuel d t m :
  dec_opaque_table h fuel d empty_memo = Some (t, m) ->
  rep (aget h) d (enc_opaque_table t).
Proof. intros D. exact (proj1 (dec_opaque_table_sound h fuel d _ t m (minv_empty h) D)). Qed.

(** ** Soundness of the decoding of libraries *)

Theorem dec_library_correct h fuel d c m :
  dec_library h fuel d empty_memo = Some (c, m) -> rep (aget h) d (enc_library c).
Proof. intros D. exact (proj1 (dec_library_sound h fuel d _ c m (minv_empty h) D)). Qed.
