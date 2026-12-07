(* Correctness of [lift_literals] *)

From Stdlib Require Import Lists.List NArith.BinNat PArith.BinPos micromega.Lia
     Sets.Ensembles Relations.Relations Arith.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.Ensembles_util
        LambdaANF.List_util LambdaANF.tactics LambdaANF.map_util LambdaANF.set_util
        LambdaANF.functions LambdaANF.term_util LambdaANF.algebra
        LambdaANF.logical_relations LambdaANF.bounds LambdaANF.case_inline_correct.
Require Import LambdaANF.state LambdaANF.lift_literals.

Import ListNotations.

Close Scope Z_scope.
Local Open Scope alg_scope.


(** * The state of the pass *)

(* The value of lifted data *)
Definition head_val (h : lit_head) (vs : list val) : val :=
  match h with
  | inl c => Vconstr c vs
  | inr p => Vprim p
  end.

(* The variables bound by the lifted data *)
Definition names (bs : list (var * lit_head * list var)) : list var :=
  List.map (fun b => fst (fst b)) bs.

Lemma lift_args_spec ys s :
  let (ys', s') := lift_args ys s in
  length ys' = length ys /\
  lits s' = lits s /\ consts s' = consts s /\
  (exists bs, bindings s' = bs ++ bindings s /\
         (forall x c zs, List.In (x, c, zs) bs -> zs = [] /\ (next s <= x)%positive /\ (x < next s')%positive)) /\
  (next s <= next s')%positive /\
  Forall2 (fun y y' => y' = y \/
                    (exists c, M.get y (lits s) = None /\ M.get y (consts s) = Some c /\
                          List.In (y', c, []) (bindings s'))) ys ys'.
Proof.
  revert s. induction ys as [| y ys IH]; intros s; simpl.
  - split; [ reflexivity |]. split; [ reflexivity |]. split; [ reflexivity |].
    split; [ exists []; split; [ reflexivity | intros ? ? ? [] ] |].
    split; [ lia | constructor ].
  - destruct (M.get y (lits s)) eqn:Hl; [| destruct (M.get y (consts s)) as [c |] eqn:Hc ].
    + specialize (IH s). destruct (lift_args ys s) as [zs s'] eqn:Hla.
      destruct IH as [Hlen [Hlits [Hconsts [[bs [Hbs Hbsn]] [Hnext Hall]]]]].
      split; [ simpl; lia |]. split; [ assumption |]. split; [ assumption |].
      split; [ exists bs; split; [ assumption | exact Hbsn ] |].
      split; [ assumption | constructor; [ now left | assumption ] ].
    + set (s1 := {| bindings := (next s, c, []) :: bindings s; lits := lits s;
                    consts := consts s; next := Pos.succ (next s) |}).
      specialize (IH s1). destruct (lift_args ys s1) as [zs s'] eqn:Hla.
      destruct IH as [Hlen [Hlits [Hconsts [[bs [Hbs Hbsn]] [Hnext Hall]]]]].
      simpl in *.
      split; [ simpl; lia |]. split; [ assumption |]. split; [ assumption |].
      split.
      { exists (bs ++ [(next s, c, [])]). rewrite <- app_assoc. split; [ assumption |].
        intros x c' zs' Hin. apply in_app_or in Hin. destruct Hin as [Hin | [Heq | []]].
        - edestruct Hbsn as [Hz [Hle Hlt]]; [ eassumption |]. split; [ assumption |]. split; lia.
        - inv Heq. split; [ reflexivity |]. split; lia. }
      split; [ lia |].
      constructor.
      * right. exists c. split; [ assumption | split; [ assumption |] ].
        rewrite Hbs. apply in_or_app. right. now left.
      * eapply Forall2_monotonic; [| exact Hall ]. intros y0 y0' [Heq | [c0 [H1 [H2 H3]]]]; [ now left |].
        right. exists c0. split; [ assumption | split; [ assumption | assumption ] ].
    + specialize (IH s). destruct (lift_args ys s) as [zs s'] eqn:Hla.
      destruct IH as [Hlen [Hlits [Hconsts [[bs [Hbs Hbsn]] [Hnext Hall]]]]].
      split; [ simpl; lia |]. split; [ assumption |]. split; [ assumption |].
      split; [ exists bs; split; [ assumption | exact Hbsn ] |].
      split; [ assumption | constructor; [ now left | assumption ] ].
Qed.

Lemma lift_Ecase_cons inside x c e l s e' s1 l' s2 :
  lift inside e s = (e', s1) ->
  lift inside (Ecase x l) s1 = (Ecase x l', s2) ->
  lift inside (Ecase x ((c, e) :: l)) s = (Ecase x ((c, e') :: l'), s2).
Proof.
  intros H1 H2. simpl in *. unfold bind, ret in *. rewrite H1.
  match type of H2 with (let (_, _) := ?X in _) = _ => destruct X eqn:Hgo end.
  inv H2. reflexivity.
Qed.

Lemma lift_Ecase_shape inside x l s :
  exists l' s', lift inside (Ecase x l) s = (Ecase x l', s').
Proof.
  simpl. unfold bind, ret.
  match goal with |- exists _ _, (let (_, _) := ?X in _) = _ => destruct X eqn:Hgo end.
  eauto.
Qed.

Lemma lift_Eprim_val_eq inside x p k s :
  lift inside (Eprim_val x p k) s =
  if inside && allocated_prim p then
    lift inside k {| bindings := (x, inr p, []) :: bindings s; lits := M.set x tt (lits s);
                     consts := consts s; next := next s |}
  else
    let (k', s') := lift inside k {| bindings := bindings s; lits := lits s;
                                     consts := M.set x (inr p) (consts s); next := next s |} in
    (Eprim_val x p k', s').
Proof. reflexivity. Qed.

Lemma bound_var_build_lit x h ys e :
  bound_var (build_lit x h ys e) <--> bound_var e :|: [set x].
Proof. destruct h; simpl; [ apply bound_var_Econstr | apply bound_var_Eprim_val ]. Qed.

Lemma occurs_free_build_lit x h ys e :
  occurs_free (build_lit x h ys e) \subset FromList ys :|: (occurs_free e \\ [set x]).
Proof.
  destruct h; simpl; [ rewrite occurs_free_Econstr | rewrite occurs_free_Eprim_val ]; now sets.
Qed.

Lemma unique_bindings_build_lit x h ys e :
  ~ bound_var e x -> unique_bindings e -> unique_bindings (build_lit x h ys e).
Proof. destruct h; simpl; intros; now constructor. Qed.

(* What the pass changes in its state *)
Definition frame (S : Ensemble var) (s s' : lifted) :=
  (forall y, ~ S y -> M.get y (lits s') = M.get y (lits s) /\ M.get y (consts s') = M.get y (consts s)) /\
  (exists bs, bindings s' = bs ++ bindings s /\
         (forall x c zs, List.In (x, c, zs) bs -> S x \/ ((next s <= x)%positive /\ (x < next s')%positive))) /\
  (next s <= next s')%positive.

Lemma frame_refl S s : frame S s s.
Proof.
  split; [ auto |]. split; [ exists []; split; [ reflexivity | intros ? ? ? [] ] | lia ].
Qed.

Lemma frame_trans S1 S2 S s1 s2 s3 :
  frame S1 s1 s2 -> frame S2 s2 s3 -> S1 :|: S2 \subset S -> frame S s1 s3.
Proof.
  intros [Hf1 [[bs1 [Hb1 Hn1]] Hx1]] [Hf2 [[bs2 [Hb2 Hn2]] Hx2]] Hsub.
  split; [| split ].
  - intros y Hy. destruct (Hf1 y) as [H1 H1']; [ intros Hc; apply Hy, Hsub; now left |].
    destruct (Hf2 y) as [H2 H2']; [ intros Hc; apply Hy, Hsub; now right |].
    split; congruence.
  - exists (bs2 ++ bs1). rewrite Hb2, Hb1, app_assoc. split; [ reflexivity |].
    intros x c zs Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + edestruct Hn2 as [Hs | [Hle Hlt]]; [ eassumption | left; apply Hsub; now right | right; split; lia ].
    + edestruct Hn1 as [Hs | [Hle Hlt]]; [ eassumption | left; apply Hsub; now left | right; split; lia ].
  - lia.
Qed.

Lemma frame_mon S S' s s' : frame S s s' -> S \subset S' -> frame S' s s'.
Proof.
  intros [Hf [[bs [Hb Hn]] Hx]] Hsub. split; [| split ].
  - intros y Hy. eapply Hf. intros Hc. now apply Hy, Hsub.
  - exists bs. split; [ assumption |]. intros x c zs Hin.
    edestruct Hn as [Hs | Hs]; [ eassumption | left; now apply Hsub | now right ].
  - assumption.
Qed.

(* The bound variables of the bodies of a block *)
Fixpoint bodies_bv (B : fundefs) : Ensemble var :=
  match B with
  | Fcons _ _ _ e B' => bound_var e :|: bodies_bv B'
  | Fnil => Empty_set _
  end.

Lemma bodies_bv_sub B : bodies_bv B \subset bound_var_fundefs B.
Proof.
  induction B; simpl; [| now sets ]. intros z [z' Hz | z' Hz].
  - now eapply Bound_Fcons3.
  - eapply Bound_Fcons2. now apply IHB.
Qed.

Lemma lift_frame :
  (forall e inside s, let (e', s') := lift inside e s in frame (bound_var e) s s') /\
  (forall B s, let (B', s') := lift_fds B s in frame (bodies_bv B) s s').
Proof.
  exp_defs_induction IHe IHl IHB.
  - intros inside s. cbn [lift]. destruct l as [| y ys].
    + set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inl t) (consts s); next := next s |}).
      specialize (IHe inside s1). destruct (lift inside e s1) as [k' s'] eqn:Hk.
      eapply frame_trans with (S1 := [set v]) (s2 := s1); [ | eassumption | normalize_bound_var; now sets ].
      split; [| split ].
      * intros y Hy. simpl. rewrite M.gso; [ auto | intros Hc; subst; apply Hy; reflexivity ].
      * exists []. split; [ reflexivity | intros ? ? ? [] ].
      * simpl. lia.
    + destruct (inside && forallb (closed s) (y :: ys)).
      * assert (Hla := lift_args_spec (y :: ys) s). destruct (lift_args (y :: ys) s) as [ys' s1] eqn:Hargs.
        destruct Hla as [_ [Hlits [Hconsts [[bs [Hbs Hbsn]] [Hnext _]]]]].
        set (s2 := {| bindings := (v, inl t, ys') :: bindings s1; lits := M.set v tt (lits s1);
                      consts := consts s1; next := next s1 |}).
        specialize (IHe inside s2). destruct (lift inside e s2) as [k' s'] eqn:Hk.
        eapply frame_trans with (S1 := [set v]) (s2 := s2); [ | eassumption | normalize_bound_var; now sets ].
        split; [| split ].
        -- intros y0 Hy0. simpl. rewrite M.gso; [ rewrite Hlits, Hconsts; auto |].
           intros Hc; subst; apply Hy0; reflexivity.
        -- exists ((v, inl t, ys') :: bs). simpl. rewrite Hbs. split; [ reflexivity |].
           intros x c zs [Heq | Hin]; [ inv Heq; now left |].
           edestruct Hbsn as [_ [Hle Hlt]]; [ eassumption |]. right. simpl. split; lia.
        -- simpl. lia.
      * specialize (IHe inside s). destruct (lift inside e s) as [k' s'] eqn:Hk.
        eapply frame_mon; [ eassumption | normalize_bound_var; now sets ].
  - intros inside s. eapply frame_refl.
  - intros inside s. specialize (IHe inside s). destruct (lift inside e s) as [e' s1] eqn:He.
    destruct (lift_Ecase_shape inside v l s1) as [l' [s2 Hl]].
    specialize (IHl inside s1). rewrite Hl in IHl.
    rewrite (lift_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl).
    eapply frame_trans; [ eassumption | eassumption |]. normalize_bound_var. now sets.
  - intros inside s. cbn [lift]. unfold bind, ret.
    specialize (IHe inside s). destruct (lift inside e s) as [e' s1] eqn:He.
    eapply frame_mon; [ eassumption | normalize_bound_var; now sets ].
  - intros inside s. cbn [lift]. unfold bind, ret.
    specialize (IHe inside s). destruct (lift inside e s) as [e' s1] eqn:He.
    eapply frame_mon; [ eassumption | normalize_bound_var; now sets ].
  - intros inside s. cbn [lift]. unfold bind, ret.
    specialize (IHB s). destruct (lift_fds f2 s) as [B' s1] eqn:HB.
    specialize (IHe inside s1). destruct (lift inside e s1) as [e' s2] eqn:He.
    eapply frame_trans; [ eassumption | eassumption |]. normalize_bound_var.
    eapply Union_Included; [ eapply Included_trans; [ eapply bodies_bv_sub | now sets ] | now sets ].
  - intros inside s. eapply frame_refl.
  - intros inside s. rewrite lift_Eprim_val_eq. destruct (inside && allocated_prim p); cbv beta iota.
    + set (s2 := {| bindings := (v, inr p, []) :: bindings s; lits := M.set v tt (lits s);
                    consts := consts s; next := next s |}).
      specialize (IHe inside s2). destruct (lift inside e s2) as [k' s'] eqn:Hk.
      eapply frame_trans with (S1 := [set v]) (s2 := s2); [ | eassumption | normalize_bound_var; now sets ].
      split; [| split ].
      * intros y0 Hy0. simpl. rewrite M.gso; [ auto | intros Hc; subst; apply Hy0; reflexivity ].
      * exists [(v, inr p, [])]. split; [ reflexivity |]. intros x c zs [Heq | []]. inv Heq. now left.
      * simpl. lia.
    + set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inr p) (consts s); next := next s |}).
      specialize (IHe inside s1). destruct (lift inside e s1) as [k' s'] eqn:Hk.
      eapply frame_trans with (S1 := [set v]) (s2 := s1); [ | eassumption | normalize_bound_var; now sets ].
      split; [| split ].
      * intros y Hy. simpl. rewrite M.gso; [ auto | intros Hc; subst; apply Hy; reflexivity ].
      * exists []. split; [ reflexivity | intros ? ? ? [] ].
      * simpl. lia.
  - intros inside s. cbn [lift]. unfold bind, ret.
    specialize (IHe inside s). destruct (lift inside e s) as [e' s1] eqn:He.
    eapply frame_mon; [ eassumption | normalize_bound_var; now sets ].
  - intros inside s. eapply frame_refl.
  - intros s. cbn [lift_fds]. unfold bind, ret.
    specialize (IHe true s). destruct (lift true e s) as [e' s1] eqn:He.
    specialize (IHB s1). destruct (lift_fds f5 s1) as [B' s2] eqn:HB.
    eapply frame_trans; [ eassumption | eassumption |]. simpl. now sets.
  - intros s. eapply frame_refl.
Qed.

Lemma bodies_bv_names B :
  unique_bindings_fundefs B -> Disjoint _ (bodies_bv B) (name_in_fundefs B).
Proof.
  induction B as [f t xs e B IH |]; intros Hun; simpl; [| now sets ]. inv Hun.
  eapply Union_Disjoint_l; eapply Union_Disjoint_r.
  - now eapply Disjoint_Singleton_r.
  - eapply Disjoint_Included_r; [ eapply name_in_fundefs_bound_var_fundefs | eassumption ].
  - eapply Disjoint_Singleton_r. intros Hc. eapply bodies_bv_sub in Hc. contradiction.
  - now eapply IH.
Qed.

Lemma lift_fds_find_def B s B' s1 f t xs b :
  lift_fds B s = (B', s1) ->
  unique_bindings_fundefs B ->
  find_def f B = Some (t, xs, b) ->
  exists s_b b' s_b' S,
    lift true b s_b = (b', s_b') /\
    find_def f B' = Some (t, xs, b') /\
    frame S s s_b /\ S \subset bodies_bv B /\
    Disjoint _ S (bound_var b :|: FromList xs :|: name_in_fundefs B) /\
    (exists bs, bindings s1 = bs ++ bindings s_b').
Proof.
  revert s B' s1. induction B as [g tg xsg bg B0 IH |]; intros s B' s1 Hl Hun Hf; [| discriminate ].
  cbn [lift_fds] in Hl. unfold bind, ret in Hl.
  destruct (lift true bg s) as [bg' sg] eqn:Hbg.
  destruct (lift_fds B0 sg) as [B0' s0] eqn:HB0. inv Hl. inv Hun.
  simpl in Hf. destruct (M.elt_eq f g) as [-> | Hneq].
  - inv Hf. exists s, bg', sg, (Empty_set _).
    split; [ assumption |]. simpl. destruct (M.elt_eq g g); [| congruence ].
    split; [ reflexivity |]. split; [ eapply frame_refl |].
    split; [ now sets | split; [ now sets |] ].
    assert (Hfr := proj2 lift_frame B0 sg). rewrite HB0 in Hfr. destruct Hfr as [_ [[bs [Hbs _]] _]].
    eauto.
  - edestruct IH as [s_b [b' [s_b' [S [Hlb [Hfd [Hfr [HS [Hdis Hsuf]]]]]]]]]; [ eassumption | eassumption | eassumption |].
    exists s_b, b', s_b', (bound_var bg :|: S).
    split; [ assumption |]. simpl. destruct (M.elt_eq f g); [ congruence |].
    split; [ assumption |].
    split.
    { assert (Hfr0 := proj1 lift_frame bg true s). rewrite Hbg in Hfr0.
      eapply frame_trans; [ eassumption | eassumption | reflexivity ]. }
    split; [ simpl; now sets |].
    assert (Hfb := find_def_correct _ _ _ _ _ Hf).
    assert (Hbv := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hfb).
    split; [| assumption ].
    eapply Union_Disjoint_l.
    + eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |].
      * eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. eapply Hbv. now right; right.
      * eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. eapply Hbv. now right; left.
      * simpl. eapply Union_Disjoint_r; [ now eapply Disjoint_Singleton_r |].
        eapply Disjoint_Included_r; [ eapply name_in_fundefs_bound_var_fundefs | eassumption ].
    + eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |].
      * eapply Disjoint_Included_r; [| eapply Disjoint_Included_l; [| exact Hdis ] ]; now sets.
      * eapply Disjoint_Included_r; [| eapply Disjoint_Included_l; [| exact Hdis ] ]; now sets.
      * simpl. eapply Union_Disjoint_r.
        -- eapply Disjoint_Singleton_r. intros Hc. apply HS in Hc. eapply bodies_bv_sub in Hc. contradiction.
        -- eapply Disjoint_Included_r; [| eapply Disjoint_Included_l; [| exact Hdis ] ]; now sets.
Qed.

Lemma lift_Econstr_eq inside x c y ys k s :
  lift inside (Econstr x c (y :: ys) k) s =
  if inside && forallb (closed s) (y :: ys) then
    let (ys', s1) := lift_args (y :: ys) s in
    lift inside k {| bindings := (x, inl c, ys') :: bindings s1; lits := M.set x tt (lits s1);
                     consts := consts s1; next := next s1 |}
  else let (k', s') := lift inside k s in (Econstr x c (y :: ys) k', s').
Proof. reflexivity. Qed.

(** Bound and free variables of the output *)

Lemma lift_bv :
  (forall e inside s, bound_var (fst (lift inside e s)) \subset bound_var e) /\
  (forall B s, bound_var_fundefs (fst (lift_fds B s)) \subset bound_var_fundefs B /\
          name_in_fundefs (fst (lift_fds B s)) <--> name_in_fundefs B).
Proof.
  exp_defs_induction IHe IHl IHB.
  - intros inside s. destruct l as [| y ys].
    + cbn [lift]. destruct (lift inside e _) as [k' s'] eqn:Hk. simpl.
      specialize (IHe inside {| bindings := bindings s; lits := lits s; consts := M.set v (inl t) (consts s); next := next s |}).
      rewrite Hk in IHe. simpl in IHe. rewrite !bound_var_Econstr. now eapply Included_Union_compat.
    + rewrite lift_Econstr_eq. destruct (inside && forallb (closed s) (y :: ys)).
      * destruct (lift_args (y :: ys) s) as [ys' s1].
        eapply Included_trans; [ eapply IHe |]. rewrite bound_var_Econstr. now sets.
      * specialize (IHe inside s). destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in *.
        rewrite !bound_var_Econstr. now eapply Included_Union_compat.
  - intros inside s. reflexivity.
  - intros inside s. destruct (lift inside e s) as [e' s1] eqn:He.
    destruct (lift_Ecase_shape inside v l s1) as [l' [s2 Hl]].
    rewrite (lift_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl). simpl.
    specialize (IHe inside s). rewrite He in IHe. specialize (IHl inside s1). rewrite Hl in IHl. simpl in *.
    rewrite !bound_var_Ecase_cons. now eapply Included_Union_compat.
  - intros inside s. cbn [lift]. unfold bind, ret. specialize (IHe inside s).
    destruct (lift inside e s) as [e' s1] eqn:He. simpl in *. rewrite !bound_var_Eproj. now eapply Included_Union_compat.
  - intros inside s. cbn [lift]. unfold bind, ret. specialize (IHe inside s).
    destruct (lift inside e s) as [e' s1] eqn:He. simpl in *. rewrite !bound_var_Eletapp. now eapply Included_Union_compat.
  - intros inside s. cbn [lift]. unfold bind, ret. specialize (IHB s).
    destruct (lift_fds f2 s) as [B' s1] eqn:HB. specialize (IHe inside s1).
    destruct (lift inside e s1) as [e' s2] eqn:He. simpl in *. destruct IHB as [IHB _].
    rewrite !bound_var_Efun. now eapply Included_Union_compat.
  - intros inside s. reflexivity.
  - intros inside s. rewrite lift_Eprim_val_eq. destruct (inside && allocated_prim p); cbv beta iota.
    + eapply Included_trans; [ eapply IHe |]. rewrite bound_var_Eprim_val. now sets.
    + destruct (lift inside e _) as [k' s'] eqn:Hk. simpl.
      specialize (IHe inside {| bindings := bindings s; lits := lits s; consts := M.set v (inr p) (consts s); next := next s |}).
      rewrite Hk in IHe. simpl in IHe. rewrite !bound_var_Eprim_val. now eapply Included_Union_compat.
  - intros inside s. cbn [lift]. unfold bind, ret. specialize (IHe inside s).
    destruct (lift inside e s) as [e' s1] eqn:He. simpl in *. rewrite !bound_var_Eprim. now eapply Included_Union_compat.
  - intros inside s. reflexivity.
  - intros s. cbn [lift_fds]. unfold bind, ret. specialize (IHe true s).
    destruct (lift true e s) as [e' s1] eqn:He. specialize (IHB s1).
    destruct (lift_fds f5 s1) as [B' s2] eqn:HB. simpl in *. destruct IHB as [IHB IHn].
    rewrite !bound_var_fundefs_Fcons. split.
    + eapply Included_Union_compat; [ reflexivity |]. eapply Included_Union_compat; [ reflexivity |].
      now eapply Included_Union_compat.
    + rewrite IHn. reflexivity.
  - intros s. split; reflexivity.
Qed.

Lemma lift_bv_exp e inside s : bound_var (fst (lift inside e s)) \subset bound_var e.
Proof. apply lift_bv. Qed.

Lemma lift_bv_fds B s : bound_var_fundefs (fst (lift_fds B s)) \subset bound_var_fundefs B.
Proof. apply lift_bv. Qed.

Lemma lift_names B s : name_in_fundefs (fst (lift_fds B s)) <--> name_in_fundefs B.
Proof. apply lift_bv. Qed.

Lemma Dom_lits_frame S s s' z :
  frame S s s' -> ~ S z -> (Dom_map (lits s') z <-> Dom_map (lits s) z).
Proof.
  intros [Hf _] Hz. destruct (Hf z Hz) as [Hl _].
  split; intros [w Hw]; eexists; [ rewrite <- Hl | rewrite Hl ]; eassumption.
Qed.

Lemma bound_var_Ecase_tl x c e l z :
  bound_var (Ecase x l) z -> bound_var (Ecase x ((c, e) :: l)) z.
Proof. intros H. inv H. eapply Bound_Ecase; [ eassumption | now right ]. Qed.

Lemma bound_var_Ecase_hd x c e l z :
  bound_var e z -> bound_var (Ecase x ((c, e) :: l)) z.
Proof. intros H. eapply Bound_Ecase; [ eassumption | now left ]. Qed.

Lemma lift_vars :
  (forall e inside s,
      unique_bindings e -> Disjoint _ (Dom_map (lits s)) (bound_var e) ->
      let (e', s') := lift inside e s in
      unique_bindings e' /\ Disjoint _ (Dom_map (lits s')) (bound_var e') /\
      (forall z, occurs_free e' z -> occurs_free e z \/ (bound_var e z /\ Dom_map (lits s') z))) /\
  (forall B s,
      unique_bindings_fundefs B -> Disjoint _ (Dom_map (lits s)) (bound_var_fundefs B) ->
      let (B', s') := lift_fds B s in
      unique_bindings_fundefs B' /\ Disjoint _ (Dom_map (lits s')) (bound_var_fundefs B') /\
      (forall z, occurs_free_fundefs B' z -> occurs_free_fundefs B z \/
                                        (bound_var_fundefs B z /\ Dom_map (lits s') z))).
Proof.
  exp_defs_induction IHe IHl IHB;
    try (intros inside s H H0); try (intros s H H0).
  - (* Econstr *)
    inv H. match goal with Hn : ~ bound_var e v, Hu : unique_bindings e |- _ =>
                             rename Hn into H4; rename Hu into H5 end.
    destruct l as [| y ys].
    + cbn [lift]. set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inl t) (consts s); next := next s |}).
      assert (Hfr := proj1 lift_frame e inside s1).
      assert (Hbv := lift_bv_exp e inside s1).
      specialize (IHe inside s1 H5). destruct (lift inside e s1) as [k' s'] eqn:Hk. simpl in Hbv.
      destruct IHe as [Hun' [Hdis' Hfv']]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now constructor |].
      split; [| split ].
      * constructor; [| assumption ]. intros Hc. now apply H4, Hbv.
      * rewrite bound_var_Econstr. eapply Union_Disjoint_r; [ assumption |].
        eapply Disjoint_Singleton_r. intros Hc. eapply (Dom_lits_frame _ _ _ _ Hfr H4) in Hc.
        eapply H0. constructor; [ exact Hc | now constructor ].
      * intros z Hz. inv Hz; [ left; now constructor |].
        destruct (Hfv' z) as [Hz' | [Hz' Hd]]; [ assumption | left; now constructor | right; split; [ now constructor | assumption ] ].
    + rewrite lift_Econstr_eq. destruct (inside && forallb (closed s) (y :: ys)).
      * assert (Hla := lift_args_spec (y :: ys) s). destruct (lift_args (y :: ys) s) as [ys' s1] eqn:Hargs.
        destruct Hla as [_ [Hlits _]].
        set (s2 := {| bindings := (v, inl t, ys') :: bindings s1; lits := M.set v tt (lits s1);
                      consts := consts s1; next := next s1 |}).
        assert (Hfr := proj1 lift_frame e inside s2).
        specialize (IHe inside s2 H5). destruct (lift inside e s2) as [k' s'] eqn:Hk.
        destruct IHe as [Hun' [Hdis' Hfv']].
        { simpl. constructor. intros z [z0 Hd Hb]. destruct Hd as [w Hw].
          destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
          rewrite M.gso, Hlits in Hw by assumption. eapply H0. constructor; [ eexists; eassumption | now constructor ]. }
        split; [ assumption | split; [ assumption |] ].
        intros z Hz. destruct (Hfv' z Hz) as [Hz' | [Hz' Hd]].
        -- destruct (Pos.eq_dec z v) as [-> | Hneq].
           ++ right. split; [ now constructor |]. eapply (Dom_lits_frame _ _ _ _ Hfr H4).
              simpl. eexists. apply M.gss.
           ++ left. now constructor.
        -- right. split; [ now constructor | assumption ].
      * assert (Hfr := proj1 lift_frame e inside s).
        assert (Hbv := lift_bv_exp e inside s).
        specialize (IHe inside s H5). destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in Hbv.
        destruct IHe as [Hun' [Hdis' Hfv']]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now constructor |].
        split; [| split ].
        -- constructor; [| assumption ]. intros Hc. now apply H4, Hbv.
        -- rewrite bound_var_Econstr. eapply Union_Disjoint_r; [ assumption |].
           eapply Disjoint_Singleton_r. intros Hc. eapply (Dom_lits_frame _ _ _ _ Hfr H4) in Hc.
           eapply H0. constructor; [ exact Hc | now constructor ].
        -- intros z Hz. inv Hz; [ left; now constructor |].
           destruct (Hfv' z) as [Hz' | [Hz' Hd]]; [ assumption | left; now constructor | right; split; [ now constructor | assumption ] ].
  - (* Ecase [] *)
    cbn [lift]. unfold ret. split; [ assumption | split; [ assumption |] ]. intros z Hz. now left.
  - (* Ecase *)
    inv H. match goal with Hu1 : unique_bindings (Ecase _ _), Hu2 : unique_bindings e,
                             Hd : Disjoint _ (bound_var e) _ |- _ =>
                             rename Hu1 into H4; rename Hu2 into H6; rename Hd into H7 end.
    assert (Hfr1 := proj1 lift_frame e inside s). assert (Hbv1 := lift_bv_exp e inside s).
    specialize (IHe inside s H6). destruct (lift inside e s) as [e1' s1] eqn:He. simpl in Hbv1.
    destruct IHe as [Hun1 [Hdis1 Hfv1]]; [ eapply Disjoint_Included_r; [| eassumption ]; normalize_bound_var; now sets |].
    destruct (lift_Ecase_shape inside v l s1) as [l' [s2 Hl]].
    assert (Hfr2 := proj1 lift_frame (Ecase v l) inside s1). rewrite Hl in Hfr2.
    assert (Hbv2 := lift_bv_exp (Ecase v l) inside s1). rewrite Hl in Hbv2. simpl in Hbv2.
    specialize (IHl inside s1 H4). rewrite Hl in IHl.
    destruct IHl as [Hun2 [Hdis2 Hfv2]].
    { constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ Hfr1) in Hd.
      - eapply H0. constructor; [ eassumption | now apply bound_var_Ecase_tl ].
      - intros Hc. eapply H7. constructor; eassumption. }
    rewrite (lift_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl).
    split; [| split ].
    + constructor; [ assumption | assumption |].
      eapply Disjoint_Included; [ eassumption | eassumption | eassumption ].
    + rewrite bound_var_Ecase_cons. eapply Union_Disjoint_r; [| assumption ].
      constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ Hfr2) in Hd.
      * eapply Hdis1. constructor; eassumption.
      * intros Hc. eapply H7. constructor; [ now apply Hbv1 | assumption ].
    + intros z Hz. inv Hz.
      * left. now constructor.
      * destruct (Hfv1 z) as [Hz' | [Hz' Hd]]; [ assumption | left; now eapply Free_Ecase2 |].
        right. split; [ now apply bound_var_Ecase_hd |]. eapply (Dom_lits_frame _ _ _ _ Hfr2); [| eassumption ].
        intros Hc. eapply H7. constructor; eassumption.
      * destruct (Hfv2 z) as [Hz' | [Hz' Hd]]; [ assumption | left; now eapply Free_Ecase3 |].
        right. split; [ now apply bound_var_Ecase_tl | assumption ].
  - (* Eproj *)
    inv H. match goal with Hn : ~ bound_var e v, Hu : unique_bindings e |- _ =>
                             rename Hn into H6; rename Hu into H7 end.
    cbn [lift]. unfold bind, ret.
    assert (Hfr := proj1 lift_frame e inside s). assert (Hbv := lift_bv_exp e inside s).
    specialize (IHe inside s H7). destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in Hbv.
    destruct IHe as [Hun' [Hdis' Hfv']]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now constructor |].
    split; [| split ].
    + constructor; [| assumption ]. intros Hc. now apply H6, Hbv.
    + rewrite bound_var_Eproj. eapply Union_Disjoint_r; [ assumption |].
      eapply Disjoint_Singleton_r. intros Hc. eapply (Dom_lits_frame _ _ _ _ Hfr H6) in Hc.
      eapply H0. constructor; [ exact Hc | now constructor ].
    + intros z Hz. inv Hz; [ left; now constructor |].
      destruct (Hfv' z) as [Hz' | [Hz' Hd]]; [ assumption | left; now constructor | right; split; [ now constructor | assumption ] ].
  - (* Eletapp *)
    inv H. match goal with Hn : ~ bound_var e x, Hu : unique_bindings e |- _ =>
                             rename Hn into H6; rename Hu into H7 end.
    cbn [lift]. unfold bind, ret.
    assert (Hfr := proj1 lift_frame e inside s). assert (Hbv := lift_bv_exp e inside s).
    specialize (IHe inside s H7). destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in Hbv.
    destruct IHe as [Hun' [Hdis' Hfv']]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now constructor |].
    split; [| split ].
    + constructor; [| assumption ]. intros Hc. now apply H6, Hbv.
    + rewrite bound_var_Eletapp. eapply Union_Disjoint_r; [ assumption |].
      eapply Disjoint_Singleton_r. intros Hc. eapply (Dom_lits_frame _ _ _ _ Hfr H6) in Hc.
      eapply H0. constructor; [ exact Hc | now constructor ].
    + intros z Hz. inv Hz; [ left; now constructor |].
      destruct (Hfv' z) as [Hz' | [Hz' Hd]]; [ assumption | left; now constructor | right; split; [ now constructor | assumption ] ].
  - (* Efun *)
    inv H. match goal with Hu1 : unique_bindings e, Hu2 : unique_bindings_fundefs f2,
                             Hd : Disjoint _ (bound_var e) _ |- _ =>
                             rename Hu1 into H2; rename Hu2 into H3; rename Hd into H4 end.
    cbn [lift]. unfold bind, ret.
    assert (HfrB := proj2 lift_frame f2 s). assert (HbvB := lift_bv_fds f2 s). assert (HnB := lift_names f2 s).
    specialize (IHB s H3). destruct (lift_fds f2 s) as [B' s1] eqn:HB. simpl in HbvB, HnB.
    destruct IHB as [HunB [HdisB HfvB]]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now constructor |].
    assert (Hfrk := proj1 lift_frame e inside s1). assert (Hbvk := lift_bv_exp e inside s1).
    specialize (IHe inside s1 H2). destruct (lift inside e s1) as [k' s2] eqn:Hk. simpl in Hbvk.
    destruct IHe as [Hunk [Hdisk Hfvk]].
    { constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ HfrB) in Hd.
      - eapply H0. constructor; [ eassumption | now eapply Bound_Efun2 ].
      - intros Hc. eapply H4. constructor; [ eassumption | now eapply bodies_bv_sub ]. }
    split; [| split ].
    + constructor; [ assumption | assumption |].
      eapply Disjoint_Included; [ eassumption | eassumption | eassumption ].
    + rewrite bound_var_Efun. eapply Union_Disjoint_r; [| assumption ].
      constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ Hfrk) in Hd.
      * eapply HdisB. constructor; eassumption.
      * intros Hc. eapply H4. constructor; [ exact Hc | apply HbvB; exact Hb ].
    + intros z Hz. inv Hz.
      * destruct (Hfvk z) as [Hz' | [Hz' Hd]]; [ assumption | | right; split; [ now eapply Bound_Efun2 | assumption ] ].
        left. eapply Free_Efun1; [| eassumption ]. intros Hc. now apply H5, HnB.
      * destruct (HfvB z) as [Hz' | [Hz' Hd]]; [ assumption | left; now eapply Free_Efun2 |].
        right. split; [ now eapply Bound_Efun1 |]. eapply (Dom_lits_frame _ _ _ _ Hfrk); [| eassumption ].
        intros Hc. eapply H4. constructor; eassumption.
  - (* Eapp *)
    cbn [lift]. unfold ret. split; [ assumption | split; [ assumption |] ]. intros z Hz. now left.
  - (* Eprim_val *)
    inv H. match goal with Hn : ~ bound_var e v, Hu : unique_bindings e |- _ =>
                             rename Hn into H4; rename Hu into H5 end.
    rewrite lift_Eprim_val_eq. destruct (inside && allocated_prim p); cbv beta iota.
    + set (s2 := {| bindings := (v, inr p, []) :: bindings s; lits := M.set v tt (lits s);
                    consts := consts s; next := next s |}).
      assert (Hfr := proj1 lift_frame e inside s2).
      specialize (IHe inside s2 H5). destruct (lift inside e s2) as [k' s'] eqn:Hk.
      destruct IHe as [Hun' [Hdis' Hfv']].
      { simpl. constructor. intros z [z0 Hd Hb]. destruct Hd as [w Hw].
        destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
        rewrite M.gso in Hw by assumption. eapply H0. constructor; [ eexists; eassumption | now constructor ]. }
      split; [ assumption | split; [ assumption |] ].
      intros z Hz. destruct (Hfv' z Hz) as [Hz' | [Hz' Hd]].
      * destruct (Pos.eq_dec z v) as [-> | Hneq].
        -- right. split; [ now constructor |]. eapply (Dom_lits_frame _ _ _ _ Hfr H4).
           simpl. eexists. apply M.gss.
        -- left. now constructor.
      * right. split; [ now constructor | assumption ].
    + set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inr p) (consts s); next := next s |}).
      assert (Hfr := proj1 lift_frame e inside s1).
      assert (Hbv := lift_bv_exp e inside s1).
      specialize (IHe inside s1 H5). destruct (lift inside e s1) as [k' s'] eqn:Hk. simpl in Hbv.
      destruct IHe as [Hun' [Hdis' Hfv']]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now constructor |].
      split; [| split ].
      * constructor; [| assumption ]. intros Hc. now apply H4, Hbv.
      * rewrite bound_var_Eprim_val. eapply Union_Disjoint_r; [ assumption |].
        eapply Disjoint_Singleton_r. intros Hc. eapply (Dom_lits_frame _ _ _ _ Hfr H4) in Hc.
        eapply H0. constructor; [ exact Hc | now constructor ].
      * intros z Hz. inv Hz.
        destruct (Hfv' z) as [Hz' | [Hz' Hd]]; [ assumption | left; now constructor | right; split; [ now constructor | assumption ] ].
  - (* Eprim *)
    inv H. match goal with Hn : ~ bound_var e v, Hu : unique_bindings e |- _ =>
                             rename Hn into H5; rename Hu into H6 end.
    cbn [lift]. unfold bind, ret.
    assert (Hfr := proj1 lift_frame e inside s). assert (Hbv := lift_bv_exp e inside s).
    specialize (IHe inside s H6). destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in Hbv.
    destruct IHe as [Hun' [Hdis' Hfv']]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now constructor |].
    split; [| split ].
    + constructor; [| assumption ]. intros Hc. now apply H5, Hbv.
    + rewrite bound_var_Eprim. eapply Union_Disjoint_r; [ assumption |].
      eapply Disjoint_Singleton_r. intros Hc. eapply (Dom_lits_frame _ _ _ _ Hfr H5) in Hc.
      eapply H0. constructor; [ exact Hc | now constructor ].
    + intros z Hz. inv Hz; [ left; now constructor |].
      destruct (Hfv' z) as [Hz' | [Hz' Hd]]; [ assumption | left; now constructor | right; split; [ now constructor | assumption ] ].
  - (* Ehalt *)
    cbn [lift]. unfold ret. split; [ assumption | split; [ assumption |] ]. intros z Hz. now left.
  - (* Fcons *)
    inversion H as [ ? ? ? ? ? Hfe HfB Hdeys HdBys HdeB Hfys Hnd Hue HuB |]; subst. clear H.
    cbn [lift_fds]. unfold bind, ret.
    assert (Hfr1 := proj1 lift_frame e true s). assert (Hbv1 := lift_bv_exp e true s).
    specialize (IHe true s Hue). destruct (lift true e s) as [e' s1] eqn:He. simpl in Hbv1.
    destruct IHe as [Hun1 [Hdis1 Hfv1]]; [ eapply Disjoint_Included_r; [| eassumption ]; intros z Hz; now eapply Bound_Fcons3 |].
    assert (Hfr2 := proj2 lift_frame f5 s1). assert (Hbv2 := lift_bv_fds f5 s1). assert (Hn2 := lift_names f5 s1).
    specialize (IHB s1 HuB). destruct (lift_fds f5 s1) as [B' s2] eqn:HB. simpl in Hbv2, Hn2.
    destruct IHB as [Hun2 [Hdis2 Hfv2]].
    { constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ Hfr1) in Hd.
      - eapply H0. constructor; [ eassumption | now eapply Bound_Fcons2 ].
      - intros Hc. eapply HdeB. constructor; eassumption. }
    assert (Hframe : forall z, ~ bound_var e z -> ~ bodies_bv f5 z -> (Dom_map (lits s2) z <-> Dom_map (lits s) z)).
    { intros z Hz1 Hz2. rewrite (Dom_lits_frame _ _ _ _ Hfr2 Hz2). now apply Dom_lits_frame with (S := bound_var e). }
    split; [| split ].
    + constructor.
      * intros Hc. now apply Hfe, Hbv1.
      * intros Hc. now apply HfB, Hbv2.
      * eapply Disjoint_Included_l; [ eassumption | eassumption ].
      * eapply Disjoint_Included_l; [ eassumption | eassumption ].
      * eapply Disjoint_Included; [ eassumption | eassumption | eassumption ].
      * assumption.
      * assumption.
      * assumption.
      * assumption.
    + constructor. intros z [z0 Hd Hb]. inv Hb.
      * eapply (Hframe z0) in Hd.
        -- eapply H0. constructor; [ eassumption | now eapply Bound_Fcons1 ].
        -- match goal with H : Ensembles.In _ (_ |: _) _ |- _ => destruct H as [z1 Hz1 | z1 Hz1] end.
           ++ inv Hz1. assumption.
           ++ intros Hc. eapply Hdeys. constructor; eassumption.
        -- intros Hc. eapply bodies_bv_sub in Hc.
           match goal with H : Ensembles.In _ (_ |: _) _ |- _ => destruct H as [z1 Hz1 | z1 Hz1] end.
           ++ inv Hz1. now apply HfB.
           ++ eapply HdBys. constructor; eassumption.
      * eapply Hdis2. constructor; eassumption.
      * eapply (Dom_lits_frame _ _ _ _ Hfr2) in Hd.
        -- eapply Hdis1. constructor; eassumption.
        -- intros Hc. eapply bodies_bv_sub in Hc. eapply HdeB. constructor; [ now apply Hbv1 | assumption ].
    + intros z Hz. inv Hz.
      * destruct (Hfv1 z) as [Hz' | [Hz' Hd]]; [ assumption | |].
        -- left. constructor; [ assumption | assumption | | assumption ].
           intros Hc. match goal with H : ~ name_in_fundefs B' z |- _ => apply H end. now apply Hn2.
        -- right. split; [ now eapply Bound_Fcons3 |]. eapply (Dom_lits_frame _ _ _ _ Hfr2); [| eassumption ].
           intros Hc. eapply bodies_bv_sub in Hc. eapply HdeB. constructor; eassumption.
      * destruct (Hfv2 z) as [Hz' | [Hz' Hd]]; [ assumption | left; now eapply Free_Fcons2 |].
        right. split; [ now eapply Bound_Fcons2 | assumption ].
  - (* Fnil *)
    cbn [lift_fds]. unfold ret. split; [ assumption | split; [ assumption |] ]. intros z Hz. now left.
Qed.


(** * Semantic correctness *)

Fixpoint ncon (e : exp) : nat :=
  match e with
  | Econstr _ _ _ k | Eprim_val _ _ k => S (ncon k)
  | Eproj _ _ _ _ k | Eletapp _ _ _ _ k | Eprim _ _ _ k => ncon k
  | Ecase _ bs =>
    (fix go (bs : list (ctor_tag * exp)) : nat :=
       match bs with
       | [] => 0
       | (_, e') :: bs' => ncon e' + go bs'
       end) bs
  | Efun fds k => ncon_fds fds + ncon k
  | Eapp _ _ _ | Ehalt _ => 0
  end
with ncon_fds (fds : fundefs) : nat :=
  match fds with
  | Fcons _ _ _ e fds' => ncon e + ncon_fds fds'
  | Fnil => 0
  end.

Lemma ncon_find_def f B t xs e :
  find_def f B = Some (t, xs, e) -> ncon e <= ncon_fds B.
Proof.
  induction B; simpl; intros H; [| discriminate ].
  destruct (M.elt_eq f v); [ inv H; lia |]. specialize (IHB H). lia.
Qed.

Section LLSem.

  Context (cenv : ctor_env) (G : nat) (sF : lifted).

  Local Notation PG := (inline_bound G G).

  (* The arguments of lifted data are lifted data *)
  Context (Hargs : forall x c ys y, List.In (x, c, ys) (bindings sF) -> List.In y ys ->
                              List.In y (names (bindings sF))).

  (* The environment of the target has the lifted data *)
  Definition tops_ok (rho2 : env) : Prop :=
    forall x c ys, List.In (x, c, ys) (bindings sF) ->
      exists vs, get_list ys rho2 = Some vs /\ M.get x rho2 = Some (head_val c vs).

  Lemma tops_ok_set rho2 x v :
    tops_ok rho2 -> ~ List.In x (names (bindings sF)) -> tops_ok (M.set x v rho2).
  Proof.
    intros Htops Hx z c ys Hin. edestruct Htops as [vs [Hgl Hgz]]; [ eassumption |].
    exists vs. split.
    - erewrite get_list_set_neq; [ eassumption |]. intros Hc. eapply Hx. eapply Hargs; eassumption.
    - rewrite M.gso; [ eassumption |]. intros ->. apply Hx.
      unfold names. eapply in_map with (f := fun b => fst (fst b)) in Hin. exact Hin.
  Qed.

  Lemma tops_ok_set_lists rho2 rho2' xs vs :
    tops_ok rho2 -> Disjoint _ (FromList xs) (FromList (names (bindings sF))) ->
    set_lists xs vs rho2 = Some rho2' -> tops_ok rho2'.
  Proof.
    revert vs rho2'. induction xs as [| x xs IH]; intros vs rho2' Htops Hdis Hset.
    - destruct vs; [| discriminate ]. inv Hset. assumption.
    - destruct vs as [| v vs]; [ discriminate |]. simpl in Hset.
      destruct (set_lists xs vs rho2) as [r |] eqn:Hr; [| discriminate ]. inv Hset.
      eapply tops_ok_set; [ eapply IH; [ eassumption | | eassumption ] |].
      + eapply Disjoint_Included_l; [| eassumption ]. normalize_sets. now sets.
      + intros Hc. eapply Hdis. constructor; [ now left | eassumption ].
  Qed.

  Lemma tops_ok_def_funs rho2 B0 B :
    tops_ok rho2 -> Disjoint _ (name_in_fundefs B) (FromList (names (bindings sF))) ->
    tops_ok (def_funs B0 B rho2 rho2).
  Proof.
    intros Htops. induction B; intros Hdis; simpl; [| assumption ].
    eapply tops_ok_set; [ eapply IHB | ].
    - eapply Disjoint_Included_l; [| eassumption ]. simpl. now sets.
    - intros Hc. eapply Hdis. constructor; [ simpl; now left | eassumption ].
  Qed.

  (* The source makes one more step: a constructor that the target has at the start *)
  Lemma preord_exp_Econstr_l k L rho1 rho2 x c ys e1 e2 :
    (forall vs, get_list ys rho1 = Some vs ->
           preord_exp cenv (inline_bound L G) PG (k - 1) (e1, M.set x (Vconstr c vs) rho1) (e2, rho2)) ->
    preord_exp cenv (inline_bound (S L) G) PG k (Econstr x c ys e1, rho1) (e2, rho2).
  Proof.
    intros Hexp v1 cin cout Hleq Hstep. inv Hstep.
    - exists OOT, 0, <0>. split; [ econstructor 1; unfold_all; simpl; lia |].
      split; [| exact I ]. unfold inline_bound. unfold_all. simpl in *. lia.
    - inv H. assert (Hleq' : cin0 + 1 <= k) by (unfold_all; simpl in *; lia).
      edestruct (Hexp vs) as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]];
        [ eassumption | | eassumption |]; [ unfold_all; simpl in *; lia |].
      exists v2, c2, cout2. split; [ assumption |]. split.
      + destruct cout0 as [t1 a1]; destruct cout2 as [t2 a2].
        unfold inline_bound in *. unfold_all. simpl in *. lia.
      + eapply preord_res_monotonic; [ eassumption | unfold_all; simpl in *; lia ].
  Qed.

  (* The target makes one more step: a constructor at the start *)
  Lemma preord_exp_Econstr_r k L rho1 rho2 x c ys e1 e2 vs :
    get_list ys rho2 = Some vs ->
    preord_exp cenv (inline_bound L G) PG k (e1, rho1) (e2, M.set x (Vconstr c vs) rho2) ->
    preord_exp cenv (inline_bound L G) PG k (e1, rho1) (Econstr x c ys e2, rho2).
  Proof.
    intros Hgl Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (1, 0)). split.
    - eapply bstep_fuel_run_eq; [ econstructor; eauto | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  (* The same for a primitive value *)
  Lemma preord_exp_Eprim_val_l k L rho1 rho2 x p e1 e2 :
    preord_exp cenv (inline_bound L G) PG (k - 1) (e1, M.set x (Vprim p) rho1) (e2, rho2) ->
    preord_exp cenv (inline_bound (S L) G) PG k (Eprim_val x p e1, rho1) (e2, rho2).
  Proof.
    intros Hexp v1 cin cout Hleq Hstep. inv Hstep.
    - exists OOT, 0, <0>. split; [ econstructor 1; unfold_all; simpl; lia |].
      split; [| exact I ]. unfold inline_bound. unfold_all. simpl in *. lia.
    - inv H. assert (Hleq' : cin0 + 1 <= k) by (unfold_all; simpl in *; lia).
      edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]];
        [ | eassumption |]; [ unfold_all; simpl in *; lia |].
      exists v2, c2, cout2. split; [ assumption |]. split.
      + destruct cout0 as [t1 a1]; destruct cout2 as [t2 a2].
        unfold inline_bound in *. unfold_all. simpl in *. lia.
      + eapply preord_res_monotonic; [ eassumption | unfold_all; simpl in *; lia ].
  Qed.

  Lemma preord_exp_Eprim_val_r k L rho1 rho2 x p e1 e2 :
    preord_exp cenv (inline_bound L G) PG k (e1, rho1) (e2, M.set x (Vprim p) rho2) ->
    preord_exp cenv (inline_bound L G) PG k (e1, rho1) (Eprim_val x p e2, rho2).
  Proof.
    intros Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (0, 1)). split.
    - eapply bstep_fuel_run_eq; [ eapply BStept_prim_val; [ reflexivity | eassumption ] | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  Lemma preord_val_head_val k h vs1 vs2 :
    Forall2 (preord_val cenv PG k) vs1 vs2 -> preord_val cenv PG k (head_val h vs1) (head_val h vs2).
  Proof.
    intros Hall. destruct h as [c | p]; simpl; rewrite preord_val_eq; [ split; [ reflexivity | assumption ] | reflexivity ].
  Qed.

  Definition ll_rel k :=
    forall e inside s e' s' rho1 rho2,
      lift inside e s = (e', s') ->
      ncon e <= G ->
      unique_bindings e -> Disjoint _ (bound_var e) (occurs_free e) ->
      Disjoint _ (Dom_map (lits s) :|: Dom_map (consts s)) (bound_var e) ->
      Disjoint _ (FromList (names (bindings sF))) (bound_var e') ->
      (exists bs, bindings sF = bs ++ bindings s') ->
      preord_env_P cenv PG (occurs_free e) k rho1 rho2 ->
      tops_ok rho2 ->
      (forall y c, occurs_free e y -> M.get y (consts s) = Some c -> M.get y rho1 = Some (head_val c [])) ->
      preord_exp cenv (inline_bound (ncon e) G) PG k (e, rho1) (e', rho2).

  (* Closures of a block and of its translation *)
  Lemma ll_closures k B s B' s1 rho1 rho2 :
    (forall m, m < k -> ll_rel m) ->
    lift_fds B s = (B', s1) ->
    ncon_fds B <= G ->
    unique_bindings_fundefs B ->
    Disjoint _ (bound_var_fundefs B) (occurs_free_fundefs B) ->
    Disjoint _ (Dom_map (lits s) :|: Dom_map (consts s)) (bound_var_fundefs B) ->
    Disjoint _ (FromList (names (bindings sF))) (bound_var_fundefs B') ->
    name_in_fundefs B' <--> name_in_fundefs B ->
    (exists bs, bindings sF = bs ++ bindings s1) ->
    preord_env_P cenv PG (occurs_free_fundefs B) k rho1 rho2 ->
    tops_ok rho2 ->
    (forall y c, occurs_free_fundefs B y -> M.get y (consts s) = Some c -> M.get y rho1 = Some (head_val c [])) ->
    forall f, preord_val cenv PG k (Vfun rho1 B f) (Vfun rho2 B' f).
  Proof.
    intros Hrel Hl HG Hun Hdisfv Hdom Hnames Hn' Hsuf.
    induction k as [k IHk] using lt_wf_rec1.
    intros Henv Htops Hconsts f. rewrite preord_val_eq.
    intros vs1 vs2 j t xs b rho1' Hlen Hf Hset1.
    edestruct lift_fds_find_def as [s_b [b' [s_b' [S [Hlb [Hf' [Hfr [HS [HdisS [bs' Hbs']]]]]]]]]];
      [ eassumption | eassumption | eassumption |].
    edestruct (@set_lists_length val) with (rho' := def_funs B' B' rho2 rho2) as [rho2' Hset2];
      [ eassumption | symmetry; eassumption |].
    exists xs, b', rho2'. split; [ eassumption | split; [ now eauto |] ].
    intros Hlt Hall.
    assert (Hin := find_def_correct _ _ _ _ _ Hf).
    edestruct unique_bindings_fun_in_fundefs as [Hun1 [Hf1b [Hf1x [Hdn [Hdxn [Hdx Hnd]]]]]]; [ eassumption | eassumption |].
    assert (Hbv := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hin).
    assert (Hin' := find_def_correct _ _ _ _ _ Hf').
    assert (Hbv' := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hin').
    destruct Hfr as [Hfr _].
    eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := ncon b);
                                        eapply Nat.le_trans; [ eapply ncon_find_def; eassumption | eassumption ] |].
    eapply Hrel; [ lia | eassumption | | eassumption | | | | | | | ].
    - eapply Nat.le_trans; [ eapply ncon_find_def; eassumption | eassumption ].
    - constructor. intros z [z0 Hb Hfr']. eapply occurs_free_in_fun in Hfr'; [| eassumption ].
      inv Hfr'; [ eapply Hdx; now constructor |]. inv H; [ eapply Hdn; now constructor |].
      eapply Hdisfv. constructor; [ eapply Hbv; now right; right | eassumption ].
    - constructor. intros z [z0 Hd Hb].
      destruct (Hfr z0) as [Hl1 Hc1]; [ intros Hc; eapply HdisS; constructor; [ eassumption | now left; left ] |].
      eapply Hdom. constructor; [| eapply Hbv; now right; right ].
      destruct Hd as [z1 [w Hw] | z1 [w Hw]]; [ left; eexists; rewrite <- Hl1; eassumption
                                              | right; eexists; rewrite <- Hc1; eassumption ].
    - eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. eapply Hbv'. now right; right.
    - destruct Hsuf as [bs Hbs]. exists (bs ++ bs'). rewrite Hbs, Hbs'. now rewrite app_assoc.
    - eapply preord_env_P_set_lists_l with (P1 := name_in_fundefs B :|: occurs_free_fundefs B);
        [| | eassumption | symmetry; eassumption | eassumption ].
      + intros x Hx v Hget.
        destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec x) as [Hn | Hn].
        * rewrite def_funs_eq in Hget; [| eassumption ]. inv Hget.
          eexists. rewrite def_funs_eq; [| now apply Hn' ]. split; [ reflexivity |].
          eapply IHk; [ eassumption | intros; eapply Hrel; lia | | | ].
          -- eapply preord_env_P_monotonic; [| eassumption ]. lia.
          -- assumption.
          -- assumption.
        * inv Hx; [ contradiction |].
          rewrite def_funs_neq in Hget; [| eassumption ].
          edestruct Henv as [v2 [Hget2 Hv]]; [ eassumption | eassumption |].
          eexists. rewrite def_funs_neq; [| intros Hc; now apply Hn, Hn' ].
          split; [ eassumption |]. eapply preord_val_monotonic; [ eassumption | lia ].
      + intros x Hnin Hfx. eapply occurs_free_in_fun in Hfx; [| eassumption ].
        inv Hfx; [ contradiction | eassumption ].
    - eapply tops_ok_set_lists; [ eapply tops_ok_def_funs; [ eassumption |] | | eassumption ].
      + eapply Disjoint_Included_l; [ eapply name_in_fundefs_bound_var_fundefs |].
        eapply Disjoint_sym. eassumption.
      + eapply Disjoint_Included_l; [| eapply Disjoint_sym; eassumption ].
        intros z Hz. eapply Hbv'. now right; left.
    - intros y c Hy Hc. destruct (Hfr y) as [_ Hc1].
      { intros Hc'. eapply HdisS. constructor; [ eassumption |]. 
        eapply occurs_free_in_fun in Hy; [| eassumption ].
        inv Hy; [ now left; right | inv H; [ now right | ] ].
        exfalso. eapply HS in Hc'. eapply bodies_bv_sub in Hc'. eapply Hdisfv. constructor; eassumption. }
      rewrite Hc1 in Hc. eapply occurs_free_in_fun in Hy; [| eassumption ].
      inv Hy.
      + exfalso. eapply Hdom. constructor; [ right; eexists; eassumption | eapply Hbv; now right; left ].
      + inv H.
        * exfalso. eapply Hdom. constructor; [ right; eexists; eassumption |].
          now eapply name_in_fundefs_bound_var_fundefs.
        * erewrite <- set_lists_not_In; [| symmetry; eassumption |].
          -- rewrite def_funs_neq; [ eapply Hconsts; eassumption |].
             intros Hc'. eapply Hdisfv. constructor; [ now eapply name_in_fundefs_bound_var_fundefs | eassumption ].
          -- intros Hc'. eapply Hdisfv. constructor; [ eapply Hbv; now right; left | eassumption ].
  Qed.

  Lemma ncon_Ecase_cons x c e l :
    ncon (Ecase x ((c, e) :: l)) = ncon e + ncon (Ecase x l).
  Proof. reflexivity. Qed.

  Lemma Dom_map_set_tt (m : M.t unit) x : Dom_map (M.set x tt m) \subset [set x] :|: Dom_map m.
  Proof.
    intros z [w Hw]. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now left |].
    rewrite M.gso in Hw by assumption. right. eexists. eassumption.
  Qed.

  Lemma Dom_map_set_c (m : M.t lit_head) x c : Dom_map (M.set x c m) \subset [set x] :|: Dom_map m.
  Proof.
    intros z [w Hw]. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now left |].
    rewrite M.gso in Hw by assumption. right. eexists. eassumption.
  Qed.

  Lemma names_In x c ys bs : List.In (x, c, ys) bs -> List.In x (names bs).
  Proof. intros Hin. unfold names. eapply in_map with (f := fun b => fst (fst b)) in Hin. exact Hin. Qed.

  Lemma lift_Ecase_shape2 inside x l s :
    exists l' s', lift inside (Ecase x l) s = (Ecase x l', s') /\ Forall2 (fun p p' => fst p = fst p') l l'.
  Proof.
    revert s. induction l as [| [c e] l IH]; intros s.
    - exists [], s. split; [ reflexivity | constructor ].
    - destruct (lift inside e s) as [e' s1] eqn:He. destruct (IH s1) as [l' [s2 [Hl Hall]]].
      exists ((c, e') :: l'), s2. split; [ eapply lift_Ecase_cons; eassumption | now constructor ].
  Qed.

  Lemma Forall2_vals (R : var -> var -> Prop) j ys ys' rho1 rho2 vs1 vs2 :
    Forall2 R ys ys' -> get_list ys rho1 = Some vs1 -> get_list ys' rho2 = Some vs2 ->
    (forall y y' v1 v2, List.In y ys -> R y y' -> M.get y rho1 = Some v1 -> M.get y' rho2 = Some v2 ->
                   preord_val cenv PG j v1 v2) ->
    Forall2 (preord_val cenv PG j) vs1 vs2.
  Proof.
    intros Hall. revert vs1 vs2. induction Hall as [| y y' ys ys' Hr Hall IH]; intros vs1 vs2 Hg1 Hg2 Hv.
    - inv Hg1. inv Hg2. constructor.
    - simpl in Hg1, Hg2.
      destruct (M.get y rho1) as [v1 |] eqn:Hy; [| discriminate ].
      destruct (get_list ys rho1) as [vs1' |] eqn:Hys; [| discriminate ]. inv Hg1.
      destruct (M.get y' rho2) as [v2 |] eqn:Hy'; [| discriminate ].
      destruct (get_list ys' rho2) as [vs2' |] eqn:Hys'; [| discriminate ]. inv Hg2.
      constructor; [ eapply Hv; [ now left | eassumption | eassumption | eassumption ] |].
      eapply IH; [ reflexivity | reflexivity |]. intros. eapply Hv; [ now right | eassumption | eassumption | eassumption ].
  Qed.

  Lemma ll_correct k : ll_rel k.
  Proof.
    induction k as [k IHk] using lt_wf_rec1. intros e. revert k IHk.
    induction e using exp_ind';
      intros k IHk inside s e' s' rho1 rho2 Hl HG Hun Hdisfv Hdom Hnames Hsuf Henv Htops Hconsts.
    - (* Econstr *)
      destruct l as [| y ys].
      + (* a constant: kept and recorded *)
        cbn [lift] in Hl.
        set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inl t) (consts s); next := next s |}) in Hl.
        destruct (lift inside e s1) as [k' s1'] eqn:Hk. inv Hl. inv Hun.
        assert (Hprops := inline_bound_compat cenv (ncon (Econstr v t [] e)) G HG); destruct Hprops.
        eapply preord_exp_constr_compat_alt; [ now eauto | now eauto | now constructor | ].
        intros m vs1 vs2 Hlt Hg1 Hg2. simpl in Hg1, Hg2. inv Hg1. inv Hg2.
        eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := ncon e); simpl; lia |].
        eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | | eassumption | | | ].
        * constructor. intros z [z0 Hb Hfr]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
          eapply Hdisfv. constructor; [ now constructor | now constructor ].
        * eapply Union_Disjoint_l.
          -- eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ]; [ now sets |].
             intros z Hz. now constructor.
          -- eapply Disjoint_Included_l; [ eapply Dom_map_set_c |]. eapply Union_Disjoint_l.
             ++ eapply Disjoint_Singleton_l. eassumption.
             ++ eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ]; [ now sets |].
                intros z Hz. now constructor.
        * eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. now constructor.
        * eapply preord_env_P_extend; [| rewrite preord_val_eq; split; [ reflexivity | constructor ] ].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. now sets.
        * eapply tops_ok_set; [ eassumption |]. intros Hc. eapply Hnames. constructor; [ eassumption | now constructor ].
        * intros y c Hy Hc. destruct (Pos.eq_dec y v) as [-> | Hneq].
          -- simpl in Hc. rewrite M.gss in Hc. inv Hc. now rewrite M.gss.
          -- simpl in Hc. rewrite M.gso in Hc by assumption. rewrite M.gso by assumption.
             eapply Hconsts; [| eassumption ]. now constructor.
      + rewrite lift_Econstr_eq in Hl. inv Hun.
        destruct (inside && forallb (closed s) (y :: ys)) eqn:Hlift.
        * (* lifted *)
          assert (Hla := lift_args_spec (y :: ys) s).
          destruct (lift_args (y :: ys) s) as [ys' s1] eqn:Hla'.
          destruct Hla as [Hlen [Hlits [Hconsts' [[bs [Hbs Hbsn]] [Hnext Hall]]]]].
          set (s2 := {| bindings := (v, inl t, ys') :: bindings s1; lits := M.set v tt (lits s1);
                        consts := consts s1; next := next s1 |}) in Hl.
          assert (Hin : List.In (v, inl t, ys') (bindings sF)).
          { destruct Hsuf as [bs0 Hbs0]. assert (Hfr := proj1 lift_frame e inside s2). rewrite Hl in Hfr.
            destruct Hfr as [_ [[bs1 [Hbs1 _]] _]]. rewrite Hbs0, Hbs1. simpl.
            apply in_or_app. right. apply in_or_app. right. now left. }
          eapply preord_exp_Econstr_l. intros vs1 Hg1.
          edestruct Htops as [vs2 [Hg2 Hgv]]; [ exact Hin |].
          eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | eassumption
                      | eassumption | | eassumption | ].
          -- constructor. intros z [z0 Hb Hfr]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
             eapply Hdisfv. constructor; [ now constructor | now constructor ].
          -- eapply Union_Disjoint_l.
             ++ eapply Disjoint_Included_l; [ eapply Dom_map_set_tt |]. eapply Union_Disjoint_l.
                ** eapply Disjoint_Singleton_l. eassumption.
                ** rewrite Hlits. eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ];
                     [ now sets |]. intros z Hz. now constructor.
             ++ simpl. rewrite Hconsts'. eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ];
                  [ now sets |]. intros z Hz. now constructor.
          -- intros z Hz w Hget. destruct (Pos.eq_dec z v) as [-> | Hneq].
             ++ rewrite M.gss in Hget. inv Hget. eexists. split; [ eassumption |].
                rewrite preord_val_eq. split; [ reflexivity |].
                eapply Forall2_vals; [ eassumption | eassumption | eassumption |].
                intros y0 y0' v1 v2 Hy0 Hr Hgy0 Hgy0'. destruct Hr as [-> | [c0 [Hl0 [Hc0 Hin0]]]].
                ** edestruct Henv as [w2 [Hgw2 Hw2]]; [ now constructor | eassumption |].
                   rewrite Hgw2 in Hgy0'. inv Hgy0'. eapply preord_val_monotonic; [ eassumption | lia ].
                ** erewrite Hconsts in Hgy0; [| now constructor | eassumption ]. inv Hgy0.
                   edestruct Htops as [vs0 [Hg0 Hgv0]].
                   { destruct Hsuf as [bs0 Hbs0]. assert (Hfr := proj1 lift_frame e inside s2). rewrite Hl in Hfr.
                     destruct Hfr as [_ [[bs1 [Hbs1 _]] _]]. rewrite Hbs0, Hbs1. simpl.
                     apply in_or_app. right. apply in_or_app. right. right. exact Hin0. }
                   simpl in Hg0. inv Hg0. rewrite Hgv0 in Hgy0'. inv Hgy0'.
                   eapply preord_val_head_val. constructor.
             ++ rewrite M.gso in Hget by assumption.
                edestruct (Henv z) as [w2 [Hgw2 Hw2]]; [ eapply Free_Econstr2; [ congruence | eassumption ] | eassumption |].
                eexists. split; [ eassumption | eapply preord_val_monotonic; [ eassumption | lia ] ].
          -- intros z c Hz Hc. simpl in Hc. try rewrite Hconsts' in Hc.
             destruct (Pos.eq_dec z v) as [-> | Hneq].
             ++ exfalso. eapply Hdom. constructor; [ right; eexists; eassumption | now constructor ].
             ++ rewrite M.gso by assumption. eapply Hconsts; [| eassumption ]. eapply Free_Econstr2; [ congruence | eassumption ].
        * (* kept *)
          destruct (lift inside e s) as [k' s1'] eqn:Hk. inv Hl.
          assert (Hprops := inline_bound_compat cenv (ncon (Econstr v t (y :: ys) e)) G HG); destruct Hprops.
          eapply preord_exp_constr_compat; [ now eauto | now eauto | | ].
          { eapply Forall2_same. intros z Hz. eapply Henv. now constructor. }
          intros m vs1 vs2 Hlt Hall.
          eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := ncon e); simpl; lia |].
          eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | | eassumption | | | ].
          -- constructor. intros z [z0 Hb Hfr]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
             eapply Hdisfv. constructor; [ now constructor | now constructor ].
          -- eapply Disjoint_Included_r; [| exact Hdom ]. intros z Hz. now constructor.
          -- eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. now constructor.
          -- eapply preord_env_P_extend; [| rewrite preord_val_eq; split; [ reflexivity | eassumption ] ].
             eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
             normalize_occurs_free. now sets.
          -- eapply tops_ok_set; [ eassumption |]. intros Hc. eapply Hnames. constructor; [ eassumption | now constructor ].
          -- intros z c Hz Hc. destruct (Pos.eq_dec z v) as [-> | Hneq].
             ++ exfalso. eapply Hdom. constructor; [ right; eexists; eassumption | now constructor ].
             ++ rewrite M.gso by assumption. eapply Hconsts; [| eassumption ]. eapply Free_Econstr2; [ congruence | eassumption ].
    - (* Ecase [] *)
      cbn [lift] in Hl. unfold ret in Hl. inv Hl.
      assert (Hprops := inline_bound_compat cenv (ncon (Ecase v [])) G HG); destruct Hprops.
      eapply preord_exp_case_nil_compat. now eauto.
    - (* Ecase *)
      inv Hun. destruct (lift inside e s) as [e1' s1] eqn:He.
      destruct (lift_Ecase_shape2 inside v l s1) as [l' [s2 [Htl Hfst]]].
      rewrite (lift_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Htl) in Hl. inv Hl.
      assert (Hprops := inline_bound_compat cenv (ncon (Ecase v ((c, e) :: l))) G HG); destruct Hprops.
      assert (Hfr1 := proj1 lift_frame e inside s). rewrite He in Hfr1.
      assert (Hfr2 := proj1 lift_frame (Ecase v l) inside s1). rewrite Htl in Hfr2.
      eapply preord_exp_case_cons_compat; [ now eauto | now eauto | now eauto | assumption | | | ].
      + eapply Henv. now constructor.
      + intros m Hlt.
        eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := ncon e); rewrite ncon_Ecase_cons; lia |].
        eapply IHe; [ intros; eapply IHk; lia | eassumption | rewrite ncon_Ecase_cons in HG; lia | eassumption
                    | | | | | | | ].
        * constructor. intros z [z0 Hb Hfr]. eapply Hdisfv.
          constructor; [ eapply Bound_Ecase; [ eassumption | now left ] | now eapply Free_Ecase2 ].
        * eapply Disjoint_Included_r; [| exact Hdom ]. intros z Hz. eapply Bound_Ecase; [ eassumption | now left ].
        * eapply Disjoint_Included_r; [| eassumption ]. normalize_bound_var. now sets.
        * destruct Hsuf as [bs0 Hbs0]. destruct Hfr2 as [_ [[bs1 [Hbs1 _]] _]].
          exists (bs0 ++ bs1). rewrite Hbs0, Hbs1. now rewrite app_assoc.
        * eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          intros z Hz. now eapply Free_Ecase2.
        * assumption.
        * intros z c0 Hz Hc. eapply Hconsts; [ now eapply Free_Ecase2 | eassumption ].
      + eapply preord_exp_post_monotonic;
          [ eapply inline_bound_mon with (L1 := ncon (Ecase v l)); rewrite ncon_Ecase_cons; lia |].
        eapply (IHe0 k IHk inside s1); [ eassumption | rewrite ncon_Ecase_cons in HG; lia | eassumption | | | | eassumption
                                     | | eassumption | ].
        * constructor. intros z [z0 Hb Hfr]. eapply Hdisfv. constructor.
          -- normalize_bound_var. now right.
          -- now eapply Free_Ecase3.
        * constructor. intros z [z0 Hd Hb].
          destruct Hfr1 as [Hfr1 _]. destruct (Hfr1 z0) as [Hl1 Hc1].
          { intros Hc. eapply H5. constructor; eassumption. }
          eapply Hdom. constructor; [| normalize_bound_var; now right ].
          destruct Hd as [z1 [w Hw] | z1 [w Hw]]; [ left; eexists; rewrite <- Hl1; eassumption
                                                  | right; eexists; rewrite <- Hc1; eassumption ].
        * eapply Disjoint_Included_r; [| eassumption ]. normalize_bound_var. now sets.
        * eapply preord_env_P_antimon; [ eassumption |]. intros z Hz. now eapply Free_Ecase3.
        * intros z c0 Hz Hc. destruct Hfr1 as [Hfr1 _]. destruct (Hfr1 z) as [_ Hc1].
          { intros Hc'. eapply Hdisfv. constructor; [ eapply Bound_Ecase; [ eassumption | now left ] | now eapply Free_Ecase3 ]. }
          rewrite Hc1 in Hc. eapply Hconsts; [ now eapply Free_Ecase3 | eassumption ].
    - (* Eproj *)
      cbn [lift] in Hl. unfold bind, ret in Hl. destruct (lift inside e s) as [k' s1'] eqn:Hk. inv Hl. inv Hun.
      assert (Hprops := inline_bound_compat cenv (ncon (Eproj v t n v0 e)) G HG); destruct Hprops.
      eapply preord_exp_proj_compat; [ now eauto | now eauto | eapply Henv; now constructor | ].
      intros m w1 w2 Hlt Hw.
      eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | | eassumption | | | ].
      + constructor. intros z [z0 Hb Hfr]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
        eapply Hdisfv. constructor; [ now constructor | now constructor ].
      + eapply Disjoint_Included_r; [| exact Hdom ]. intros z Hz. now constructor.
      + eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. now constructor.
      + eapply preord_env_P_extend; [| eassumption ].
        eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
        normalize_occurs_free. now sets.
      + eapply tops_ok_set; [ eassumption |]. intros Hc. eapply Hnames. constructor; [ eassumption | now constructor ].
      + intros z c Hz Hc. destruct (Pos.eq_dec z v) as [-> | Hneq].
        * exfalso. eapply Hdom. constructor; [ right; eexists; eassumption | now constructor ].
        * rewrite M.gso by assumption. eapply Hconsts; [| eassumption ]. eapply Free_Eproj2; [ congruence | eassumption ].
    - (* Eletapp *)
      cbn [lift] in Hl. unfold bind, ret in Hl. destruct (lift inside e s) as [k' s1'] eqn:Hk. inv Hl. inv Hun.
      assert (Hprops := inline_bound_compat cenv (ncon (Eletapp x f ft ys e)) G HG); destruct Hprops.
      eapply preord_exp_letapp_compat; [ now eauto | now eauto | now eauto | | | ].
      + eapply Henv. constructor. now left.
      + eapply Forall2_same. intros z Hz. eapply Henv. constructor. now right.
      + intros m w1 w2 Hlt Hw.
        eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | | eassumption | | | ].
        * constructor. intros z [z0 Hb Hfr]. destruct (Pos.eq_dec z0 x) as [-> | Hneq]; [ contradiction |].
          eapply Hdisfv. constructor; [ now constructor | now constructor ].
        * eapply Disjoint_Included_r; [| exact Hdom ]. intros z Hz. now constructor.
        * eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. now constructor.
        * eapply preord_env_P_extend; [| eassumption ].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. now sets.
        * eapply tops_ok_set; [ eassumption |]. intros Hc. eapply Hnames. constructor; [ eassumption | now constructor ].
        * intros z c Hz Hc. destruct (Pos.eq_dec z x) as [-> | Hneq].
          -- exfalso. eapply Hdom. constructor; [ right; eexists; eassumption | now constructor ].
          -- rewrite M.gso by assumption. eapply Hconsts; [| eassumption ]. eapply Free_Eletapp2; [ congruence | eassumption ].
    - (* Efun *)
      cbn [lift] in Hl. unfold bind, ret in Hl.
      destruct (lift_fds f2 s) as [B' s1] eqn:HB. destruct (lift inside e s1) as [k' s2] eqn:Hk. inv Hl. inv Hun.
      assert (Hprops := inline_bound_compat cenv (ncon (Efun f2 e)) G HG); destruct Hprops.
      assert (HfrB := proj2 lift_frame f2 s). rewrite HB in HfrB.
      assert (Hfrk := proj1 lift_frame e inside s1). rewrite Hk in Hfrk.
      assert (HbvB := lift_bv_fds f2 s). assert (HnB := lift_names f2 s). rewrite HB in HbvB, HnB.
      simpl in HbvB, HnB.
      assert (Hbn := bodies_bv_names f2 ltac:(assumption)).
      assert (Hsuf1 : exists bs, bindings sF = bs ++ bindings s1).
      { destruct Hsuf as [bs0 Hbs0]. destruct Hfrk as [_ [[bs1 [Hbs1 _]] _]].
        exists (bs0 ++ bs1). rewrite Hbs0, Hbs1. now rewrite app_assoc. }
      eapply preord_exp_fun_compat; [ now eauto | now eauto | ].
      eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := ncon e); simpl; lia |].
      eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | | eassumption | | | ].
      + constructor. intros z [z0 Hb Hfr].
        destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z0) as [Hn | Hn].
        * eapply H3. constructor; [ eassumption | now eapply name_in_fundefs_bound_var_fundefs ].
        * eapply Hdisfv. constructor; [ now eapply Bound_Efun2 | now eapply Free_Efun1 ].
      + constructor. intros z [z0 Hd Hb].
        destruct HfrB as [HfrB _]. destruct (HfrB z0) as [Hl1 Hc1].
        { intros Hc. eapply H3. constructor; [ eassumption | now eapply bodies_bv_sub ]. }
        eapply Hdom. constructor; [| now eapply Bound_Efun2 ].
        destruct Hd as [z1 [w Hw] | z1 [w Hw]]; [ left; eexists; rewrite <- Hl1; eassumption
                                                | right; eexists; rewrite <- Hc1; eassumption ].
      + eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. now eapply Bound_Efun2.
      + intros z Hz w Hget.
        destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * rewrite def_funs_eq in Hget; [| eassumption ]. inv Hget.
          eexists. rewrite def_funs_eq; [| now apply HnB ]. split; [ reflexivity |].
          eapply ll_closures; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | assumption | | | | | eassumption
                              | | | ].
          -- eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdisfv ] ].
             ++ intros z0 Hz0. now eapply Bound_Efun1.
             ++ intros z0 Hz0. now eapply Free_Efun2.
          -- eapply Disjoint_Included_r; [| exact Hdom ]. intros z0 Hz0. now eapply Bound_Efun1.
          -- eapply Disjoint_Included_r; [| eassumption ]. intros z0 Hz0. now eapply Bound_Efun1.
          -- assumption.
          -- eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
             intros z0 Hz0. now eapply Free_Efun2.
          -- assumption.
          -- intros y c Hy Hc. eapply Hconsts; [ now eapply Free_Efun2 | eassumption ].
        * rewrite def_funs_neq in Hget; [| eassumption ].
          edestruct (Henv z) as [w2 [Hgw2 Hw2]]; [ now eapply Free_Efun1 | eassumption |].
          eexists. rewrite def_funs_neq; [| intros Hc; now apply Hn, HnB ].
          split; [ eassumption | eapply preord_val_monotonic; [ eassumption | lia ] ].
      + eapply tops_ok_def_funs; [ eassumption |].
        eapply Disjoint_Included_l; [ eapply name_in_fundefs_bound_var_fundefs |].
        eapply Disjoint_sym. eapply Disjoint_Included_r; [| eassumption ].
        intros z0 Hz0. now eapply Bound_Efun1.
      + intros z c Hz Hc.
        destruct HfrB as [HfrB _].
        destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * exfalso. destruct (HfrB z) as [_ Hc1].
          { intros Hc'. eapply Hbn. constructor; eassumption. }
          rewrite Hc1 in Hc. eapply Hdom. constructor; [ right; eexists; eassumption |].
          eapply Bound_Efun1. now eapply name_in_fundefs_bound_var_fundefs.
        * destruct (HfrB z) as [_ Hc1].
          { intros Hc'. eapply Hdisfv. constructor; [ eapply Bound_Efun1; now eapply bodies_bv_sub |].
            now eapply Free_Efun1. }
          rewrite Hc1 in Hc. rewrite def_funs_neq by assumption.
          eapply Hconsts; [ now eapply Free_Efun1 | eassumption ].
    - (* Eapp *)
      cbn [lift] in Hl. unfold ret in Hl. inv Hl.
      assert (Hprops := inline_bound_compat cenv (ncon (Eapp v t l)) G HG); destruct Hprops.
      eapply preord_exp_app_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + eapply Forall2_same. intros z Hz. eapply Henv. now constructor.
    - (* Eprim_val *)
      rewrite lift_Eprim_val_eq in Hl. inv Hun.
      destruct (inside && allocated_prim p) eqn:Hlift; cbv beta iota in Hl.
      + (* lifted *)
        set (s2 := {| bindings := (v, inr p, []) :: bindings s; lits := M.set v tt (lits s);
                      consts := consts s; next := next s |}) in Hl.
        assert (Hin : List.In (v, inr p, []) (bindings sF)).
        { destruct Hsuf as [bs0 Hbs0]. assert (Hfr := proj1 lift_frame e inside s2). rewrite Hl in Hfr.
          destruct Hfr as [_ [[bs1 [Hbs1 _]] _]]. rewrite Hbs0, Hbs1. simpl.
          apply in_or_app. right. apply in_or_app. right. now left. }
        edestruct Htops as [vs2 [Hg2 Hgv]]; [ exact Hin |]. simpl in Hg2. inv Hg2. simpl in Hgv.
        eapply preord_exp_Eprim_val_l.
        eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | eassumption
                    | eassumption | | eassumption | ].
        * constructor. intros z [z0 Hb Hfr]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
          eapply Hdisfv. constructor; [ now constructor | now constructor ].
        * eapply Union_Disjoint_l.
          -- eapply Disjoint_Included_l; [ eapply Dom_map_set_tt |]. eapply Union_Disjoint_l.
             ++ eapply Disjoint_Singleton_l. eassumption.
             ++ eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ];
                  [ now sets |]. intros z Hz. now constructor.
          -- simpl. eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ];
               [ now sets |]. intros z Hz. now constructor.
        * intros z Hz w Hget. destruct (Pos.eq_dec z v) as [-> | Hneq].
          -- rewrite M.gss in Hget. inv Hget. eexists. split; [ eassumption |].
             rewrite preord_val_eq. reflexivity.
          -- rewrite M.gso in Hget by assumption.
             edestruct (Henv z) as [w2 [Hgw2 Hw2]]; [ eapply Free_Eprim_val; [ congruence | eassumption ] | eassumption |].
             eexists. split; [ eassumption | eapply preord_val_monotonic; [ eassumption | lia ] ].
        * intros z c Hz Hc. simpl in Hc.
          destruct (Pos.eq_dec z v) as [-> | Hneq].
          -- exfalso. eapply Hdom. constructor; [ right; eexists; eassumption | now constructor ].
          -- rewrite M.gso by assumption. eapply Hconsts; [| eassumption ]. eapply Free_Eprim_val; [ congruence | eassumption ].
      + (* kept, and recorded *)
        set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inr p) (consts s); next := next s |}) in Hl.
        destruct (lift inside e s1) as [k' s1'] eqn:Hk. inv Hl.
        assert (Hprops := inline_bound_compat cenv (ncon (Eprim_val v p e)) G HG); destruct Hprops.
        eapply preord_exp_prim_val_compat; [ now eauto | now eauto | ].
        intros m Hlt.
        eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := ncon e); simpl; lia |].
        eapply IHe; [ intros; eapply IHk; lia | eassumption | simpl in HG; lia | eassumption | | | | eassumption | | | ].
        * constructor. intros z [z0 Hb Hfr]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
          eapply Hdisfv. constructor; [ now constructor | now constructor ].
        * eapply Union_Disjoint_l.
          -- eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ]; [ now sets |].
             intros z Hz. now constructor.
          -- eapply Disjoint_Included_l; [ eapply Dom_map_set_c |]. eapply Union_Disjoint_l.
             ++ eapply Disjoint_Singleton_l. eassumption.
             ++ eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdom ] ]; [ now sets |].
                intros z Hz. now constructor.
        * eapply Disjoint_Included_r; [| eassumption ]. intros z Hz. now constructor.
        * eapply preord_env_P_extend; [| rewrite preord_val_eq; reflexivity ].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. now sets.
        * eapply tops_ok_set; [ eassumption |]. intros Hc. eapply Hnames. constructor; [ eassumption | now constructor ].
        * intros y c Hy Hc. destruct (Pos.eq_dec y v) as [-> | Hneq].
          -- simpl in Hc. rewrite M.gss in Hc. inv Hc. now rewrite M.gss.
          -- simpl in Hc. rewrite M.gso in Hc by assumption. rewrite M.gso by assumption.
             eapply Hconsts; [| eassumption ]. eapply Free_Eprim_val; [ congruence | eassumption ].
    - (* Eprim *)
      cbn [lift] in Hl. unfold bind, ret in Hl. destruct (lift inside e s) as [k' s1'] eqn:Hk. inv Hl.
      assert (Hprops := inline_bound_compat cenv (ncon (Eprim v p l e)) G HG); destruct Hprops.
      eapply preord_exp_prim_compat; [ now eauto |].
      eapply Forall2_same. intros z Hz. eapply Henv. now constructor.
    - (* Ehalt *)
      cbn [lift] in Hl. unfold ret in Hl. inv Hl.
      assert (Hprops := inline_bound_compat cenv (ncon (Ehalt v)) G HG); destruct Hprops.
      eapply preord_exp_halt_compat; [ now eauto | now eauto | ].
      eapply Henv. now constructor.
  Qed.

End LLSem.


(** * The lifted data *)

(* From the last to the first: the arguments of each are lifted before it *)
Fixpoint wfb (bs : list (var * lit_head * list var)) : Prop :=
  match bs with
  | [] => True
  | (x, c, ys) :: bs' =>
    (forall y, List.In y ys -> List.In y (names bs')) /\ ~ List.In x (names bs') /\ wfb bs'
  end.

Definition ok_state (n0 : var) (s : lifted) :=
  wfb (bindings s) /\
  (forall x, Dom_map (lits s) x -> List.In x (names (bindings s)) /\ (x < n0)%positive) /\
  (forall x, List.In x (names (bindings s)) -> Dom_map (lits s) x \/ (n0 <= x /\ x < next s)%positive) /\
  (n0 <= next s)%positive.

Lemma lift_args_ok n0 ys s :
  ok_state n0 s ->
  let (ys', s') := lift_args ys s in
  ok_state n0 s' /\ lits s' = lits s /\
  (forall y', List.In y' ys' -> (exists y, List.In y ys /\ y' = y /\ M.get y (lits s) <> None) \/
                             List.In y' (names (bindings s')) \/
                             (exists y, List.In y ys /\ y' = y /\ M.get y (lits s) = None /\ M.get y (consts s) = None)).
Proof.
  revert s. induction ys as [| y ys IH]; intros s Hok; simpl.
  - split; [ assumption | split; [ reflexivity | intros ? [] ] ].
  - destruct (M.get y (lits s)) eqn:Hl; [| destruct (M.get y (consts s)) as [c |] eqn:Hc ].
    + specialize (IH s Hok). destruct (lift_args ys s) as [zs s'] eqn:Hla.
      destruct IH as [Hok' [Hlits Hys]].
      split; [ assumption | split; [ assumption |] ].
      intros y' [-> | Hin].
      * left. exists y'. split; [ now left | split; [ reflexivity | congruence ] ].
      * destruct (Hys y' Hin) as [[y0 [Hy0 [-> Hl0]]] | [Hn | [y0 [Hy0 [-> Hl0]]]]].
        -- left. exists y0. split; [ now right | auto ].
        -- now right; left.
        -- right; right. exists y0. split; [ now right | auto ].
    + set (s1 := {| bindings := (next s, c, []) :: bindings s; lits := lits s;
                    consts := consts s; next := Pos.succ (next s) |}).
      assert (Hok1 : ok_state n0 s1).
      { destruct Hok as [Hwf [Hdl [Hnl Hn0]]]. split; [| split; [| split ] ]; simpl.
        - split; [ intros ? [] |]. split; [| assumption ].
          intros Hc'. destruct (Hnl _ Hc') as [Hd | Hr]; [ | lia ].
          destruct (Hdl _ Hd) as [_ Hlt]. lia.
        - intros x Hx. destruct (Hdl x Hx) as [Hin Hlt]. split; [ now right | assumption ].
        - intros x [<- | Hin]; [ right; lia |]. destruct (Hnl x Hin) as [Hd | Hr]; [ now left | right; lia ].
        - lia. }
      specialize (IH s1 Hok1). destruct (lift_args ys s1) as [zs s'] eqn:Hla.
      destruct IH as [Hok' [Hlits Hys]].
      assert (Hfr := lift_args_spec ys s1). rewrite Hla in Hfr. destruct Hfr as [_ [_ [_ [[bs [Hbs _]] _]]]].
      split; [ assumption | split; [ assumption |] ].
      intros y' [<- | Hin].
      * right; left. rewrite Hbs. unfold names. rewrite map_app. apply in_or_app. right. now left.
      * destruct (Hys y' Hin) as [[y0 [Hy0 [-> Hl0]]] | [Hn | [y0 [Hy0 [-> Hl0]]]]].
        -- left. exists y0. split; [ now right | auto ].
        -- now right; left.
        -- right; right. exists y0. split; [ now right | auto ].
    + specialize (IH s Hok). destruct (lift_args ys s) as [zs s'] eqn:Hla.
      destruct IH as [Hok' [Hlits Hys]].
      split; [ assumption | split; [ assumption |] ].
      intros y' [<- | Hin].
      * right; right. exists y. split; [ now left | auto ].
      * destruct (Hys y' Hin) as [[y0 [Hy0 [-> Hl0]]] | [Hn | [y0 [Hy0 [-> Hl0]]]]].
        -- left. exists y0. split; [ now right | auto ].
        -- now right; left.
        -- right; right. exists y0. split; [ now right | auto ].
Qed.

Lemma lift_ok n0 :
  (forall e inside s, ok_state n0 s -> (forall x, bound_var e x -> (x < n0)%positive) ->
     Disjoint _ (Dom_map (lits s)) (bound_var e) -> unique_bindings e ->
     ok_state n0 (snd (lift inside e s))) /\
  (forall B s, ok_state n0 s -> (forall x, bound_var_fundefs B x -> (x < n0)%positive) ->
     Disjoint _ (Dom_map (lits s)) (bound_var_fundefs B) -> unique_bindings_fundefs B ->
     ok_state n0 (snd (lift_fds B s))).
Proof.
  exp_defs_induction IHe IHl IHB; [ intros inside s Hok Hlt Hdis Hun .. | intros s Hok Hlt Hdis Hun | intros s Hok Hlt Hdis Hun ].
  - destruct l as [| y ys].
    + cbn [lift]. inv Hun.
      set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inl t) (consts s); next := next s |}).
      assert (Hok1 : ok_state n0 s1) by exact Hok.
      specialize (IHe inside s1 Hok1). destruct (lift inside e s1) as [k' s'] eqn:Hk. simpl in *.
      eapply IHe; [ intros x Hx; apply Hlt; now constructor | | assumption ].
      eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now constructor.
    + rewrite lift_Econstr_eq. inv Hun. destruct (inside && forallb (closed s) (y :: ys)) eqn:Hlift.
      * assert (Hla := lift_args_ok n0 (y :: ys) s Hok). destruct (lift_args (y :: ys) s) as [ys' s1] eqn:Hargs.
        destruct Hla as [Hok1 [Hlits Hys]].
        set (s2 := {| bindings := (v, inl t, ys') :: bindings s1; lits := M.set v tt (lits s1);
                      consts := consts s1; next := next s1 |}).
        assert (Hv : ~ Dom_map (lits s1) v).
        { rewrite Hlits. intros Hc. eapply Hdis. constructor; [ eassumption | now constructor ]. }
        assert (Hvlt : (v < n0)%positive) by (apply Hlt; now constructor).
        assert (Hok2 : ok_state n0 s2).
        { destruct Hok1 as [Hwf [Hdl [Hnl Hn0]]]. split; [| split; [| split ] ]; simpl.
          - split; [| split; [| assumption ] ].
            + intros y' Hy'. destruct (Hys y' Hy') as [[y0 [Hy0 [-> Hl0]]] | [Hn | [y0 [Hy0 [-> [Hl0 Hc0]]]]]].
              * destruct (M.get y0 (lits s)) eqn:Hg; [| congruence ]. rewrite <- Hlits in Hg.
                eapply Hdl. eexists; eassumption.
              * assumption.
              * exfalso. apply andb_prop in Hlift. destruct Hlift as [_ Hall].
                eapply forallb_forall in Hall; [| eassumption ]. unfold closed in Hall.
                rewrite Hl0, Hc0 in Hall. discriminate.
            + intros Hc. destruct (Hnl _ Hc) as [Hd | Hr]; [ contradiction | lia ].
          - intros x [w Hw]. destruct (Pos.eq_dec x v) as [-> | Hneq]; [ split; [ now left | assumption ] |].
            rewrite M.gso in Hw by assumption. destruct (Hdl x) as [Hin Hxl]; [ eexists; eassumption |].
            split; [ now right | assumption ].
          - intros x [<- | Hin]; [ left; eexists; apply M.gss |].
            destruct (Hnl x Hin) as [[w Hw] | Hr]; [| now right ].
            left. destruct (Pos.eq_dec x v) as [-> | Hneq]; [ eexists; apply M.gss |].
            eexists. rewrite M.gso by assumption. eassumption.
          - assumption. }
        specialize (IHe inside s2 Hok2). destruct (lift inside e s2) as [k' s'] eqn:Hk. simpl in *.
        eapply IHe; [ intros x Hx; apply Hlt; now constructor | | assumption ].
        constructor. intros z [z0 [w Hw] Hb]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
        simpl in Hw. rewrite M.gso, Hlits in Hw by assumption.
        eapply Hdis. constructor; [ eexists; eassumption | now constructor ].
      * specialize (IHe inside s Hok). destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in *.
        eapply IHe; [ intros x Hx; apply Hlt; now constructor | | assumption ].
        eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now constructor.
  - cbn [lift]. unfold ret. exact Hok.
  - inv Hun. specialize (IHe inside s Hok). assert (Hfr := proj1 lift_frame e inside s).
    destruct (lift inside e s) as [e' s1] eqn:He. simpl in IHe.
    destruct (lift_Ecase_shape inside v l s1) as [l' [s2 Hl]].
    rewrite (lift_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl). simpl.
    specialize (IHl inside s1). rewrite Hl in IHl. simpl in IHl. eapply IHl.
    + eapply IHe; [ intros x Hx; apply Hlt; now apply bound_var_Ecase_hd | | assumption ].
      eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now apply bound_var_Ecase_hd.
    + intros x Hx. apply Hlt. now apply bound_var_Ecase_tl.
    + constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ Hfr) in Hd.
      * eapply Hdis. constructor; [ eassumption | now apply bound_var_Ecase_tl ].
      * intros Hc. match goal with H : Disjoint _ (bound_var e) _ |- _ => eapply H end. constructor; eassumption.
    + assumption.
  - inv Hun. cbn [lift]. unfold bind, ret. specialize (IHe inside s Hok).
    destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in *.
    eapply IHe; [ intros x Hx; apply Hlt; now constructor | | assumption ].
    eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now constructor.
  - inv Hun. cbn [lift]. unfold bind, ret. specialize (IHe inside s Hok).
    destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in *.
    eapply IHe; [ intros x0 Hx; apply Hlt; now constructor | | assumption ].
    eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now constructor.
  - inv Hun. cbn [lift]. unfold bind, ret.
    assert (HfrB := proj2 lift_frame f2 s). specialize (IHB s Hok).
    destruct (lift_fds f2 s) as [B' s1] eqn:HB. simpl in *.
    specialize (IHe inside s1). destruct (lift inside e s1) as [k' s2] eqn:Hk. simpl in *.
    eapply IHe.
    + eapply IHB; [ intros x Hx; apply Hlt; now eapply Bound_Efun1 | | assumption ].
      eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now eapply Bound_Efun1.
    + intros x Hx. apply Hlt. now eapply Bound_Efun2.
    + constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ HfrB) in Hd.
      * eapply Hdis. constructor; [ eassumption | now eapply Bound_Efun2 ].
      * intros Hc. eapply bodies_bv_sub in Hc.
        match goal with H : Disjoint _ (bound_var e) _ |- _ => eapply H end. constructor; eassumption.
    + assumption.
  - cbn [lift]. unfold ret. exact Hok.
  - inv Hun. rewrite lift_Eprim_val_eq. destruct (inside && allocated_prim p); cbv beta iota.
    + set (s2 := {| bindings := (v, inr p, []) :: bindings s; lits := M.set v tt (lits s);
                    consts := consts s; next := next s |}).
      assert (Hv : ~ Dom_map (lits s) v).
      { intros Hc. eapply Hdis. constructor; [ eassumption | now constructor ]. }
      assert (Hvlt : (v < n0)%positive) by (apply Hlt; now constructor).
      assert (Hok2 : ok_state n0 s2).
      { destruct Hok as [Hwf [Hdl [Hnl Hn0]]]. split; [| split; [| split ] ]; simpl.
        - split; [ intros ? [] |]. split; [| assumption ].
          intros Hc. destruct (Hnl _ Hc) as [Hd | Hr]; [ contradiction | lia ].
        - intros x [w Hw]. destruct (Pos.eq_dec x v) as [-> | Hneq]; [ split; [ now left | assumption ] |].
          rewrite M.gso in Hw by assumption. destruct (Hdl x) as [Hin Hxl]; [ eexists; eassumption |].
          split; [ now right | assumption ].
        - intros x [<- | Hin]; [ left; eexists; apply M.gss |].
          destruct (Hnl x Hin) as [[w Hw] | Hr]; [| now right ].
          left. destruct (Pos.eq_dec x v) as [-> | Hneq]; [ eexists; apply M.gss |].
          eexists. rewrite M.gso by assumption. eassumption.
        - assumption. }
      specialize (IHe inside s2 Hok2). destruct (lift inside e s2) as [k' s'] eqn:Hk. simpl in *.
      eapply IHe; [ intros x Hx; apply Hlt; now constructor | | assumption ].
      constructor. intros z [z0 [w Hw] Hb]. destruct (Pos.eq_dec z0 v) as [-> | Hneq]; [ contradiction |].
      simpl in Hw. rewrite M.gso in Hw by assumption.
      eapply Hdis. constructor; [ eexists; eassumption | now constructor ].
    + set (s1 := {| bindings := bindings s; lits := lits s; consts := M.set v (inr p) (consts s); next := next s |}).
      assert (Hok1 : ok_state n0 s1) by exact Hok.
      specialize (IHe inside s1 Hok1). destruct (lift inside e s1) as [k' s'] eqn:Hk. simpl in *.
      eapply IHe; [ intros x Hx; apply Hlt; now constructor | | assumption ].
      eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now constructor.
  - inv Hun. cbn [lift]. unfold bind, ret. specialize (IHe inside s Hok).
    destruct (lift inside e s) as [k' s'] eqn:Hk. simpl in *.
    eapply IHe; [ intros x Hx; apply Hlt; now constructor | | assumption ].
    eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now constructor.
  - cbn [lift]. unfold ret. exact Hok.
  - inversion Hun as [ ? ? ? ? ? Hfe HfB Hdeys HdBys HdeB Hfys Hnd Hue HuB |]; subst.
    cbn [lift_fds]. unfold bind, ret.
    assert (Hfr1 := proj1 lift_frame e true s). specialize (IHe true s Hok).
    destruct (lift true e s) as [e' s1] eqn:He. simpl in *.
    specialize (IHB s1). destruct (lift_fds f5 s1) as [B' s2] eqn:HB. simpl in *.
    eapply IHB.
    + eapply IHe; [ intros x Hx; apply Hlt; now eapply Bound_Fcons3 | | assumption ].
      eapply Disjoint_Included_r; [| exact Hdis ]. intros z Hz. now eapply Bound_Fcons3.
    + intros x Hx. apply Hlt. now eapply Bound_Fcons2.
    + constructor. intros z [z0 Hd Hb]. eapply (Dom_lits_frame _ _ _ _ Hfr1) in Hd.
      * eapply Hdis. constructor; [ eassumption | now eapply Bound_Fcons2 ].
      * intros Hc. eapply HdeB. constructor; eassumption.
    + assumption.
  - exact Hok.
Qed.

(** The lifted data at the start of the output *)

Definition wrap (bs : list (var * lit_head * list var)) (e : exp) : exp :=
  fold_left (fun k b => let '(x, h, ys) := b in build_lit x h ys k) bs e.

Lemma wrap_cons x c ys bs e : wrap ((x, c, ys) :: bs) e = wrap bs (build_lit x c ys e).
Proof. reflexivity. Qed.

Lemma wfb_args bs : wfb bs ->
  forall x c ys y, List.In (x, c, ys) bs -> List.In y ys -> List.In y (names bs).
Proof.
  induction bs as [| [[x' c'] ys'] bs IH]; intros Hwf x c ys y Hin Hy; [ destruct Hin |].
  destruct Hwf as [Hargs [Hx Hwf]]. destruct Hin as [Heq | Hin].
  - inv Heq. right. now apply Hargs.
  - right. eapply IH; eassumption.
Qed.

Lemma wrap_bv bs e : bound_var (wrap bs e) <--> FromList (names bs) :|: bound_var e.
Proof.
  revert e. induction bs as [| [[x c] ys] bs IH]; intros e.
  - simpl. normalize_sets. now sets.
  - rewrite wrap_cons, IH, bound_var_build_lit. simpl. normalize_sets. now sets.
Qed.

Lemma wrap_fv bs e : wfb bs ->
  occurs_free (wrap bs e) \subset occurs_free e \\ FromList (names bs).
Proof.
  revert e. induction bs as [| [[x c] ys] bs IH]; intros e Hwf.
  - simpl. normalize_sets. now sets.
  - destruct Hwf as [Hargs [Hx Hwf]]. rewrite wrap_cons.
    eapply Included_trans; [ eapply IH; assumption |].
    intros z [Hz Hzn]. apply occurs_free_build_lit in Hz. simpl. destruct Hz as [z Hz | z [Hz Hzx]].
    + exfalso. apply Hzn. now apply Hargs.
    + constructor; [ assumption |]. intros [Hc | Hc]; [ apply Hzx; subst; constructor | contradiction ].
Qed.

Lemma wrap_ub bs e : wfb bs -> Disjoint _ (FromList (names bs)) (bound_var e) -> unique_bindings e ->
  unique_bindings (wrap bs e).
Proof.
  revert e. induction bs as [| [[x c] ys] bs IH]; intros e Hwf Hdis Hun; [ assumption |].
  destruct Hwf as [Hargs [Hx Hwf]]. rewrite wrap_cons. eapply IH; [ assumption | |].
  - rewrite bound_var_build_lit. eapply Union_Disjoint_r.
    + eapply Disjoint_Included_l; [| exact Hdis ]. simpl. normalize_sets. now sets.
    + eapply Disjoint_Singleton_r. assumption.
  - eapply unique_bindings_build_lit; [| assumption ]. intros Hc. eapply Hdis. constructor; [ now left | eassumption ].
Qed.

(* The environment after the lifted data *)
Fixpoint run_b (bs : list (var * lit_head * list var)) (rho : env) : option env :=
  match bs with
  | [] => Some rho
  | (x, c, ys) :: bs' =>
    match run_b bs' rho with
    | Some rho' =>
      match get_list ys rho' with
      | Some vs => Some (M.set x (head_val c vs) rho')
      | None => None
      end
    | None => None
    end
  end.

Lemma get_list_all_some (ys : list var) (rho : env) :
  (forall y, List.In y ys -> exists v, M.get y rho = Some v) -> exists vs, get_list ys rho = Some vs.
Proof.
  induction ys as [| y ys IH]; intros H; [ eexists; reflexivity |].
  destruct (H y (or_introl eq_refl)) as [v Hv]. destruct IH as [vs Hvs]; [ intros; eapply H; now right |].
  exists (v :: vs). simpl. now rewrite Hv, Hvs.
Qed.

Lemma run_b_ok bs rho : wfb bs ->
  exists rho', run_b bs rho = Some rho' /\
          (forall x c ys, List.In (x, c, ys) bs ->
                     exists vs, get_list ys rho' = Some vs /\ M.get x rho' = Some (head_val c vs)) /\
          (forall y, ~ List.In y (names bs) -> M.get y rho' = M.get y rho).
Proof.
  induction bs as [| [[x c] ys] bs IH]; intros Hwf.
  - exists rho. split; [ reflexivity | split; [ intros ? ? ? [] | auto ] ].
  - destruct Hwf as [Hargs [Hx Hwf]]. destruct (IH Hwf) as [rho1 [Hrun [Htops Hfr]]].
    assert (Hargs' := wfb_args _ Hwf).
    edestruct (get_list_all_some ys rho1) as [vs Hvs].
    { intros y Hy. apply Hargs in Hy. unfold names in Hy. apply in_map_iff in Hy.
      destruct Hy as [[[z c'] zs] [Heq Hin]]. simpl in Heq. subst.
      destruct (Htops _ _ _ Hin) as [vs' [_ Hg]]. eauto. }
    exists (M.set x (head_val c vs) rho1). simpl. rewrite Hrun, Hvs. split; [ reflexivity |].
    split.
    + intros z c' zs [Heq | Hin].
      * inv Heq. exists vs. split; [| apply M.gss ].
        rewrite get_list_set_neq; [ assumption |]. intros Hc. now apply Hx, Hargs.
      * destruct (Htops _ _ _ Hin) as [vs' [Hg1 Hg2]]. exists vs'. split.
        -- rewrite get_list_set_neq; [ assumption |]. intros Hc. apply Hx. eapply Hargs'; eassumption.
        -- rewrite M.gso; [ assumption |]. intros ->. apply Hx. eapply names_In. eassumption.
    + intros y Hy. rewrite M.gso; [ apply Hfr; intros Hc; apply Hy; now right |].
      intros ->. apply Hy. now left.
Qed.

Lemma preord_exp_wrap cenv G k L bs rho1 rho2 rho2' e1 e2 :
  run_b bs rho2 = Some rho2' ->
  preord_exp cenv (inline_bound L G) (inline_bound G G) k (e1, rho1) (e2, rho2') ->
  preord_exp cenv (inline_bound L G) (inline_bound G G) k (e1, rho1) (wrap bs e2, rho2).
Proof.
  revert e2 rho2'. induction bs as [| [[x c] ys] bs IH]; intros e2 rho2' Hrun Hexp.
  - inv Hrun. assumption.
  - simpl in Hrun. destruct (run_b bs rho2) as [rho1' |] eqn:Hr; [| discriminate ].
    destruct (get_list ys rho1') as [vs |] eqn:Hg; [| discriminate ]. inv Hrun.
    rewrite wrap_cons. eapply IH; [ reflexivity |].
    destruct c as [c | p]; simpl.
    + eapply preord_exp_Econstr_r; eassumption.
    + eapply preord_exp_Eprim_val_r; eassumption.
Qed.


(** * The pass *)

Theorem lift_literals_correct_top cenv e c :
  well_scoped e -> (max_var e 1 < state.next_var c)%positive ->
  exists e' c',
    lift_literals e c = (e', c') /\
    well_scoped e' /\ occurs_free e' \subset occurs_free e /\
    (max_var e' 1 < state.next_var c')%positive /\
    (forall k rho1 rho2,
        preord_env_P cenv (inline_bound (ncon e) (ncon e)) (occurs_free e) k rho1 rho2 ->
        preord_exp cenv (inline_bound (ncon e) (ncon e)) (inline_bound (ncon e) (ncon e)) k
                   (e, rho1) (e', rho2)).
Proof.
  intros [Hun Hdis] Hmax.
  destruct c as [n ct it ft cenv' fenv nenv imap log]. simpl in Hmax.
  unfold lift_literals.
  set (s0 := {| bindings := []; lits := M.empty unit; consts := M.empty lit_head; next := n |}).
  destruct (lift false e s0) as [e1 sF] eqn:Hl.
  eexists _, _. split; [ reflexivity |]. simpl. fold (wrap (bindings sF) e1).
  assert (Hbvn : forall x, bound_var e x -> (x < n)%positive).
  { intros x Hx. eapply Pos.le_lt_trans; [ eapply bound_var_leq_max_var; eassumption | exact Hmax ]. }
  assert (Hfvn : forall x, occurs_free e x -> (x < n)%positive).
  { intros x Hx. eapply Pos.le_lt_trans; [ eapply occurs_free_leq_max_var; eassumption | exact Hmax ]. }
  assert (Hdom0 : Disjoint _ (Dom_map (lits s0)) (bound_var e)).
  { constructor. intros z [z0 [w Hw] _]. simpl in Hw. rewrite M.gempty in Hw. discriminate. }
  assert (Hok : ok_state n sF).
  { assert (Hok0 : ok_state n s0).
    { split; [ exact I |]. split; [ intros x [w Hw]; simpl in Hw; rewrite M.gempty in Hw; discriminate |].
      split; [ intros x [] | simpl; lia ]. }
    assert (H := proj1 (lift_ok n) e false s0 Hok0 Hbvn Hdom0 Hun). rewrite Hl in H. exact H. }
  destruct Hok as [Hwf [Hdl [Hnl Hn0]]].
  assert (Hv := proj1 lift_vars e false s0 Hun Hdom0). rewrite Hl in Hv. destruct Hv as [Hun1 [Hdis1 Hfv1]].
  assert (Hbv1 := lift_bv_exp e false s0). rewrite Hl in Hbv1. simpl in Hbv1.
  assert (Hfr := proj1 lift_frame e false s0). rewrite Hl in Hfr.
  assert (Hlits : forall x, Dom_map (lits sF) x -> bound_var e x).
  { intros x Hx. destruct (Classical_Prop.classic (bound_var e x)) as [Hb | Hb]; [ assumption |].
    exfalso. eapply (Dom_lits_frame _ _ _ _ Hfr Hb) in Hx. destruct Hx as [w Hw]. simpl in Hw.
    rewrite M.gempty in Hw. discriminate. }
  (* the names of the lifted data are lifted variables or new ones *)
  assert (Hnames : forall x, List.In x (names (bindings sF)) -> bound_var e x \/ (n <= x)%positive).
  { intros x Hx. destruct (Hnl x Hx) as [Hd | Hr]; [ left; now apply Hlits | right; lia ]. }
  assert (Hnfv : Disjoint _ (FromList (names (bindings sF))) (occurs_free e)).
  { constructor. intros z [z0 Hz Hf]. destruct (Hnames z0 Hz) as [Hb | Hge].
    - eapply Hdis. constructor; eassumption.
    - specialize (Hfvn z0 Hf). lia. }
  assert (Hnbv : Disjoint _ (FromList (names (bindings sF))) (bound_var e1)).
  { constructor. intros z [z0 Hz Hb]. destruct (Hnl z0 Hz) as [Hd | Hr].
    - eapply Hdis1. constructor; eassumption.
    - apply Hbv1 in Hb. specialize (Hbvn z0 Hb). lia. }
  assert (Hfvw : occurs_free (wrap (bindings sF) e1) \subset occurs_free e).
  { eapply Included_trans; [ eapply wrap_fv; eassumption |]. intros z [Hz Hzn].
    destruct (Hfv1 z Hz) as [Hz' | [_ Hd]]; [ assumption |]. exfalso. apply Hzn. now apply Hdl. }
  split; [ split |].
  - eapply wrap_ub; eassumption.
  - rewrite wrap_bv. eapply Union_Disjoint_l.
    + eapply Disjoint_Included_r; [ eassumption | assumption ].
    + eapply Disjoint_Included; [ eassumption | eassumption | assumption ].
  - split; [ assumption | split ].
    + assert (Hm := max_var_subset (wrap (bindings sF) e1)).
      destruct Hm as [z Hz | z Hz].
      * apply wrap_bv in Hz. destruct Hz as [z Hz | z Hz].
        -- destruct (Hnl z Hz) as [Hd | Hr]; [| lia ]. apply Hlits in Hd. specialize (Hbvn z Hd). lia.
        -- apply Hbv1 in Hz. specialize (Hbvn z Hz). lia.
      * apply Hfvw in Hz. specialize (Hfvn z Hz). lia.
    + intros k rho1 rho2 Henv.
      destruct (run_b_ok (bindings sF) rho2 Hwf) as [rho2' [Hrun [Htops Hframe]]].
      eapply preord_exp_wrap; [ eassumption |].
      eapply ll_correct with (s := s0) (inside := false) (s' := sF).
      * eapply wfb_args. eassumption.
      * eassumption.
      * lia.
      * assumption.
      * assumption.
      * eapply Union_Disjoint_l; [ assumption |].
        constructor. intros z [z0 [w Hw] _]. simpl in Hw. rewrite M.gempty in Hw. discriminate.
      * assumption.
      * exists []. reflexivity.
      * intros x Hx v Hget. rewrite Hframe.
        -- now eapply Henv.
        -- intros Hc. eapply Hnfv. constructor; eassumption.
      * exact Htops.
      * intros y c Hy Hc. simpl in Hc. rewrite M.gempty in Hc. discriminate.
Qed.
