(* Correctness of [unthunk] *)

From Stdlib Require Import Lists.List NArith.BinNat PArith.BinPos micromega.Lia
     Sets.Ensembles Relations.Relations Arith Logic.Classical_Prop.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.Ensembles_util
        LambdaANF.List_util LambdaANF.tactics LambdaANF.map_util LambdaANF.set_util
        LambdaANF.functions LambdaANF.term_util LambdaANF.algebra
        LambdaANF.logical_relations LambdaANF.bounds LambdaANF.div_bound
        LambdaANF.merge_dup_funs LambdaANF.case_inline LambdaANF.case_inline_correct.
Require Import LambdaANF.unthunk.

Import ListNotations.

Close Scope Z_scope.
Local Open Scope alg_scope.


(* Inclusions between unions *)
Ltac inv_union :=
  repeat match goal with
         | H : Ensembles.In _ (_ :|: _) _ |- _ => inv H
         | H : Ensembles.In _ (Empty_set _) _ |- _ => inv H
         | H : (_ :|: _) _ |- _ => inv H
         end.

Ltac in_union := first [ eassumption | (left; in_union) | (right; in_union) ].

Ltac union_tac :=
  let z := fresh "z" in
  let Hz := fresh "Hz" in
  intros z Hz; inv_union; in_union.

(** * Code that only builds data and functions *)

(* [e] binds constructors, literals and functions, and returns a variable *)
Fixpoint pre (e : exp) : bool :=
  match e with
  | Econstr _ _ _ k | Eprim_val _ _ k | Efun _ k => pre k
  | Ehalt _ => true
  | _ => false
  end.

Lemma cheap_pre d e : cheap d e = true -> pre e = true.
Proof.
  induction e; simpl; intros H; try discriminate; auto.
  destruct l; [ auto |]. apply andb_prop in H. destruct H. auto.
Qed.

Lemma pre_result e : pre e = true -> exists v, result e = Some v.
Proof. induction e; simpl; intros H; try discriminate; eauto. Qed.

Lemma result_pre e v : result e = Some v -> pre e = true.
Proof. induction e; simpl; intros H; try discriminate; eauto. Qed.

(* The variables that [e] binds before it returns *)
Fixpoint pre_bv (e : exp) : Ensemble var :=
  match e with
  | Econstr x _ _ k | Eprim_val x _ k => x |: pre_bv k
  | Efun B k => name_in_fundefs B :|: pre_bv k
  | _ => Empty_set _
  end.

Lemma pre_bv_bound_var e : pre_bv e \subset bound_var e.
Proof.
  induction e; simpl; try now sets.
  - normalize_bound_var. now sets.
  - normalize_bound_var. eapply Union_Included; [| now sets ].
    intros z Hz. left. now eapply name_in_fundefs_bound_var_fundefs.
  - normalize_bound_var. now sets.
Qed.

(* The variable that [e] returns is free in [e] or bound before it returns *)
Lemma result_var e v :
  result e = Some v -> occurs_free e v \/ pre_bv e v.
Proof.
  induction e; simpl; intros H; try discriminate.
  - destruct (IHe H) as [Hf | Hb]; [| right; now right ].
    destruct (Pos.eq_dec v v0) as [-> | Hneq]; [ right; now left |].
    left. eapply Free_Econstr2; eauto.
  - destruct (IHe H) as [Hf | Hb]; [| right; now right ].
    destruct (Decidable_name_in_fundefs f) as [Hdec]. destruct (Hdec v) as [Hn | Hn].
    + right. now left.
    + left. eapply Free_Efun1; eauto.
  - destruct (IHe H) as [Hf | Hb]; [| right; now right ].
    destruct (Pos.eq_dec v v0) as [-> | Hneq]; [ right; now left |].
    left. eapply Free_Eprim_val; eauto.
  - inv H. left. constructor.
Qed.

Lemma splice_bv e K v :
  result e = Some v ->
  bound_var (splice e K) <--> bound_var e :|: bound_var (K v).
Proof.
  induction e; simpl; intros H; try discriminate.
  - repeat normalize_bound_var. rewrite IHe by assumption. split; union_tac.
  - repeat normalize_bound_var. rewrite IHe by assumption. split; union_tac.
  - repeat normalize_bound_var. rewrite IHe by assumption. split; union_tac.
  - inv H. normalize_bound_var. split; union_tac.
Qed.

(* The free variables of [splice e K], from above *)
Lemma splice_fv e K v :
  result e = Some v ->
  occurs_free (splice e K) \subset occurs_free e :|: (occurs_free (K v) \\ pre_bv e).
Proof.
  induction e; simpl; intros H; try discriminate.
  - repeat normalize_occurs_free. specialize (IHe H).
    intros z Hz. inv Hz; [ now left; left |]. inv H0. apply IHe in H1. inv H1.
    + left. right. constructor; assumption.
    + inv H0. right. constructor; [ assumption |]. intros Hc. inv Hc; [| contradiction ].
      inv H0. now apply H2.
  - repeat normalize_occurs_free. specialize (IHe H).
    intros z Hz. inv Hz; [ now left; left |]. inv H0. apply IHe in H1. inv H1.
    + left. right. constructor; assumption.
    + inv H0. right. constructor; [ assumption |]. intros Hc. inv Hc; contradiction.
  - repeat normalize_occurs_free. specialize (IHe H).
    intros z Hz. inv Hz. apply IHe in H0. inv H0.
    + left. constructor; assumption.
    + inv H2. right. constructor; [ assumption |]. intros Hc. inv Hc; [| contradiction ].
      inv H2. now apply H1.
  - inv H. intros z Hz. right. constructor; [ assumption |]. intros Hc. inv Hc.
Qed.

(* The free variables of [splice e K], from below *)
Lemma splice_fv_l e K v :
  result e = Some v ->
  occurs_free (K v) v ->
  occurs_free e \subset occurs_free (splice e K).
Proof.
  induction e; simpl; intros H Hv; try discriminate.
  - repeat normalize_occurs_free. specialize (IHe H Hv). now sets.
  - repeat normalize_occurs_free. specialize (IHe H Hv). now sets.
  - repeat normalize_occurs_free. specialize (IHe H Hv). now sets.
  - inv H. intros z Hz. inv Hz. assumption.
Qed.

Lemma splice_fv_r e K v :
  result e = Some v ->
  occurs_free (K v) \\ pre_bv e \subset occurs_free (splice e K).
Proof.
  induction e; simpl; intros H; try discriminate.
  - repeat normalize_occurs_free. specialize (IHe H).
    intros z [Hz Hnb]. right. constructor.
    + apply IHe. constructor; [ assumption |]. intros Hc. apply Hnb. now right.
    + intros Hc. inv Hc. apply Hnb. now left.
  - repeat normalize_occurs_free. specialize (IHe H).
    intros z [Hz Hnb]. right. constructor.
    + apply IHe. constructor; [ assumption |]. intros Hc. apply Hnb. now right.
    + intros Hc. apply Hnb. now left.
  - repeat normalize_occurs_free. specialize (IHe H).
    intros z [Hz Hnb]. constructor.
    + apply IHe. constructor; [ assumption |]. intros Hc. apply Hnb. now right.
    + intros Hc. inv Hc. apply Hnb. now left.
  - inv H. now sets.
Qed.

Lemma splice_ub e K v :
  result e = Some v ->
  unique_bindings e -> unique_bindings (K v) ->
  Disjoint _ (bound_var e) (bound_var (K v)) ->
  unique_bindings (splice e K).
Proof.
  induction e; simpl; intros H Hub HubK Hdis; try discriminate.
  - inv Hub. constructor.
    + intros Hc. apply (proj1 (splice_bv _ K _ H)) in Hc. inv Hc; [ contradiction |].
      eapply Hdis. constructor; [ now constructor | eassumption ].
    + eapply IHe; try eassumption. eapply Disjoint_Included_l; [| eassumption ].
      normalize_bound_var. now sets.
  - inv Hub. constructor.
    + eapply IHe; try eassumption. eapply Disjoint_Included_l; [| eassumption ].
      normalize_bound_var. now sets.
    + assumption.
    + constructor. intros z Hz. inv Hz. apply (proj1 (splice_bv _ K _ H)) in H0. inv H0.
      * match goal with Hd : Disjoint _ (bound_var e) (bound_var_fundefs f) |- _ =>
                    eapply Hd; constructor; eassumption end.
      * eapply Hdis. constructor; [| eassumption ]. normalize_bound_var. now left.
  - inv Hub. constructor.
    + intros Hc. apply (proj1 (splice_bv _ K _ H)) in Hc. inv Hc; [ contradiction |].
      eapply Hdis. constructor; [ now constructor | eassumption ].
    + eapply IHe; try eassumption. eapply Disjoint_Included_l; [| eassumption ].
      normalize_bound_var. now sets.
  - inv H. assumption.
Qed.


(** * Running this code *)

Section Run.

  Context (cenv : ctor_env).

  Notation bsf := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation P := (div_bound cenv).

  (* The environment after the bindings of [e] *)
  Fixpoint run_pre (e : exp) (rho : env) : option env :=
    match e with
    | Econstr x c ys k =>
      match get_list ys rho with
      | Some vs => run_pre k (M.set x (Vconstr c vs) rho)
      | None => None
      end
    | Eprim_val x p k => run_pre k (M.set x (Vprim p) rho)
    | Efun B k => run_pre k (def_funs B B rho rho)
    | Ehalt _ => Some rho
    | _ => None
    end.

  Lemma run_pre_exists e : forall rho v,
    pre e = true -> result e = Some v ->
    binding_in_map (occurs_free e) rho ->
    exists rho' v2, run_pre e rho = Some rho' /\ M.get v rho' = Some v2.
  Proof.
    induction e; simpl; intros rho w Hpre Hres Hbind; try discriminate.
    - edestruct (@binding_in_map_get_list val) with (xs := l) as [vs Hgl]; [ eassumption | |].
      { normalize_occurs_free. now sets. }
      rewrite Hgl. eapply IHe; try eassumption.
      eapply binding_in_map_antimon; [| eapply binding_in_map_set; eassumption ].
      normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
      left. right. constructor; [ assumption | intros Hc; inv Hc; congruence ].
    - eapply IHe; try eassumption.
      eapply binding_in_map_antimon; [| eapply binding_in_map_def_funs; eassumption ].
      normalize_occurs_free. intros z Hz.
      destruct (Decidable_name_in_fundefs f) as [Hdec]. destruct (Hdec z) as [Hn | Hn]; [ now left |].
      right. right. constructor; assumption.
    - eapply IHe; try eassumption.
      eapply binding_in_map_antimon; [| eapply binding_in_map_set; eassumption ].
      normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
      left. constructor; [ assumption | intros Hc; inv Hc; congruence ].
    - inv Hres. edestruct Hbind as [v2 Hv2]; [ constructor |]. eauto.
  Qed.

  (* The code evaluates to the value of its result *)
  Lemma run_pre_eval e : forall rho rho' v v2,
    run_pre e rho = Some rho' -> result e = Some v -> M.get v rho' = Some v2 ->
    exists c tr, bsf rho e c (Res v2) tr.
  Proof.
    induction e; simpl; intros rho rho' w v2 Hrun Hres Hget; try discriminate.
    - destruct (get_list l rho) as [vs |] eqn:Hgl; [| discriminate ].
      edestruct IHe as (c0 & tr & Hs); try eassumption.
      do 2 eexists. econstructor 2. econstructor; eauto.
    - edestruct IHe as (c0 & tr & Hs); try eassumption.
      do 2 eexists. econstructor 2. econstructor; eauto.
    - edestruct IHe as (c0 & tr & Hs); try eassumption.
      do 2 eexists. econstructor 2. econstructor; eauto.
    - inv Hrun. inv Hres. do 2 eexists. econstructor 2. econstructor. eassumption.
  Qed.

  Lemma run_pre_frame e : forall rho rho' z,
    run_pre e rho = Some rho' -> ~ bound_var e z -> M.get z rho' = M.get z rho.
  Proof.
    induction e; simpl; intros rho rho' z Hrun Hnb; try discriminate.
    - destruct (get_list l rho) as [vs |] eqn:Hgl; [| discriminate ].
      erewrite IHe; [| eassumption | intros Hc; apply Hnb; now constructor ].
      rewrite M.gso; [ reflexivity |]. intros ->. apply Hnb. now constructor.
    - erewrite IHe; [| eassumption | intros Hc; apply Hnb; now constructor ].
      rewrite def_funs_neq; [ reflexivity |]. intros Hc. apply Hnb. constructor.
      now eapply name_in_fundefs_bound_var_fundefs.
    - erewrite IHe; [| eassumption | intros Hc; apply Hnb; now constructor ].
      rewrite M.gso; [ reflexivity |]. intros ->. apply Hnb. now constructor.
    - inv Hrun. reflexivity.
  Qed.

  Lemma run_pre_binding e : forall rho rho' (S : Ensemble var),
    run_pre e rho = Some rho' -> binding_in_map S rho ->
    binding_in_map (S :|: pre_bv e) rho'.
  Proof.
    induction e; simpl; intros rho rho' S Hrun Hbind; try discriminate.
    - destruct (get_list l rho) as [vs |] eqn:Hgl; [| discriminate ].
      eapply binding_in_map_antimon; [| eapply IHe; [ eassumption | eapply binding_in_map_set; eassumption ] ].
      now sets.
    - eapply binding_in_map_antimon;
        [| eapply IHe; [ eassumption | eapply binding_in_map_def_funs; eassumption ] ].
      now sets.
    - eapply binding_in_map_antimon; [| eapply IHe; [ eassumption | eapply binding_in_map_set; eassumption ] ].
      now sets.
    - inv Hrun. eapply binding_in_map_antimon; [| eassumption ]. now sets.
  Qed.

End Run.


(** * The pass: bound variables *)

(* Induction on terms where the case of a function definition also has the hypothesis
   for the body of a block of one function with one parameter *)
Lemma exp_fds_ind (P : exp -> Prop) (P0 : fundefs -> Prop) :
  (forall x t ys e, P e -> P (Econstr x t ys e)) ->
  (forall x, P (Ecase x [])) ->
  (forall x l c e, P e -> P (Ecase x l) -> P (Ecase x ((c, e) :: l))) ->
  (forall x t n y e, P e -> P (Eproj x t n y e)) ->
  (forall x f ft ys e, P e -> P (Eletapp x f ft ys e)) ->
  (forall B, P0 B -> (forall c t x body, B = Fcons c t [x] body Fnil -> P body) ->
        forall e, P e -> P (Efun B e)) ->
  (forall f t ys, P (Eapp f t ys)) ->
  (forall x p e, P e -> P (Eprim_val x p e)) ->
  (forall x p ys e, P e -> P (Eprim x p ys e)) ->
  (forall x, P (Ehalt x)) ->
  (forall f t xs e, P e -> forall B, P0 B -> P0 (Fcons f t xs e B)) ->
  P0 Fnil ->
  (forall e, P e) /\ (forall B, P0 B).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12.
  assert (H : (forall e, P e) /\
              (forall B, P0 B /\ (forall c t x body, B = Fcons c t [x] body Fnil -> P body))).
  { apply exp_def_mutual_ind; eauto.
    - intros B [HB Hb] e He. eauto.
    - intros f t xs e He B [HB _]. split; [ eauto |]. intros c t0 x body Heq. inv Heq. assumption.
    - split; [ assumption |]. intros c t x body Heq. discriminate. }
  destruct H as [He HB]. split; [ assumption |]. intros B. apply HB.
Qed.

(* A function definition is either a constant that is evaluated once, or kept *)
Lemma unthunk_Efun top vals s B k :
  (exists c t x body v,
      B = Fcons c t [x] body Fnil /\
      result (unthunk false vals s body) = Some v /\
      cheap top (unthunk false vals s body) = true /\
      occ x (unthunk false vals s body) = 0 /\
      occ c (unthunk false vals s body) = 0 /\
      unthunk top vals s (Efun B k) =
      splice (unthunk false vals s body)
             (fun v => Efun (Fcons c t [x] (Ehalt v) Fnil) (unthunk top (M.set c v vals) s k))) \/
  unthunk top vals s (Efun B k) = Efun (unthunk_fds top vals s B) (unthunk top vals s k).
Proof.
  destruct B as [c t xs body B' |]; [| right; reflexivity ].
  destruct xs as [| x [| x' xs]]; [ right; reflexivity | | right; reflexivity ].
  destruct B' as [? ? ? ? ? |]; [ right; reflexivity |].
  cbn [unthunk].
  destruct (result (unthunk false vals s body)) as [v |] eqn:Hres; [| right; reflexivity ].
  destruct (cheap top (unthunk false vals s body) &&
            Nat.eqb (occ x (unthunk false vals s body)) 0 &&
            Nat.eqb (occ c (unthunk false vals s body)) 0) eqn:Hc; [| right; reflexivity ].
  left. apply andb_prop in Hc. destruct Hc as [Hc Hoc]. apply andb_prop in Hc. destruct Hc as [Hch Hox].
  apply Nat.eqb_eq in Hoc. apply Nat.eqb_eq in Hox.
  exists c, t, x, body, v. repeat (split; [ first [ reflexivity | assumption ] |]). reflexivity.
Qed.

(* The variables bound by the function that returns the value of a constant *)
Lemma bv_const_fun c t x v z :
  bound_var_fundefs (Fcons c t [x] (Ehalt v) Fnil) z -> z = c \/ z = x.
Proof.
  intros H. apply bound_var_fundefs_Fcons in H.
  inv H; [ left; now inv H0 |]. inv H0; [ right |].
  - inv H; [ reflexivity |]. inv H0.
  - inv H; [ inv H0 | inv H0 ].
Qed.

Lemma unthunk_bv :
  (forall e top vals s, bound_var (unthunk top vals s e) \subset bound_var e) /\
  (forall B top vals s, bound_var_fundefs (unthunk_fds top vals s B) \subset bound_var_fundefs B).
Proof.
  apply exp_fds_ind.
  - intros x t ys e IHe top vals s. cbn [unthunk]. specialize (IHe top vals s).
    intros z Hz. inv Hz; [ now constructor | constructor; apply IHe; assumption ].
  - intros x top vals s. cbn [unthunk List.map]. intros z Hz. inv Hz. inv H3.
  - intros x l c e IHe IHl top vals s. specialize (IHe top vals s). specialize (IHl top vals s).
    cbn [unthunk List.map fst snd] in *. intros z Hz.
    apply bound_var_Ecase_cons in Hz. apply bound_var_Ecase_cons.
    inv Hz; [ left; apply IHe; assumption | right; apply IHl; assumption ].
  - intros x t n y e IHe top vals s. cbn [unthunk]. specialize (IHe top vals s).
    intros z Hz. inv Hz; [ now constructor | constructor; apply IHe; assumption ].
  - intros x f ft ys e IHe top vals s. cbn [unthunk].
    destruct (M.get f vals) as [v |].
    + specialize (IHe top vals (M.set x v s)). intros z Hz. constructor. apply IHe. assumption.
    + specialize (IHe top vals s).
      intros z Hz. inv Hz; [ now constructor | constructor; apply IHe; assumption ].
  - intros B IHB Hbody e IHe top vals s.
    destruct (unthunk_Efun top vals s B e)
      as [(c & t & x & body & v & -> & Hres & Hch & Hox & Hoc & ->) | ->].
    + intros z Hz. apply (proj1 (splice_bv _ _ _ Hres)) in Hz. inv Hz.
      * constructor. eapply Bound_Fcons3. eapply (Hbody _ _ _ _ eq_refl). eassumption.
      * inv H.
        -- match goal with Hf : bound_var_fundefs (Fcons _ _ _ (Ehalt _) Fnil) _ |- _ => inv Hf end.
           ++ constructor. now constructor.
           ++ match goal with Hf : bound_var_fundefs Fnil _ |- _ => inv Hf end.
           ++ match goal with Hf : bound_var (Ehalt _) _ |- _ => inv Hf end.
        -- eapply Bound_Efun2. eapply IHe. eassumption.
    + specialize (IHB top vals s). specialize (IHe top vals s). intros z Hz.
      inv Hz; [ constructor; apply IHB; assumption | eapply Bound_Efun2; apply IHe; assumption ].
  - intros f t ys top vals s. cbn [unthunk]. destruct (M.get f vals); intros z Hz; inv Hz.
  - intros x p e IHe top vals s. cbn [unthunk]. specialize (IHe top vals s).
    intros z Hz. inv Hz; [ now constructor | constructor; apply IHe; assumption ].
  - intros x p ys e IHe top vals s. cbn [unthunk]. specialize (IHe top vals s).
    intros z Hz. inv Hz; [ now constructor | constructor; apply IHe; assumption ].
  - intros x top vals s. cbn [unthunk]. intros z Hz. inv Hz.
  - intros f t xs e IHe B IHB top vals s. cbn [unthunk_fds].
    specialize (IHe false vals s). specialize (IHB top vals s).
    intros z Hz. inv Hz;
      [ now constructor | eapply Bound_Fcons2; apply IHB; assumption
        | eapply Bound_Fcons3; apply IHe; assumption ].
  - intros top vals s. cbn [unthunk_fds]. now sets.
Qed.

Lemma unthunk_bv_exp e top vals s : bound_var (unthunk top vals s e) \subset bound_var e.
Proof. apply unthunk_bv. Qed.

Lemma unthunk_names B top vals s :
  name_in_fundefs (unthunk_fds top vals s B) <--> name_in_fundefs B.
Proof. induction B; simpl; [ rewrite IHB; reflexivity | reflexivity ]. Qed.

Lemma unthunk_names_l B top vals s z :
  name_in_fundefs (unthunk_fds top vals s B) z -> name_in_fundefs B z.
Proof. intros H. now apply unthunk_names in H. Qed.

Lemma unthunk_names_r B top vals s z :
  name_in_fundefs B z -> name_in_fundefs (unthunk_fds top vals s B) z.
Proof. intros H. now apply unthunk_names. Qed.

Lemma unthunk_find_def B top vals s f :
  find_def f (unthunk_fds top vals s B) =
  match find_def f B with
  | Some (t, xs, e) => Some (t, xs, unthunk false vals s e)
  | None => None
  end.
Proof.
  induction B; simpl; [| reflexivity ].
  destruct (M.elt_eq f v); [ reflexivity | assumption ].
Qed.

Lemma unthunk_bv_fds B top vals s :
  bound_var_fundefs (unthunk_fds top vals s B) \subset bound_var_fundefs B.
Proof. apply unthunk_bv. Qed.


(** * The pass: unique bindings *)

Lemma unthunk_ub :
  (forall e top vals s, unique_bindings e -> unique_bindings (unthunk top vals s e)) /\
  (forall B top vals s, unique_bindings_fundefs B ->
                   unique_bindings_fundefs (unthunk_fds top vals s B)).
Proof.
  apply exp_fds_ind.
  - intros x t ys e IHe top vals s Hub. inv Hub. cbn [unthunk]. constructor.
    + intros Hc. apply unthunk_bv_exp in Hc. contradiction.
    + apply IHe. assumption.
  - intros x top vals s Hub. cbn [unthunk List.map]. constructor.
  - intros x l c e IHe IHl top vals s Hub. inv Hub.
    match goal with Hl : unique_bindings (Ecase x l) |- _ => specialize (IHl top vals s Hl) end.
    assert (Hbl := unthunk_bv_exp (Ecase x l) top vals s).
    cbn [unthunk List.map fst snd] in *. constructor.
    + exact IHl.
    + apply IHe. assumption.
    + eapply Disjoint_Included; [ exact Hbl | apply unthunk_bv_exp | eassumption ].
  - intros x t n y e IHe top vals s Hub. inv Hub. cbn [unthunk]. constructor.
    + intros Hc. apply unthunk_bv_exp in Hc. contradiction.
    + apply IHe. assumption.
  - intros x f ft ys e IHe top vals s Hub. inv Hub. cbn [unthunk].
    destruct (M.get f vals) as [v |].
    + apply IHe. assumption.
    + constructor.
      * intros Hc. apply unthunk_bv_exp in Hc. contradiction.
      * apply IHe. assumption.
  - intros B IHB Hbody e IHe top vals s Hub. inv Hub.
    destruct (unthunk_Efun top vals s B e)
      as [(c & t & x & body & v & -> & Hres & Hch & Hox & Hoc & ->) | ->].
    + match goal with Hf : unique_bindings_fundefs (Fcons _ _ _ _ _) |- _ => inv Hf end.
      eapply splice_ub; [ eassumption | | | ].
      * eapply (Hbody _ _ _ _ eq_refl). assumption.
      * constructor.
        -- apply IHe. assumption.
        -- constructor; try assumption.
           ++ intros Hc. inv Hc.
           ++ constructor. intros z Hz. inv Hz. match goal with Hb : Ensembles.In _ (bound_var (Ehalt _)) _ |- _ => inv Hb end.
           ++ constructor. intros z Hz. inv Hz. match goal with Hb : Ensembles.In _ (bound_var (Ehalt _)) _ |- _ => inv Hb end.
           ++ constructor.
        -- eapply Disjoint_Included; [ | apply unthunk_bv_exp | eassumption ].
           intros z Hz. apply bv_const_fun in Hz. destruct Hz as [-> | ->]; constructor.
           ++ now left.
           ++ right. now left.
      * constructor. intros z Hz. inv Hz.
        match goal with Hb : Ensembles.In _ (bound_var (unthunk _ _ _ body)) _ |- _ =>
                        apply unthunk_bv_exp in Hb end.
        match goal with Hb : Ensembles.In _ (bound_var (Efun _ _)) _ |- _ => inv Hb end.
        -- match goal with Hf : bound_var_fundefs (Fcons _ _ _ (Ehalt _) Fnil) _ |- _ =>
                           apply bv_const_fun in Hf; destruct Hf as [-> | ->] end.
           ++ contradiction.
           ++ match goal with Hd : Disjoint _ (bound_var body) (FromList [x]) |- _ =>
                             eapply Hd; constructor; [ eassumption | now left ] end.
        -- match goal with Hb : bound_var (unthunk _ _ _ e) _ |- _ => apply unthunk_bv_exp in Hb end.
           match goal with Hd : Disjoint _ (bound_var e) (bound_var_fundefs _) |- _ =>
                           eapply Hd; constructor; [ eassumption | now eapply Bound_Fcons3 ] end.
    + constructor.
      * apply IHe. assumption.
      * apply IHB. assumption.
      * eapply Disjoint_Included; [ apply unthunk_bv_fds | apply unthunk_bv_exp | eassumption ].
  - intros f t ys top vals s Hub. cbn [unthunk]. destruct (M.get f vals); constructor.
  - intros x p e IHe top vals s Hub. inv Hub. cbn [unthunk]. constructor.
    + intros Hc. apply unthunk_bv_exp in Hc. contradiction.
    + apply IHe. assumption.
  - intros x p ys e IHe top vals s Hub. inv Hub. cbn [unthunk]. constructor.
    + intros Hc. apply unthunk_bv_exp in Hc. contradiction.
    + apply IHe. assumption.
  - intros x top vals s Hub. cbn [unthunk]. constructor.
  - intros f t xs e IHe B IHB top vals s Hub. inv Hub. cbn [unthunk_fds]. constructor.
    + intros Hc. apply unthunk_bv_exp in Hc. contradiction.
    + intros Hc. apply unthunk_bv_fds in Hc. contradiction.
    + eapply Disjoint_Included_l; [ apply unthunk_bv_exp | assumption ].
    + eapply Disjoint_Included_l; [ apply unthunk_bv_fds | assumption ].
    + eapply Disjoint_Included; [ apply unthunk_bv_fds | apply unthunk_bv_exp | assumption ].
    + assumption.
    + assumption.
    + apply IHe. assumption.
    + apply IHB. assumption.
  - intros top vals s Hub. cbn [unthunk_fds]. constructor.
Qed.


(** * Conditions on the names of a term *)

(* The binders of [e] are fresh for the free variables of [e], the constants, their values,
   and the results of removed calls *)
Definition un_pre (vals s : M.t var) (e : exp) : Prop :=
  unique_bindings e /\
  Disjoint _ (bound_var e) (occurs_free e) /\
  Disjoint _ (bound_var e) (Dom_map vals :|: Range_map vals :|: Dom_map s :|: Range_map s).

Definition un_pre_fds (vals s : M.t var) (B : fundefs) : Prop :=
  unique_bindings_fundefs B /\
  Disjoint _ (bound_var_fundefs B) (occurs_free_fundefs B) /\
  Disjoint _ (bound_var_fundefs B) (Dom_map vals :|: Range_map vals :|: Dom_map s :|: Range_map s).

Lemma un_pre_bound vals s e x :
  un_pre vals s e -> bound_var e x ->
  ~ occurs_free e x /\ ~ Dom_map vals x /\ ~ Range_map vals x /\ ~ Dom_map s x /\ ~ Range_map s x.
Proof.
  intros [_ [Hd1 Hd2]] Hb. repeat split; intros Hc.
  - eapply Hd1. constructor; eassumption.
  - eapply Hd2. constructor; [ eassumption | now left; left; left ].
  - eapply Hd2. constructor; [ eassumption | now left; left; right ].
  - eapply Hd2. constructor; [ eassumption | now left; right ].
  - eapply Hd2. constructor; [ eassumption | now right ].
Qed.

(* A subterm whose new free variables are not bound in it *)
Lemma un_pre_sub vals s e e0 (X : Ensemble var) :
  un_pre vals s e ->
  unique_bindings e0 ->
  bound_var e0 \subset bound_var e ->
  occurs_free e0 \subset occurs_free e :|: X ->
  Disjoint _ X (bound_var e0) ->
  un_pre vals s e0.
Proof.
  intros [_ [Hd1 Hd2]] Hub Hbv Hfv HX. split; [ assumption | split ].
  - constructor. intros z Hz. inv Hz.
    match goal with Hf : Ensembles.In _ (occurs_free e0) _ |- _ => apply Hfv in Hf; inv Hf end.
    + eapply Hd1. constructor; [ apply Hbv; eassumption | eassumption ].
    + eapply HX. constructor; eassumption.
  - eapply Disjoint_Included_l; eassumption.
Qed.

Lemma un_pre_k_constr vals s x t ys k : un_pre vals s (Econstr x t ys k) -> un_pre vals s k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := [set x]); [ eassumption | assumption | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
Qed.

Lemma un_pre_k_proj vals s x t n y k : un_pre vals s (Eproj x t n y k) -> un_pre vals s k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := [set x]); [ eassumption | assumption | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
Qed.

Lemma un_pre_k_letapp vals s x f t ys k : un_pre vals s (Eletapp x f t ys k) -> un_pre vals s k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := [set x]); [ eassumption | assumption | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
Qed.

Lemma un_pre_k_prim_val vals s x p k : un_pre vals s (Eprim_val x p k) -> un_pre vals s k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := [set x]); [ eassumption | assumption | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
Qed.

Lemma un_pre_k_prim vals s x p ys k : un_pre vals s (Eprim x p ys k) -> un_pre vals s k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := [set x]); [ eassumption | assumption | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
Qed.

Lemma un_pre_case_hd vals s x c e l : un_pre vals s (Ecase x ((c, e) :: l)) -> un_pre vals s e.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := Empty_set _); [ eassumption | assumption | | | ].
  - intros z Hz. apply bound_var_Ecase_cons. now left.
  - intros z Hz. left. now eapply Free_Ecase2.
  - eapply Disjoint_Empty_set_l.
Qed.

Lemma un_pre_case_tl vals s x c e l : un_pre vals s (Ecase x ((c, e) :: l)) -> un_pre vals s (Ecase x l).
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := Empty_set _); [ eassumption | assumption | | | ].
  - intros z Hz. apply bound_var_Ecase_cons. now right.
  - intros z Hz. left. now eapply Free_Ecase3.
  - eapply Disjoint_Empty_set_l.
Qed.

Lemma un_pre_fun_k vals s B k : un_pre vals s (Efun B k) -> un_pre vals s k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply un_pre_sub with (X := name_in_fundefs B); [ eassumption | assumption | | | ].
  - intros z Hz. now eapply Bound_Efun2.
  - intros z Hz. destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn];
      [ now right | left; now eapply Free_Efun1 ].
  - constructor. intros z Hz. inv Hz.
    match goal with Hd : Disjoint _ (bound_var k) (bound_var_fundefs B) |- _ =>
                    eapply Hd; constructor; [ eassumption | now eapply name_in_fundefs_bound_var_fundefs ] end.
Qed.

Lemma un_pre_fun_B vals s B k : un_pre vals s (Efun B k) -> un_pre_fds vals s B.
Proof.
  intros [Hub [Hd1 Hd2]]. inv Hub. split; [ assumption | split ].
  - eapply Disjoint_Included; [ | | exact Hd1 ]; intros z Hz; [ now eapply Free_Efun2 | now constructor ].
  - eapply Disjoint_Included_l; [| exact Hd2 ]. intros z Hz. now constructor.
Qed.

Lemma un_pre_fds_body vals s f t xs e B : un_pre_fds vals s (Fcons f t xs e B) -> un_pre vals s e.
Proof.
  intros [Hub [Hd1 Hd2]]. inv Hub. split; [ assumption | split ].
  - constructor. intros z Hz. inv Hz.
    destruct (Pos.eq_dec z f) as [-> | Hnf]; [ contradiction |].
    destruct (in_dec Pos.eq_dec z xs) as [Hin | Hnin].
    { match goal with Hd : Disjoint _ (bound_var e) (FromList xs) |- _ =>
                      eapply Hd; constructor; eassumption end. }
    destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
    { match goal with Hd : Disjoint _ (bound_var e) (bound_var_fundefs B) |- _ =>
                      eapply Hd; constructor; [ eassumption | now eapply name_in_fundefs_bound_var_fundefs ] end. }
    eapply Hd1. constructor; [ now eapply Bound_Fcons3 | now eapply Free_Fcons1 ].
  - eapply Disjoint_Included_l; [| exact Hd2 ]. intros z Hz. now eapply Bound_Fcons3.
Qed.

Lemma un_pre_fds_tl vals s f t xs e B : un_pre_fds vals s (Fcons f t xs e B) -> un_pre_fds vals s B.
Proof.
  intros [Hub [Hd1 Hd2]]. inv Hub. split; [ assumption | split ].
  - constructor. intros z Hz. inv Hz.
    destruct (Pos.eq_dec z f) as [-> | Hnf]; [ contradiction |].
    eapply Hd1. constructor; [ now eapply Bound_Fcons2 | now eapply Free_Fcons2 ].
  - eapply Disjoint_Included_l; [| exact Hd2 ]. intros z Hz. now eapply Bound_Fcons2.
Qed.

Lemma un_pre_set_s vals s e y v :
  un_pre vals s e -> ~ bound_var e y -> ~ bound_var e v -> un_pre vals (M.set y v s) e.
Proof.
  intros [Hub [Hd1 Hd2]] Hy Hv. split; [ assumption | split; [ assumption |] ].
  constructor. intros z Hz. inv Hz.
  match goal with Hm : Ensembles.In _ (_ :|: _) z |- _ => inv Hm end.
  - match goal with Hm : Ensembles.In _ (_ :|: _) z |- _ => inv Hm end.
    + eapply Hd2. constructor; [ eassumption | now left; left ].
    + match goal with Hm : Ensembles.In _ (Dom_map (M.set y v s)) z |- _ =>
                      apply Dom_map_set_incl in Hm; inv Hm end.
      * match goal with Hm : Ensembles.In _ [set y] z |- _ => inv Hm end. contradiction.
      * eapply Hd2. constructor; [ eassumption | now left; right ].
  - match goal with Hm : Ensembles.In _ (Range_map (M.set y v s)) z |- _ =>
                    apply Range_map_set_incl in Hm; inv Hm end.
    + match goal with Hm : Ensembles.In _ [set v] z |- _ => inv Hm end. contradiction.
    + eapply Hd2. constructor; [ eassumption | now right ].
Qed.

Lemma un_pre_set_vals vals s e c v :
  un_pre vals s e -> ~ bound_var e c -> ~ bound_var e v -> un_pre (M.set c v vals) s e.
Proof.
  intros [Hub [Hd1 Hd2]] Hy Hv. split; [ assumption | split; [ assumption |] ].
  constructor. intros z Hz. inv Hz.
  match goal with Hm : Ensembles.In _ (_ :|: _) z |- _ => inv Hm end.
  - match goal with Hm : Ensembles.In _ (_ :|: _) z |- _ => inv Hm end.
    + match goal with Hm : Ensembles.In _ (_ :|: _) z |- _ => inv Hm end.
      * match goal with Hm : Ensembles.In _ (Dom_map (M.set c v vals)) z |- _ =>
                        apply Dom_map_set_incl in Hm; inv Hm end.
        -- match goal with Hm : Ensembles.In _ [set c] z |- _ => inv Hm end. contradiction.
        -- eapply Hd2. constructor; [ eassumption | now left; left; left ].
      * match goal with Hm : Ensembles.In _ (Range_map (M.set c v vals)) z |- _ =>
                        apply Range_map_set_incl in Hm; inv Hm end.
        -- match goal with Hm : Ensembles.In _ [set v] z |- _ => inv Hm end. contradiction.
        -- eapply Hd2. constructor; [ eassumption | now left; left; right ].
    + eapply Hd2. constructor; [ eassumption | now left; right ].
  - eapply Hd2. constructor; [ eassumption | now right ].
Qed.

Lemma rn_set_eq (s : M.t var) y v : rn (M.set y v s) y = v.
Proof. unfold rn. now rewrite M.gss. Qed.

Lemma rn_set_neq (s : M.t var) y v z : z <> y -> rn (M.set y v s) z = rn s z.
Proof. intros Hneq. unfold rn. now rewrite M.gso. Qed.


(** * The pass: free variables *)

(* [z] is the renaming of a variable of [S], or the value of a constant *)
Definition fv_from (vals s : M.t var) (S : Ensemble var) (z : var) : Prop :=
  (exists z0, S z0 /\ rn s z0 = z) \/ Range_map vals z.

Lemma fv_from_k vals s x (S Sk : Ensemble var) z :
  ~ Dom_map s x ->
  (forall z0, Sk z0 -> z0 <> x -> S z0) ->
  z <> x ->
  fv_from vals s Sk z -> fv_from vals s S z.
Proof.
  intros Hx Hsub Hneq [[z0 [Hz0 <-]] | Hr]; [| now right ].
  left. exists z0. split; [| reflexivity ]. apply Hsub; [ assumption |].
  intros ->. apply Hneq. now apply rn_not_dom.
Qed.

Lemma fv_from_list vals s (S : Ensemble var) ys z :
  List.In z (List.map (rn s) ys) -> (forall y, List.In y ys -> S y) -> fv_from vals s S z.
Proof.
  intros Hin Hsub. apply in_map_iff in Hin. destruct Hin as [y [<- Hin]].
  left. exists y. split; [ now apply Hsub | reflexivity ].
Qed.

Lemma unthunk_fv :
  (forall e top vals s, un_pre vals s e ->
      forall z, occurs_free (unthunk top vals s e) z -> fv_from vals s (occurs_free e) z) /\
  (forall B top vals s, un_pre_fds vals s B ->
      forall z, occurs_free_fundefs (unthunk_fds top vals s B) z ->
           fv_from vals s (occurs_free_fundefs B) z).
Proof.
  apply exp_fds_ind.
  - (* Econstr *)
    intros x t ys e IHe top vals s Hpre z Hz. cbn [unthunk] in Hz.
    destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & _ & _ & Hxd & _).
    inv Hz.
    + eapply fv_from_list; [ eassumption |]. intros y Hy. now constructor.
    + eapply fv_from_k with (x := x) (Sk := occurs_free e); [ exact Hxd | | now auto | ].
      * intros z0 Hz0 Hn. eapply Free_Econstr2; [ congruence | assumption ].
      * eapply IHe; [ eapply un_pre_k_constr; eassumption | eassumption ].
  - (* Ecase [] *)
    intros x top vals s Hpre z Hz. cbn [unthunk List.map] in Hz. inv Hz.
    left. exists x. split; [ now constructor | reflexivity ].
  - (* Ecase *)
    intros x l c e IHe IHl top vals s Hpre z Hz.
    specialize (IHl top vals s (un_pre_case_tl _ _ _ _ _ _ Hpre) z).
    cbn [unthunk List.map fst snd] in *. inv Hz.
    + left. exists x. split; [ now constructor | reflexivity ].
    + destruct (IHe top vals s (un_pre_case_hd _ _ _ _ _ _ Hpre) z) as [[z0 [Hz0 <-]] | Hr];
        [ assumption | | now right ].
      left. exists z0. split; [ now eapply Free_Ecase2 | reflexivity ].
    + destruct IHl as [[z0 [Hz0 <-]] | Hr]; [ assumption | | now right ].
      left. exists z0. split; [ now eapply Free_Ecase3 | reflexivity ].
  - (* Eproj *)
    intros x t n y e IHe top vals s Hpre z Hz. cbn [unthunk] in Hz.
    destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & _ & _ & Hxd & _).
    inv Hz.
    + left. exists y. split; [ now constructor | reflexivity ].
    + eapply fv_from_k with (x := x) (Sk := occurs_free e); [ exact Hxd | | now auto | ].
      * intros z0 Hz0 Hn. eapply Free_Eproj2; [ congruence | assumption ].
      * eapply IHe; [ eapply un_pre_k_proj; eassumption | eassumption ].
  - (* Eletapp *)
    intros x f ft ys e IHe top vals s Hpre z Hz. cbn [unthunk] in Hz.
    destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & _ & _ & Hxd & _).
    assert (Hub := proj1 Hpre). inv Hub.
    destruct (M.get f vals) as [v |] eqn:Hget.
    + assert (Hpre' : un_pre vals (M.set x v s) e).
      { eapply un_pre_set_s; [ eapply un_pre_k_letapp; eassumption | assumption |].
        intros Hc. destruct (un_pre_bound _ _ _ v Hpre ltac:(now constructor)) as (_ & _ & Hr & _).
        apply Hr. eexists. eassumption. }
      destruct (IHe top vals (M.set x v s) Hpre' z Hz) as [[z0 [Hz0 <-]] | Hr]; [| now right ].
      destruct (Pos.eq_dec z0 x) as [-> | Hneq].
      * right. rewrite rn_set_eq. eexists. eassumption.
      * left. exists z0. split; [ eapply Free_Eletapp2; [ congruence | assumption ] | now rewrite rn_set_neq ].
    + inv Hz.
      * match goal with Hi : List.In z (_ :: _) |- _ => destruct Hi as [<- | Hi] end.
        -- left. exists f. split; [ constructor; now left | reflexivity ].
        -- eapply fv_from_list; [ eassumption |]. intros y Hy. constructor. now right.
      * eapply fv_from_k with (x := x) (Sk := occurs_free e); [ exact Hxd | | now auto | ].
        -- intros z0 Hz0 Hn. eapply Free_Eletapp2; [ congruence | assumption ].
        -- eapply IHe; [ eapply un_pre_k_letapp; eassumption | eassumption ].
  - (* Efun *)
    intros B IHB Hbody e IHe top vals s Hpre z Hz.
    destruct (unthunk_Efun top vals s B e)
      as [(c & t & x & body & v & -> & Hres & Hch & Hox & Hoc & Heq) | Heq]; rewrite Heq in Hz; clear Heq.
    + assert (HpreB := un_pre_fun_B _ _ _ _ Hpre).
      assert (Hprebody := un_pre_fds_body _ _ _ _ _ _ _ HpreB).
      destruct (un_pre_bound _ _ _ c Hpre ltac:(constructor; constructor; now left))
        as (_ & _ & _ & Hcd & Hcr).
      destruct (un_pre_bound _ _ _ x Hpre ltac:(constructor; constructor; right; now left))
        as (_ & _ & _ & Hxd & Hxr).
      (* a free variable of the new body is free in the definition *)
      assert (Hfvb : forall w, occurs_free (unthunk false vals s body) w ->
                          fv_from vals s (occurs_free (Efun (Fcons c t [x] body Fnil) e)) w).
      { intros w Hw.
        destruct (Hbody _ _ _ _ eq_refl false vals s Hprebody w Hw) as [[z0 [Hz0 <-]] | Hr]; [| now right ].
        left. exists z0. split; [| reflexivity ]. eapply Free_Efun2. eapply Free_Fcons1; [ | | | exact Hz0 ].
        - intros ->. rewrite rn_not_dom in Hw by assumption. eapply (occ_not_free _ _ Hoc); eassumption.
        - intros [<- | []]. rewrite rn_not_dom in Hw by assumption. eapply (occ_not_free _ _ Hox); eassumption.
        - intros Hc. inv Hc. }
      (* the value of the constant *)
      assert (Hfvv : ~ pre_bv (unthunk false vals s body) v ->
                     fv_from vals s (occurs_free (Efun (Fcons c t [x] body Fnil) e)) v).
      { intros Hnb. destruct (result_var _ _ Hres) as [Hf | Hb]; [ now apply Hfvb | contradiction ]. }
      (* it is not bound in the rest *)
      assert (Hvk : ~ bound_var e v).
      { intros Hbk. assert (Hub := proj1 Hpre). inv Hub.
        destruct (result_var _ _ Hres) as [Hf | Hb].
        - destruct (Hfvb v Hf) as [[z0 [Hz0 Hrn]] | Hr].
          + destruct (un_pre_bound _ _ _ v Hpre ltac:(now eapply Bound_Efun2)) as (Hnf & _ & _ & Hvd & Hvr).
            unfold rn in Hrn. destruct (M.get z0 s) eqn:Hg.
            * subst. apply Hvr. eexists. eassumption.
            * subst. contradiction.
          + destruct (un_pre_bound _ _ _ v Hpre ltac:(now eapply Bound_Efun2)) as (_ & _ & Hvr & _).
            contradiction.
        - apply pre_bv_bound_var in Hb. apply unthunk_bv_exp in Hb.
          match goal with Hd : Disjoint _ (bound_var e) (bound_var_fundefs _) |- _ =>
                          eapply Hd; constructor; [ eassumption | now eapply Bound_Fcons3 ] end. }
      assert (Hprek : un_pre (M.set c v vals) s e).
      { eapply un_pre_set_vals; [ eapply un_pre_fun_k; eassumption | | assumption ].
        intros Hbk. assert (Hub := proj1 Hpre). inv Hub.
        match goal with Hd : Disjoint _ (bound_var e) (bound_var_fundefs _) |- _ =>
                        eapply Hd; constructor; [ eassumption | constructor; now left ] end. }
      apply (splice_fv _ _ _ Hres) in Hz. inv Hz; [ now apply Hfvb |].
      match goal with Hs : Ensembles.In _ (_ \\ _) z |- _ => destruct Hs as [Hz Hnb] end.
      inv Hz.
      * (* free in the rest *)
        destruct (IHe top (M.set c v vals) s Hprek z ltac:(eassumption)) as [[z0 [Hz0 <-]] | Hr].
        -- left. exists z0. split; [| reflexivity ]. eapply Free_Efun1; [| assumption ].
           intros Hn. inv Hn; [| now inv H ]. inv H.
           match goal with Hn : ~ name_in_fundefs _ _ |- _ => apply Hn end.
           rewrite rn_not_dom by assumption. now left.
        -- apply Range_map_set_incl in Hr. inv Hr; [| now right ].
           match goal with Hv : Ensembles.In _ [set v] z |- _ => inv Hv end. now apply Hfvv.
      * (* free in the new function *)
        match goal with Hf : occurs_free_fundefs _ z |- _ => inv Hf end.
        -- match goal with Hh : occurs_free (Ehalt v) z |- _ => inv Hh end. now apply Hfvv.
        -- match goal with Hf : occurs_free_fundefs Fnil z |- _ => inv Hf end.
    + inv Hz.
      * (* free in the rest *)
        destruct (IHe top vals s (un_pre_fun_k _ _ _ _ Hpre) z ltac:(eassumption)) as [[z0 [Hz0 <-]] | Hr];
          [| now right ].
        left. exists z0. split; [| reflexivity ]. eapply Free_Efun1; [| assumption ].
        intros Hn.
        destruct (un_pre_bound _ _ _ z0 Hpre
                               ltac:(constructor; now eapply name_in_fundefs_bound_var_fundefs))
          as (_ & _ & _ & Hzd & _).
        match goal with Hn' : ~ name_in_fundefs _ _ |- _ => apply Hn' end.
        apply unthunk_names. rewrite rn_not_dom by assumption. assumption.
      * destruct (IHB top vals s (un_pre_fun_B _ _ _ _ Hpre) z ltac:(eassumption)) as [[z0 [Hz0 <-]] | Hr];
          [| now right ].
        left. exists z0. split; [ now eapply Free_Efun2 | reflexivity ].
  - (* Eapp *)
    intros f t ys top vals s Hpre z Hz. cbn [unthunk] in Hz.
    destruct (M.get f vals) as [v |] eqn:Hget.
    + inv Hz. right. eexists. eassumption.
    + inv Hz.
      * left. exists f. split; [ now constructor | reflexivity ].
      * eapply fv_from_list; [ eassumption |]. intros y Hy. now constructor.
  - (* Eprim_val *)
    intros x p e IHe top vals s Hpre z Hz. cbn [unthunk] in Hz.
    destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & _ & _ & Hxd & _).
    inv Hz.
    eapply fv_from_k with (x := x) (Sk := occurs_free e); [ exact Hxd | | now auto | ].
    + intros z0 Hz0 Hn. eapply Free_Eprim_val; [ congruence | assumption ].
    + eapply IHe; [ eapply un_pre_k_prim_val; eassumption | eassumption ].
  - (* Eprim *)
    intros x p ys e IHe top vals s Hpre z Hz. cbn [unthunk] in Hz.
    destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & _ & _ & Hxd & _).
    inv Hz.
    + eapply fv_from_list; [ eassumption |]. intros y Hy. now constructor.
    + eapply fv_from_k with (x := x) (Sk := occurs_free e); [ exact Hxd | | now auto | ].
      * intros z0 Hz0 Hn. eapply Free_Eprim2; [ congruence | assumption ].
      * eapply IHe; [ eapply un_pre_k_prim; eassumption | eassumption ].
  - (* Ehalt *)
    intros x top vals s Hpre z Hz. cbn [unthunk] in Hz. inv Hz.
    left. exists x. split; [ now constructor | reflexivity ].
  - (* Fcons *)
    intros f t xs e IHe B IHB top vals s Hpre z Hz. cbn [unthunk_fds] in Hz.
    assert (Hbd : forall w, bound_var_fundefs (Fcons f t xs e B) w -> ~ Dom_map s w).
    { intros w Hw Hc. destruct Hpre as [_ [_ Hd]]. eapply Hd. constructor; [ eassumption | now left; right ]. }
    inv Hz.
    + destruct (IHe false vals s (un_pre_fds_body _ _ _ _ _ _ _ Hpre) z ltac:(eassumption))
        as [[z0 [Hz0 <-]] | Hr]; [| now right ].
      left. exists z0. split; [| reflexivity ]. eapply Free_Fcons1; [ | | | assumption ].
      * intros ->. rewrite rn_not_dom in * by (apply Hbd; constructor; now left). congruence.
      * intros Hin. rewrite rn_not_dom in * by (apply Hbd; constructor; now right). contradiction.
      * intros Hn. rewrite rn_not_dom in *
          by (apply Hbd; eapply Bound_Fcons2; now eapply name_in_fundefs_bound_var_fundefs).
        match goal with Hn' : ~ name_in_fundefs _ _ |- _ => apply Hn' end. now apply unthunk_names.
    + destruct (IHB top vals s (un_pre_fds_tl _ _ _ _ _ _ _ Hpre) z ltac:(eassumption))
        as [[z0 [Hz0 <-]] | Hr]; [| now right ].
      left. exists z0. split; [| reflexivity ]. eapply Free_Fcons2; [ assumption |].
      intros ->. rewrite rn_not_dom in * by (apply Hbd; constructor; now left). congruence.
  - (* Fnil *)
    intros top vals s Hpre z Hz. cbn [unthunk_fds] in Hz. inv Hz.
Qed.

(* The value of a constant is not bound in the rest of the program *)
Lemma un_pre_const_k vals s top c t x body k v :
  un_pre vals s (Efun (Fcons c t [x] body Fnil) k) ->
  result (unthunk top vals s body) = Some v ->
  occ x (unthunk top vals s body) = 0 ->
  occ c (unthunk top vals s body) = 0 ->
  ~ bound_var k v /\ un_pre (M.set c v vals) s k.
Proof.
  intros Hpre Hres Hox Hoc.
  assert (HpreB := un_pre_fun_B _ _ _ _ Hpre).
  assert (Hprebody := un_pre_fds_body _ _ _ _ _ _ _ HpreB).
  destruct (un_pre_bound _ _ _ c Hpre ltac:(constructor; constructor; now left))
    as (_ & _ & _ & Hcd & Hcr).
  destruct (un_pre_bound _ _ _ x Hpre ltac:(constructor; constructor; right; now left))
    as (_ & _ & _ & Hxd & Hxr).
  assert (Hub := proj1 Hpre). inv Hub.
  assert (Hvk : ~ bound_var k v).
  { intros Hbk.
    destruct (un_pre_bound _ _ _ v Hpre ltac:(now eapply Bound_Efun2)) as (Hnf & _ & Hvr0 & Hvd & Hvr).
    destruct (result_var _ _ Hres) as [Hf | Hb].
    - destruct (proj1 unthunk_fv _ top vals s Hprebody v Hf) as [[z0 [Hz0 Hrn]] | Hr]; [| contradiction ].
      unfold rn in Hrn. destruct (M.get z0 s) eqn:Hg.
      + subst. apply Hvr. eexists. eassumption.
      + subst. apply Hnf. eapply Free_Efun2. eapply Free_Fcons1; [ | | | eassumption ].
        * intros ->. eapply (occ_not_free _ _ Hoc); eassumption.
        * intros [<- | []]. eapply (occ_not_free _ _ Hox); eassumption.
        * intros Hc. inv Hc.
    - apply pre_bv_bound_var in Hb. apply unthunk_bv_exp in Hb.
      match goal with Hd : Disjoint _ (bound_var k) (bound_var_fundefs _) |- _ =>
                      eapply Hd; constructor; [ eassumption | now eapply Bound_Fcons3 ] end. }
  split; [ assumption |].
  eapply un_pre_set_vals; [ eapply un_pre_fun_k; eassumption | | assumption ].
  intros Hbk.
  match goal with Hd : Disjoint _ (bound_var k) (bound_var_fundefs _) |- _ =>
                  eapply Hd; constructor; [ eassumption | constructor; now left ] end.
Qed.

Lemma pre_splice e K v : result e = Some v -> pre (splice e K) = true -> pre (K v) = true.
Proof. induction e; simpl; intros Hres Hp; try discriminate; eauto. now inv Hres. Qed.


(** * Semantics *)

Section UnSem.

  Context (cenv : ctor_env).

  Notation bsf := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation bs := (@bstep cenv nat fuel_res (nat * nat) trace_res).
  Notation div := (@diverge cenv nat fuel_res (nat * nat) trace_res).
  Notation P := (div_bound cenv).

  (** ** The body of a constant does not run forever *)

  (* The constants are bound to functions whose bodies do not run forever *)
  Definition nd_ok (vals : M.t var) (rho1 : env) : Prop :=
    forall c v, M.get c vals = Some v ->
      exists rhoc B t x b,
        M.get c rho1 = Some (Vfun rhoc B c) /\ find_def c B = Some (t, [x], b) /\
        forall a, ~ div (M.set x a (def_funs B B rhoc rhoc)) b.

  Lemma nd_ok_set vals rho1 x v : nd_ok vals rho1 -> ~ Dom_map vals x -> nd_ok vals (M.set x v rho1).
  Proof.
    intros Hnd Hx c w Hc. destruct (Hnd c w Hc) as (rhoc & B & t & x0 & b & Hg & Hf & Hd).
    do 5 eexists. split; [| split; eassumption ].
    rewrite M.gso; [ eassumption |]. intros ->. apply Hx. eexists. eassumption.
  Qed.

  Lemma nd_ok_def_funs vals rho1 B0 B :
    nd_ok vals rho1 -> Disjoint _ (name_in_fundefs B) (Dom_map vals) -> nd_ok vals (def_funs B0 B rho1 rho1).
  Proof.
    intros Hnd Hdis c w Hc. destruct (Hnd c w Hc) as (rhoc & B1 & t & x0 & b & Hg & Hf & Hd).
    do 5 eexists. split; [| split; eassumption ].
    rewrite def_funs_neq; [ eassumption |]. intros Hn. eapply Hdis. constructor; [ eassumption |].
    eexists. eassumption.
  Qed.

  (* A call of a constant: the body and its environment *)
  Lemma nd_ok_call vals rho1 f v rho' fl f' vs t xs eb rho'' :
    nd_ok vals rho1 -> M.get f vals = Some v ->
    M.get f rho1 = Some (Vfun rho' fl f') ->
    find_def f' fl = Some (t, xs, eb) ->
    set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
    ~ div rho'' eb.
  Proof.
    intros Hnd Hv Hg Hfd Hs. destruct (Hnd f v Hv) as (rhoc & B & t0 & x0 & b & Hg' & Hf' & Hd).
    rewrite Hg in Hg'. inv Hg'. rewrite Hfd in Hf'. inv Hf'.
    destruct vs as [| a [| ? ?]]; simpl in Hs; try discriminate. inv Hs. apply Hd.
  Qed.

  Lemma not_div_exp :
    (forall e top vals s rho1,
        un_pre vals s e -> pre (unthunk top vals s e) = true -> nd_ok vals rho1 -> ~ div rho1 e) /\
    (forall (B : fundefs), True).
  Proof.
    apply exp_fds_ind; try (intros; exact I).
    - (* Econstr *)
      intros x t ys e IHe top vals s rho1 Hpre Hp Hnd Hd. cbn [unthunk pre] in Hp.
      destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxv & _).
      destruct (div_run cenv _ _ Hd 0) as [tr Hb]. inv Hb.
      eapply IHe; [ eapply un_pre_k_constr; eassumption | eassumption | | eapply div_constr; eassumption ].
      eapply nd_ok_set; eassumption.
    - (* Ecase [] *)
      intros x top vals s rho1 Hpre Hp. cbn [unthunk List.map pre] in Hp. discriminate.
    - (* Ecase *)
      intros x l c e IHe IHl top vals s rho1 Hpre Hp. cbn [unthunk List.map pre] in Hp. discriminate.
    - (* Eproj *)
      intros x t n y e IHe top vals s rho1 Hpre Hp. cbn [unthunk pre] in Hp. discriminate.
    - (* Eletapp *)
      intros x f ft ys e IHe top vals s rho1 Hpre Hp Hnd Hd. cbn [unthunk] in Hp.
      destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxv & _).
      assert (Hub := proj1 Hpre). inv Hub.
      destruct (M.get f vals) as [v |] eqn:Hget; [| cbn [pre] in Hp; discriminate ].
      destruct (div_run cenv _ _ Hd 0) as [tr Hb].
      destruct (bs_letapp cenv _ _ _ _ _ _ _ _ _ Hb)
        as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd & Hs & _).
      assert (Hnb := nd_ok_call _ _ _ _ _ _ _ _ _ _ _ _ Hnd Hget Hg Hfd Hs).
      destruct (letapp_callee_returns cenv _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hg Hl Hfd Hs Hnb)
        as (c1 & v1 & tr1 & Hb1).
      assert (Hdk := div_letapp_k cenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hg Hl Hfd Hs Hb1).
      eapply IHe; [ | eassumption | | exact Hdk ].
      + eapply un_pre_set_s; [ eapply un_pre_k_letapp; eassumption | assumption |].
        intros Hc. destruct (un_pre_bound _ _ _ v Hpre ltac:(now constructor)) as (_ & _ & Hr & _).
        apply Hr. eexists. eassumption.
      + eapply nd_ok_set; eassumption.
    - (* Efun *)
      intros B _ Hbody e IHe top vals s rho1 Hpre Hp Hnd Hd.
      apply div_fun in Hd.
      destruct (unthunk_Efun top vals s B e)
        as [(c & t & x & body & v & -> & Hres & Hch & Hox & Hoc & Heq) | Heq]; rewrite Heq in Hp; clear Heq.
      + apply (pre_splice _ _ _ Hres) in Hp. cbn [pre] in Hp.
        destruct (un_pre_const_k _ _ _ _ _ _ _ _ _ Hpre Hres Hox Hoc) as [_ Hprek].
        destruct (un_pre_bound _ _ _ c Hpre ltac:(constructor; constructor; now left))
          as (_ & Hcv & _).
        destruct (un_pre_bound _ _ _ x Hpre ltac:(constructor; constructor; right; now left))
          as (_ & Hxv & _).
        eapply IHe; [ exact Hprek | exact Hp | | exact Hd ].
        intros c0 v0 Hc0. destruct (Pos.eq_dec c0 c) as [-> | Hneq].
        * rewrite M.gss in Hc0. inv Hc0. exists rho1, (Fcons c t [x] body Fnil), t, x, body.
          split; [ simpl; now rewrite M.gss |]. split; [ simpl; now rewrite peq_true |].
          intros a. eapply (Hbody _ _ _ _ eq_refl false vals s).
          -- eapply un_pre_fds_body. eapply un_pre_fun_B. eassumption.
          -- eapply cheap_pre. eassumption.
          -- eapply nd_ok_set; [| assumption ]. simpl. eapply nd_ok_set; assumption.
        * rewrite M.gso in Hc0 by assumption.
          destruct (Hnd c0 v0 Hc0) as (rhoc & B1 & t1 & x1 & b1 & Hg1 & Hf1 & Hd1).
          do 5 eexists. split; [| split; eassumption ].
          simpl. rewrite M.gso; [ eassumption | assumption ].
      + cbn [pre] in Hp. eapply IHe; [ eapply un_pre_fun_k; eassumption | exact Hp | | exact Hd ].
        eapply nd_ok_def_funs; [ assumption |].
        constructor. intros z Hz. inv Hz.
        destruct (un_pre_bound _ _ _ z Hpre
                               ltac:(constructor; now eapply name_in_fundefs_bound_var_fundefs))
          as (_ & Hzv & _). contradiction.
    - (* Eapp *)
      intros f t ys top vals s rho1 Hpre Hp Hnd Hd. cbn [unthunk] in Hp.
      destruct (M.get f vals) as [v |] eqn:Hget; [| cbn [pre] in Hp; discriminate ].
      destruct (div_run cenv _ _ Hd 0) as [tr Hb].
      destruct (bs_app cenv _ _ _ _ _ _ _ Hb)
        as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd & Hs & _).
      eapply (nd_ok_call _ _ _ _ _ _ _ _ _ _ _ _ Hnd Hget Hg Hfd Hs).
      eapply div_app; eassumption.
    - (* Eprim_val *)
      intros x p e IHe top vals s rho1 Hpre Hp Hnd Hd. cbn [unthunk pre] in Hp.
      destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxv & _).
      eapply IHe; [ eapply un_pre_k_prim_val; eassumption | eassumption | | eapply div_prim_val; eassumption ].
      eapply nd_ok_set; eassumption.
    - (* Eprim *)
      intros x p ys e IHe top vals s rho1 Hpre Hp. cbn [unthunk pre] in Hp. discriminate.
    - (* Ehalt *)
      intros x top vals s rho1 Hpre Hp Hnd Hd. destruct (div_run cenv _ _ Hd 0) as [tr Hb]. inv Hb.
  Qed.

  (** ** Runs of the target *)

  (* The bindings of [e] run before [K v] *)
  Lemma splice_run e : forall K rho rho' v r c tr,
    run_pre e rho = Some rho' -> result e = Some v ->
    bsf rho' (K v) c r tr ->
    exists c' tr', bsf rho (splice e K) c' r tr' /\ c <= c'.
  Proof.
    induction e; simpl; intros K rho rho' w r cf tr Hrun Hres Hb; try discriminate.
    - destruct (get_list l rho) as [vs |] eqn:Hgl; [| discriminate ].
      edestruct IHe as (c0 & tr0 & Hs & Hle); try eassumption.
      assert (Hbs : bs rho (Econstr v c l (splice e K)) c0 r tr0) by (econstructor; eauto).
      destruct (bsf_run cenv _ _ _ _ _ Hbs) as [tr1 Htr1].
      do 2 eexists. split; [ exact Htr1 | lia ].
    - edestruct IHe as (c0 & tr0 & Hs & Hle); try eassumption.
      assert (Hbs : bs rho (Efun f (splice e K)) c0 r tr0) by (econstructor; eauto).
      destruct (bsf_run cenv _ _ _ _ _ Hbs) as [tr1 Htr1].
      do 2 eexists. split; [ exact Htr1 | lia ].
    - edestruct IHe as (c0 & tr0 & Hs & Hle); try eassumption.
      assert (Hbs : bs rho (Eprim_val v p (splice e K)) c0 r tr0) by (econstructor; eauto).
      destruct (bsf_run cenv _ _ _ _ _ Hbs) as [tr1 Htr1].
      do 2 eexists. split; [ exact Htr1 | lia ].
    - inv Hrun. inv Hres. do 2 eexists. split; [ eassumption | lia ].
  Qed.

  Lemma preord_exp_splice k e1 rho1 e K rho rho' v :
    run_pre e rho = Some rho' -> result e = Some v ->
    preord_exp cenv P P k (e1, rho1) (K v, rho') ->
    preord_exp cenv P P k (e1, rho1) (splice e K, rho).
  Proof.
    intros Hrun Hres Hrel r cin cout Hle Hb.
    destruct (Hrel r cin cout Hle Hb) as (r2 & cin2 & cout2 & Hb2 & HP & Hr).
    destruct (splice_run _ _ _ _ _ _ _ _ Hrun Hres Hb2) as (c' & tr' & Hb' & Hle').
    exists r2, c', tr'. split; [ exact Hb' | split; [| exact Hr ] ].
    eapply div_bound_tgt; eassumption.
  Qed.

  (** ** The relation between the environments *)

  (* The constant [c] is bound to a function that does not run forever, and what it returns
     is related to the value of [v] *)
  Definition const_ok (k : nat) (rho1 rho2 : env) (c v : var) : Prop :=
    exists rhoc B t x b v2,
      M.get c rho1 = Some (Vfun rhoc B c) /\
      find_def c B = Some (t, [x], b) /\
      M.get v rho2 = Some v2 /\
      (forall a, ~ div (M.set x a (def_funs B B rhoc rhoc)) b) /\
      (forall a cin v1 tr,
          bsf (M.set x a (def_funs B B rhoc rhoc)) b cin (Res v1) tr ->
          cin <= k -> preord_val cenv P (k - cin) v1 v2).

  Definition env_ok (k : nat) (vals s : M.t var) (S1 S2 : Ensemble var) (rho1 rho2 : env) : Prop :=
    (forall z, S1 z -> S2 (rn s z) -> preord_var_env cenv P k rho1 rho2 z (rn s z)) /\
    (forall c v, M.get c vals = Some v -> const_ok k rho1 rho2 c v).

  Lemma const_ok_mono k m rho1 rho2 c v : const_ok k rho1 rho2 c v -> m <= k -> const_ok m rho1 rho2 c v.
  Proof.
    intros (rhoc & B & t & x & b & v2 & Hg & Hf & Hv & Hnd & Hval) Hle.
    exists rhoc, B, t, x, b, v2. repeat (split; [ assumption |]).
    intros a cin v1 tr Hrun Hcin.
    eapply preord_val_monotonic; [ eapply Hval; [ eassumption | lia ] | lia ].
  Qed.

  Lemma const_ok_env k rho1 rho2 rho1' rho2' c v :
    const_ok k rho1 rho2 c v -> M.get c rho1' = M.get c rho1 -> M.get v rho2' = M.get v rho2 ->
    const_ok k rho1' rho2' c v.
  Proof.
    intros (rhoc & B & t & x & b & v2 & Hg & Hf & Hv & Hnd & Hval) H1 H2.
    exists rhoc, B, t, x, b, v2. repeat (split; [ congruence |]). split; assumption.
  Qed.

  Lemma env_ok_mono k m vals s S1 S2 rho1 rho2 :
    env_ok k vals s S1 S2 rho1 rho2 -> m <= k -> env_ok m vals s S1 S2 rho1 rho2.
  Proof.
    intros [Ha Hb] Hle. split.
    - intros z Hz1 Hz2. eapply preord_var_env_monotonic; [ now eapply Ha | assumption ].
    - intros c v Hc. eapply const_ok_mono; [ now eapply Hb | assumption ].
  Qed.

  Lemma env_ok_antimon k vals s (S1 S2 S1' S2' : Ensemble var) rho1 rho2 :
    env_ok k vals s S1 S2 rho1 rho2 -> S1' \subset S1 -> S2' \subset S2 ->
    env_ok k vals s S1' S2' rho1 rho2.
  Proof.
    intros [Ha Hb] H1 H2. split; [| assumption ].
    intros z Hz1 Hz2. apply Ha; [ now apply H1 | now apply H2 ].
  Qed.

  Lemma env_ok_nd k vals s S1 S2 rho1 rho2 : env_ok k vals s S1 S2 rho1 rho2 -> nd_ok vals rho1.
  Proof.
    intros [_ Hb] c v Hc. destruct (Hb c v Hc) as (rhoc & B & t & x & b & v2 & Hg & Hf & Hv & Hnd & _).
    exists rhoc, B, t, x, b. auto.
  Qed.

  Lemma rn_neq_range (s : M.t var) z x : z <> x -> ~ Range_map s x -> rn s z <> x.
  Proof.
    intros Hneq Hr. unfold rn. destruct (M.get z s) as [w |] eqn:Hg; [| assumption ].
    intros ->. apply Hr. eexists. eassumption.
  Qed.

  (* Both sides bind [x] *)
  Lemma env_ok_set k vals s (S1 S2 S1' S2' : Ensemble var) rho1 rho2 x v1 v2 :
    env_ok k vals s S1 S2 rho1 rho2 ->
    preord_val cenv P k v1 v2 ->
    ~ Dom_map vals x -> ~ Range_map vals x -> ~ Dom_map s x -> ~ Range_map s x ->
    (forall z, S1' z -> z <> x -> S1 z) ->
    (forall z, S2' z -> z <> x -> S2 z) ->
    env_ok k vals s S1' S2' (M.set x v1 rho1) (M.set x v2 rho2).
  Proof.
    intros [Ha Hb] Hv Hdv Hrv Hds Hrs H1 H2. split.
    - intros z Hz1 Hz2. destruct (Pos.eq_dec z x) as [-> | Hneq].
      + rewrite rn_not_dom by assumption. now apply preord_var_env_extend_eq.
      + assert (Hneq' : rn s z <> x) by now apply rn_neq_range.
        apply preord_var_env_extend_neq; [ | assumption | assumption ].
        apply Ha; [ now apply H1 | now apply H2 ].
    - intros c v Hc. eapply const_ok_env; [ now eapply Hb | |].
      + rewrite M.gso; [ reflexivity |]. intros ->. apply Hdv. eexists; eassumption.
      + rewrite M.gso; [ reflexivity |]. intros ->. apply Hrv. eexists; eassumption.
  Qed.

  Lemma env_ok_list k vals s (S1 S2 : Ensemble var) rho1 rho2 ys :
    env_ok k vals s S1 S2 rho1 rho2 ->
    (forall y, List.In y ys -> S1 y) -> (forall y, List.In y ys -> S2 (rn s y)) ->
    Forall2 (preord_var_env cenv P k rho1 rho2) ys (List.map (rn s) ys).
  Proof.
    intros [Ha _] H1 H2. induction ys; simpl; constructor.
    - apply Ha; [ apply H1 | apply H2 ]; now left.
    - apply IHys; intros y Hy; [ apply H1 | apply H2 ]; now right.
  Qed.

  Lemma binding_set_k (S Sk : Ensemble var) (rho : env) x v :
    binding_in_map S rho -> (forall z, Sk z -> z <> x -> S z) -> binding_in_map Sk (M.set x v rho).
  Proof.
    intros Hb Hs z Hz. destruct (Pos.eq_dec z x) as [-> | Hn].
    - rewrite M.gss. eauto.
    - rewrite M.gso by assumption. apply Hb. now apply Hs.
  Qed.

  Lemma result_occ e v z : result e = Some v -> occ z e = 0 -> v <> z.
  Proof.
    induction e; simpl; intros Hres Hocc; try discriminate.
    - apply IHe; [ assumption | lia ].
    - apply IHe; [ assumption | lia ].
    - apply IHe; assumption.
    - inv Hres. unfold occ_list in Hocc. simpl in Hocc. intros ->.
      rewrite Pos.eqb_refl in Hocc. discriminate.
  Qed.

  Lemma un_pre_fds_fun vals s B f t xs e :
    un_pre_fds vals s B -> fun_in_fundefs B (f, t, xs, e) -> un_pre vals s e.
  Proof.
    intros [Hub [Hd1 Hd2]] Hin. split; [| split ].
    - eapply unique_bindings_fun_in_fundefs; eassumption.
    - eapply fun_in_fundefs_Disjoint_bound_Var_occurs_free; eassumption.
    - eapply Disjoint_Included_l; [| exact Hd2 ]. intros z Hz.
      eapply fun_in_fundefs_bound_var_fundefs; [ eassumption |]. right. now right.
  Qed.

  (* A free variable of a function body that is not a parameter or a function of the block *)
  Lemma fun_fv B f t xs e z :
    fun_in_fundefs B (f, t, xs, e) -> occurs_free e z -> ~ List.In z xs -> ~ name_in_fundefs B z ->
    occurs_free_fundefs B z.
  Proof.
    intros Hin Hz Hx Hn. apply (occurs_free_in_fun _ _ _ _ _ Hin) in Hz.
    destruct Hz as [z Hz | z Hz]; [ contradiction |].
    destruct Hz as [z Hz | z Hz]; [ contradiction | assumption ].
  Qed.

  Lemma name_const c t x b z : name_in_fundefs (Fcons c t [x] b Fnil) z -> z = c.
  Proof. intros H. simpl in H. destruct H as [z H | z H]; [ now inv H | now inv H ]. Qed.

  (** ** The main lemma *)

  Definition un_rel (k : nat) (e : exp) : Prop :=
    forall top vals s rho1 rho2,
      un_pre vals s e ->
      env_ok k vals s (occurs_free e) (occurs_free (unthunk top vals s e)) rho1 rho2 ->
      binding_in_map (occurs_free (unthunk top vals s e)) rho2 ->
      preord_exp cenv P P k (e, rho1) (unthunk top vals s e, rho2).

  (* The functions of a block that is kept *)
  Lemma un_rel_funs k top vals s B rho1 rho2 :
    (forall m, m < k -> forall e, un_rel m e) ->
    un_pre_fds vals s B ->
    env_ok k vals s (occurs_free_fundefs B) (occurs_free_fundefs (unthunk_fds top vals s B)) rho1 rho2 ->
    binding_in_map (occurs_free_fundefs (unthunk_fds top vals s B)) rho2 ->
    forall j, j <= k -> forall f, name_in_fundefs B f ->
      preord_val cenv P j (Vfun rho1 B f) (Vfun rho2 (unthunk_fds top vals s B) f).
  Proof.
    intros IHk Hpre Henv Hbind.
    assert (Hbv : forall w, bound_var_fundefs B w -> ~ Dom_map vals w).
    { intros w Hw Hc. destruct Hpre as [_ [_ Hd]]. eapply Hd. constructor; [ eassumption | now left; left; left ]. }
    assert (Hbrv : forall w, bound_var_fundefs B w -> ~ Range_map vals w).
    { intros w Hw Hc. destruct Hpre as [_ [_ Hd]]. eapply Hd. constructor; [ eassumption | now left; left; right ]. }
    assert (Hbs : forall w, bound_var_fundefs B w -> ~ Dom_map s w).
    { intros w Hw Hc. destruct Hpre as [_ [_ Hd]]. eapply Hd. constructor; [ eassumption | now left; right ]. }
    assert (Hbr : forall w, bound_var_fundefs B w -> ~ Range_map s w).
    { intros w Hw Hc. destruct Hpre as [_ [_ Hd]]. eapply Hd. constructor; [ eassumption | now right ]. }
    assert (Hnames : forall w, name_in_fundefs B w -> bound_var_fundefs B w).
    { intros w Hw. now apply name_in_fundefs_bound_var_fundefs. }
    induction j as [j IHj] using lt_wf_rec1. intros Hle f Hf.
    rewrite preord_val_eq. intros vs1 vs2 i t xs1 e1 rho1' Hlen Hfd Hset.
    symmetry in Hset.
    destruct (set_lists_length (def_funs B B rho1 rho1)
                               (def_funs (unthunk_fds top vals s B) (unthunk_fds top vals s B) rho2 rho2)
                               rho1' xs1 vs1 vs2 Hlen Hset) as [rho2' Hset'].
    exists xs1, (unthunk false vals s e1), rho2'.
    split; [ rewrite unthunk_find_def, Hfd; reflexivity |]. split; [ now symmetry |].
    intros Hlt Hall.
    assert (Hin := find_def_correct _ _ _ _ _ Hfd).
    assert (Hin' : fun_in_fundefs (unthunk_fds top vals s B) (f, t, xs1, unthunk false vals s e1)).
    { apply find_def_correct. rewrite unthunk_find_def, Hfd. reflexivity. }
    assert (Hxs : forall w, List.In w xs1 -> bound_var_fundefs B w).
    { intros w Hw. eapply fun_in_fundefs_bound_var_fundefs; [ exact Hin |]. right. now left. }
    assert (Hrnx : forall z, ~ List.In z xs1 -> ~ List.In (rn s z) xs1).
    { intros z Hz. unfold rn. destruct (M.get z s) as [w |] eqn:Hg; [| assumption ].
      intros Hc. eapply Hbr; [ apply Hxs; exact Hc | eexists; eassumption ]. }
    assert (Hrnn : forall z, ~ name_in_fundefs B z -> ~ name_in_fundefs B (rn s z)).
    { intros z Hz. unfold rn. destruct (M.get z s) as [w |] eqn:Hg; [| assumption ].
      intros Hc. eapply Hbr; [ apply Hnames; exact Hc | eexists; eassumption ]. }
    eapply (IHk i ltac:(lia)).
    - eapply un_pre_fds_fun; eassumption.
    - split.
      + intros z Hz1 Hz2. destruct (in_dec Pos.eq_dec z xs1) as [Hzin | Hznin].
        * (* a parameter *)
          rewrite rn_not_dom by (apply Hbs; now apply Hxs).
          intros v1 Hg1.
          destruct (set_lists_Forall2_get _ _ _ _ _ _ _ _ z Hall Hset Hset' Hzin)
            as (v1' & v2' & Hg1' & Hg2' & Hv).
          rewrite Hg1' in Hg1. inv Hg1. eauto.
        * destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
          -- (* a function of the block *)
             rewrite rn_not_dom by (apply Hbs; now apply Hnames).
             intros v1 Hg1. rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin) in Hg1.
             rewrite def_funs_eq in Hg1 by assumption. inv Hg1.
             rewrite <- (set_lists_not_In _ _ _ _ _ Hset' Hznin).
             rewrite def_funs_eq by (now apply unthunk_names_r).
             eexists. split; [ reflexivity |]. eapply IHj; [ exact Hlt | lia | assumption ].
          -- eapply preord_var_env_get_eq.
             ++ eapply preord_var_env_monotonic; [ apply (proj1 Henv) | lia ].
                ** eapply fun_fv; eassumption.
                ** eapply fun_fv; [ exact Hin' | exact Hz2 | now apply Hrnx | ].
                   intros Hc. eapply Hrnn; [ exact Hn | eapply unthunk_names_l; exact Hc ].
             ++ rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin). now apply def_funs_neq.
             ++ rewrite <- (set_lists_not_In _ _ _ _ _ Hset' (Hrnx _ Hznin)).
                apply def_funs_neq. intros Hc. eapply Hrnn; [ exact Hn | eapply unthunk_names_l; exact Hc ].
      + intros c0 v0 Hc0.
        assert (Hd0 : Dom_map vals c0) by (eexists; eassumption).
        assert (Hr0 : Range_map vals v0) by (eexists; eassumption).
        eapply const_ok_env; [ eapply const_ok_mono; [ now eapply (proj2 Henv) | lia ] | | ].
        * rewrite <- (set_lists_not_In _ _ _ _ _ Hset)
            by (intros Hc; eapply Hbv; [ apply Hxs; exact Hc | exact Hd0 ]).
          apply def_funs_neq. intros Hc. eapply Hbv; [ apply Hnames; exact Hc | exact Hd0 ].
        * rewrite <- (set_lists_not_In _ _ _ _ _ Hset')
            by (intros Hc; eapply Hbrv; [ apply Hxs; exact Hc | exact Hr0 ]).
          apply def_funs_neq. intros Hc. apply unthunk_names_l in Hc.
          eapply Hbrv; [ apply Hnames; exact Hc | exact Hr0 ].
    - intros z Hz. destruct (in_dec Pos.eq_dec z xs1) as [Hzin | Hznin].
      + eapply get_set_lists_In_xs; eassumption.
      + rewrite <- (set_lists_not_In _ _ _ _ _ Hset' Hznin).
        destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * rewrite def_funs_eq by (now apply unthunk_names_r). eauto.
        * rewrite def_funs_neq by (intros Hc; apply Hn; eapply unthunk_names_l; exact Hc).
          apply Hbind. eapply fun_fv; [ exact Hin' | exact Hz | assumption | ].
          intros Hc; apply Hn; eapply unthunk_names_l; exact Hc.
  Qed.

  Lemma un_rel_all : forall k e, un_rel k e.
  Proof.
    induction k as [k IHk] using lt_wf_rec1.
    assert (Hmain : (forall e, un_rel k e) /\ (forall B : fundefs, True)); [| apply Hmain ].
    apply exp_fds_ind; try (intros; exact I).
    - (* Econstr *)
      intros x t ys e IHe top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk] in *.
      destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxv & Hxr & Hxd & Hxs).
      eapply preord_exp_constr_compat.
      + eapply div_bound_constr.
      + eapply div_bound_OOT.
      + eapply env_ok_list; [ eassumption | |]; intros y Hy.
        * now constructor.
        * constructor. now apply in_map.
      + intros m vs1 vs2 Hlt Hall.
        eapply (IHk m Hlt); [ eapply un_pre_k_constr; eassumption | | ].
        * eapply env_ok_set;
            [ eapply env_ok_mono; [ eassumption | lia ] | | assumption | assumption | assumption | assumption | | ].
          -- rewrite preord_val_eq. split; [ reflexivity | assumption ].
          -- intros z Hz Hn. eapply Free_Econstr2; [ congruence | assumption ].
          -- intros z Hz Hn. eapply Free_Econstr2; [ congruence | assumption ].
        * eapply binding_set_k; [ eassumption |].
          intros z Hz Hn. eapply Free_Econstr2; [ congruence | assumption ].
    - (* Ecase [] *)
      intros x top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk List.map].
      eapply preord_exp_case_nil_compat. eapply div_bound_OOT.
    - (* Ecase *)
      intros x l c e IHe IHl top vals s rho1 rho2 Hpre Henv Hbind.
      specialize (IHl top vals s rho1 rho2 (un_pre_case_tl _ _ _ _ _ _ Hpre)).
      cbn [unthunk List.map fst snd] in *.
      eapply preord_exp_case_cons_compat.
      + eapply div_bound_case_hd.
      + eapply div_bound_case_tl.
      + eapply div_bound_OOT.
      + clear. induction l as [| [c0 e0] l IHl]; simpl; constructor; auto.
      + apply (proj1 Henv); now constructor.
      + intros m Hlt. eapply (IHk m Hlt); [ eapply un_pre_case_hd; eassumption | | ].
        * eapply env_ok_antimon; [ eapply env_ok_mono; [ eassumption | lia ] | |];
            intros z Hz; now eapply Free_Ecase2.
        * eapply binding_in_map_antimon; [| eassumption ]. intros z Hz. now eapply Free_Ecase2.
      + eapply IHl.
        * eapply env_ok_antimon; [ eassumption | |]; intros z Hz; now eapply Free_Ecase3.
        * eapply binding_in_map_antimon; [| eassumption ]. intros z Hz. now eapply Free_Ecase3.
    - (* Eproj *)
      intros x t n y e IHe top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk] in *.
      destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxv & Hxr & Hxd & Hxs).
      eapply preord_exp_proj_compat.
      + eapply div_bound_proj.
      + eapply div_bound_OOT.
      + apply (proj1 Henv); now constructor.
      + intros m v1 v2 Hlt Hv.
        eapply (IHk m Hlt); [ eapply un_pre_k_proj; eassumption | | ].
        * eapply env_ok_set;
            [ eapply env_ok_mono; [ eassumption | lia ] | exact Hv | assumption | assumption | assumption
              | assumption | | ];
            intros z Hz Hn; (eapply Free_Eproj2; [ congruence | assumption ]).
        * eapply binding_set_k; [ eassumption |].
          intros z Hz Hn. eapply Free_Eproj2; [ congruence | assumption ].
    - (* Eletapp *)
      intros x f ft ys e IHe top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk] in *.
      destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxv & Hxr & Hxd & Hxs).
      destruct (M.get f vals) as [v |] eqn:Hget.
      + (* the call is removed *)
        assert (Hpre' : un_pre vals (M.set x v s) e).
        { assert (Hub := proj1 Hpre). inv Hub.
          eapply un_pre_set_s; [ eapply un_pre_k_letapp; eassumption | assumption |].
          intros Hc. destruct (un_pre_bound _ _ _ v Hpre ltac:(now constructor)) as (_ & _ & Hr & _).
          apply Hr. eexists. eassumption. }
        destruct Henv as [Ha Hb].
        destruct (Hb f v Hget) as (rhoc & B & t0 & x0 & b & v2 & Hgf & Hfd & Hgv & Hnd & Hval).
        intros r cin cout Hle Hrun.
        destruct (bsf_inv cenv _ _ _ _ _ Hrun) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
        * destruct (bsf_oot0 cenv rho2 (unthunk top vals (M.set x v s) e)) as [tr Htr].
          exists OOT, 0, tr. split; [ exact Htr | split; [| exact I ] ].
          now apply div_bound_oot0.
        * change (cin0 + 1 <= k) in Hle.
          destruct (bs_letapp cenv _ _ _ _ _ _ _ _ _ Hbs)
            as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd' & Hs & Hc).
          rewrite Hgf in Hg. inv Hg. rewrite Hfd in Hfd'. injection Hfd' as Et Exs Eb. subst t0 xs eb.
          destruct vs as [| a [| ? ?]]; simpl in Hs; try discriminate. inv Hs.
          destruct Hc as [(v1 & c1 & c2 & tr1 & tr2 & Heq & Hb1 & Hb2) | [-> Hoot]].
          -- (* the call returns *)
             subst cin0.
             assert (Hv12 : preord_val cenv P (k - c1) v1 v2) by (eapply Hval; [ exact Hb1 | lia ]).
             assert (Hrel : preord_exp cenv P P (k - c1 - 1) (e, M.set x v1 rho1)
                                       (unthunk top vals (M.set x v s) e, rho2)).
             { eapply (IHk (k - c1 - 1) ltac:(lia)); [ exact Hpre' | | exact Hbind ].
               split.
               - intros z Hz1 Hz2. destruct (Pos.eq_dec z x) as [-> | Hzx].
                 + rewrite rn_set_eq. intros w Hw. rewrite M.gss in Hw. inv Hw.
                   exists v2. split; [ exact Hgv |]. eapply preord_val_monotonic; [ exact Hv12 | lia ].
                 + rewrite rn_set_neq in Hz2 by assumption. rewrite rn_set_neq by assumption.
                   eapply preord_var_env_get_eq.
                   * eapply preord_var_env_monotonic; [ eapply Ha | lia ].
                     -- eapply Free_Eletapp2; [ congruence | exact Hz1 ].
                     -- exact Hz2.
                   * now rewrite M.gso.
                   * reflexivity.
               - intros c0 v0 Hc0.
                 eapply const_ok_env; [ eapply const_ok_mono; [ now eapply Hb | lia ] | | reflexivity ].
                 rewrite M.gso; [ reflexivity |]. intros ->. apply Hxv. eexists; eassumption. }
             assert (Hle2 : c2 <= k - c1 - 1) by lia.
             destruct (Hrel r c2 tr2 Hle2 Hb2) as (r2 & cin2 & cout2 & Hrun2 & HP2 & Hres2).
             exists r2, cin2, cout2. split; [ exact Hrun2 | split ].
             ++ eapply div_bound_letapp_l; [ exact Hgf | exact Hl | exact Hfd | reflexivity | exact Hb1 | exact HP2 ].
             ++ eapply preord_res_monotonic; [ exact Hres2 |].
                change (k - (c1 + c2 + 1) <= k - c1 - 1 - c2). lia.
          -- (* the call runs out of fuel *)
             destruct (bsf_oot0 cenv rho2 (unthunk top vals (M.set x v s) e)) as [tr Htr].
             exists OOT, 0, tr. split; [ exact Htr | split; [| exact I ] ].
             eapply div_bound_letapp_oot_l; [ exact Hgf | exact Hl | exact Hfd | reflexivity | apply Hnd | eauto ].
      + eapply preord_exp_letapp_compat.
        * eapply div_bound_letapp.
        * eapply div_bound_letapp_OOT.
        * eapply div_bound_OOT.
        * apply (proj1 Henv); constructor; now left.
        * eapply env_ok_list; [ eassumption | |]; intros y Hy.
          -- constructor. now right.
          -- constructor. right. now apply in_map.
        * intros m v1 v2 Hlt Hv.
          eapply (IHk m Hlt); [ eapply un_pre_k_letapp; eassumption | | ].
          -- eapply env_ok_set;
               [ eapply env_ok_mono; [ eassumption | lia ] | exact Hv | assumption | assumption | assumption
                 | assumption | | ];
               intros z Hz Hn; (eapply Free_Eletapp2; [ congruence | assumption ]).
          -- eapply binding_set_k; [ eassumption |].
             intros z Hz Hn. eapply Free_Eletapp2; [ congruence | assumption ].
    - (* Efun *)
      intros B _ Hbody e IHe top vals s rho1 rho2 Hpre Henv Hbind.
      destruct (unthunk_Efun top vals s B e)
        as [(c & t & x & body & v & -> & Hres & Hch & Hox & Hoc & Heq) | Heq];
        rewrite Heq in Henv, Hbind |- *; clear Heq.
      + (* a constant *)
        pose (body' := unthunk false vals s body).
        pose (K := fun w : var => Efun (Fcons c t [x] (Ehalt w) Fnil) (unthunk top (M.set c w vals) s e)).
        assert (HpreB := un_pre_fun_B _ _ _ _ Hpre).
        assert (Hprebody := un_pre_fds_body _ _ _ _ _ _ _ HpreB).
        destruct (un_pre_bound _ _ _ c Hpre ltac:(constructor; constructor; now left))
          as (_ & Hcv & Hcr & Hcd & Hcs).
        destruct (un_pre_bound _ _ _ x Hpre ltac:(constructor; constructor; right; now left))
          as (_ & Hxv & Hxr & Hxd & Hxs).
        destruct (un_pre_const_k _ _ _ _ _ _ _ _ _ Hpre Hres Hox Hoc) as [Hvk Hprek].
        assert (Hvc : v <> c) by (eapply result_occ; eassumption).
        assert (Hvx : v <> x) by (eapply result_occ; eassumption).
        assert (HKv : occurs_free (K v) v).
        { unfold K. apply Free_Efun2. eapply Free_Fcons1; [ exact Hvc | | | constructor ].
          - intros [Hc | []]. congruence.
          - intros Hc. inv Hc. }
        assert (Hfvb : occurs_free body' \subset occurs_free (splice body' K))
          by (eapply splice_fv_l; eassumption).
        assert (Hbind_body : binding_in_map (occurs_free body') rho2)
          by (eapply binding_in_map_antimon; [ exact Hfvb | exact Hbind ]).
        edestruct (run_pre_exists body' rho2 v) as (rho2' & v2 & Hrun & Hgv);
          [ eapply cheap_pre; exact Hch | exact Hres | exact Hbind_body |].
        edestruct (run_pre_eval cenv body' rho2 rho2' v v2) as (cb & trb & Hevalb);
          [ exact Hrun | exact Hres | exact Hgv |].
        assert (Hframe : forall z, ~ bound_var body z -> M.get z rho2' = M.get z rho2).
        { intros z Hz. eapply run_pre_frame; [ exact Hrun |]. intros Hc. apply Hz.
          eapply unthunk_bv_exp. exact Hc. }
        (* the body of the constant does not run forever *)
        assert (Hndb : forall a, ~ div (M.set x a (def_funs (Fcons c t [x] body Fnil)
                                                       (Fcons c t [x] body Fnil) rho1 rho1)) body).
        { intros a. eapply (proj1 not_div_exp body false vals s);
                      [ exact Hprebody | eapply cheap_pre; exact Hch |].
          eapply nd_ok_set; [| assumption ]. cbn [def_funs]. eapply nd_ok_set; [| assumption ].
          eapply env_ok_nd; eassumption. }
        (* the body of the constant and the code that is evaluated early *)
        assert (Hbody_k : forall a, preord_exp cenv P P k
                    (body, M.set x a (def_funs (Fcons c t [x] body Fnil) (Fcons c t [x] body Fnil) rho1 rho1))
                    (body', rho2)).
        { intros a. eapply (Hbody _ _ _ _ eq_refl false vals s); [ exact Hprebody | | exact Hbind_body ].
          split.
          - intros z Hz1 Hz2.
            assert (Hzx : z <> x).
            { intros ->. rewrite rn_not_dom in Hz2 by assumption. eapply (occ_not_free _ _ Hox); exact Hz2. }
            assert (Hzc : z <> c).
            { intros ->. rewrite rn_not_dom in Hz2 by assumption. eapply (occ_not_free _ _ Hoc); exact Hz2. }
            eapply preord_var_env_get_eq.
            + apply (proj1 Henv).
              * eapply Free_Efun2. eapply Free_Fcons1; [ exact Hzc | | | exact Hz1 ].
                -- intros [Hc | []]. congruence.
                -- intros Hc. inv Hc.
              * apply Hfvb. exact Hz2.
            + rewrite M.gso by assumption. cbn [def_funs]. now rewrite M.gso.
            + reflexivity.
          - intros c0 v0 Hc0. eapply const_ok_env; [ eapply (proj2 Henv); exact Hc0 | | reflexivity ].
            rewrite M.gso by (intros ->; apply Hxv; eexists; eassumption). cbn [def_funs].
            rewrite M.gso by (intros ->; apply Hcv; eexists; eassumption). reflexivity. }
        (* what the body returns is related to the value computed early *)
        assert (Hk2 : forall a cin v1 tr,
                   bsf (M.set x a (def_funs (Fcons c t [x] body Fnil) (Fcons c t [x] body Fnil) rho1 rho1))
                       body cin (Res v1) tr ->
                   cin <= k -> preord_val cenv P (k - cin) v1 v2).
        { intros a cin v1 tr Hrun0 Hle0.
          destruct (Hbody_k a (Res v1) cin tr Hle0 Hrun0) as (r2 & cin2 & cout2 & Hrun2 & _ & Hres2).
          destruct r2 as [| v2']; [ destruct Hres2 |].
          destruct (bsf_res_det cenv _ _ _ _ _ _ _ _ Hevalb Hrun2) as [Heq _]. subst v2'. exact Hres2. }
        eapply preord_exp_splice; [ exact Hrun | exact Hres |]. cbv beta.
        eapply preord_exp_fun_compat; [ eapply div_bound_OOT | eapply div_bound_fun |].
        eapply preord_exp_monotonic with (k := k); [| lia ].
        eapply IHe; [ exact Hprek | | ].
        * cbn [def_funs]. split.
          -- intros z Hz1 Hz2. destruct (Pos.eq_dec z c) as [-> | Hzc].
             ++ (* the constant itself *)
                rewrite rn_not_dom by assumption. apply preord_var_env_extend_eq.
                rewrite preord_val_eq. intros vs1 vs2 i t1 xs1 e1 rho1' Hlen Hfd Hset.
                simpl in Hfd. rewrite peq_true in Hfd. injection Hfd as Et Exs Eb. subst t1 xs1 e1.
                destruct vs1 as [| a1 [| ? ?]]; simpl in Hset; try discriminate.
                injection Hset as Hset. subst rho1'.
                destruct vs2 as [| a2 [| ? ?]]; simpl in Hlen; try discriminate.
                do 3 eexists. split; [ simpl; rewrite peq_true; reflexivity |]. split; [ simpl; reflexivity |].
                intros Hlt Hall r cin cout Hle0 Hrun0. change (cin <= i) in Hle0.
                assert (Hgv' : M.get v (M.set x a2 (M.set c (Vfun rho2' (Fcons c t [x] (Ehalt v) Fnil) c) rho2'))
                               = Some v2).
                { rewrite !M.gso by assumption. exact Hgv. }
                destruct r as [| v1].
                ** destruct (bsf_oot0 cenv (M.set x a2 (M.set c (Vfun rho2' (Fcons c t [x] (Ehalt v) Fnil) c) rho2'))
                                      (Ehalt v)) as [tr0 Htr0].
                   exists OOT, 0, tr0. split; [ exact Htr0 | split; [| exact I ] ].
                   apply div_bound_not_div. apply Hndb.
                ** destruct (bsf_halt cenv _ _ _ Hgv') as [tr0 Htr0].
                   exists (Res v2), 1, tr0. split; [ exact Htr0 | split ].
                   --- apply div_bound_not_div. apply Hndb.
                   --- simpl. eapply preord_val_monotonic; [ eapply (Hk2 a1); [ exact Hrun0 | lia ] |].
                       change (i - cin <= k - cin). lia.
             ++ (* another variable *)
                assert (Hnb : ~ bound_var body (rn s z)).
                { unfold rn. destruct (M.get z s) as [w |] eqn:Hg; intros Hc.
                  - destruct (un_pre_bound _ _ _ w Hpre ltac:(constructor; now eapply Bound_Fcons3))
                      as (_ & _ & _ & _ & Hr).
                    apply Hr. eexists; eassumption.
                  - destruct (un_pre_bound _ _ _ z Hpre ltac:(constructor; now eapply Bound_Fcons3))
                      as (Hnf & _).
                    apply Hnf. eapply Free_Efun1; [| exact Hz1 ].
                    intros Hn. apply name_const in Hn. contradiction. }
                eapply preord_var_env_get_eq.
                ** apply (proj1 Henv).
                   --- eapply Free_Efun1; [| exact Hz1 ]. intros Hn. apply name_const in Hn. contradiction.
                   --- apply (splice_fv_r _ _ _ Hres). constructor.
                       +++ cbv beta. eapply Free_Efun1; [| exact Hz2 ]. intros Hn. apply name_const in Hn.
                           revert Hn. now apply rn_neq_range.
                       +++ intros Hc. apply Hnb. eapply unthunk_bv_exp. eapply pre_bv_bound_var. exact Hc.
                ** now rewrite M.gso.
                ** rewrite M.gso by (now apply rn_neq_range). now apply Hframe.
          -- intros c0 v0 Hc0. destruct (Pos.eq_dec c0 c) as [-> | Hneq].
             ++ rewrite M.gss in Hc0. inv Hc0.
                exists rho1, (Fcons c t [x] body Fnil), t, x, body, v2.
                split; [ now rewrite M.gss |]. split; [ simpl; now rewrite peq_true |].
                split; [ rewrite M.gso by assumption; exact Hgv |]. split; [ exact Hndb | exact Hk2 ].
             ++ rewrite M.gso in Hc0 by assumption.
                eapply const_ok_env; [ eapply (proj2 Henv); exact Hc0 | | ].
                ** rewrite M.gso; [ reflexivity |]. intros ->. apply Hcv. eexists; eassumption.
                ** rewrite M.gso by (intros ->; apply Hcr; eexists; eassumption).
                   apply Hframe. intros Hc.
                   destruct (un_pre_bound _ _ _ v0 Hpre ltac:(constructor; now eapply Bound_Fcons3))
                     as (_ & _ & Hr & _).
                   apply Hr. eexists; eassumption.
        * cbn [def_funs]. intros z Hz. destruct (Pos.eq_dec z c) as [-> | Hzc]; [ rewrite M.gss; eauto |].
          rewrite M.gso by assumption.
          apply (run_pre_binding body' rho2 rho2' (occurs_free (splice body' K)) Hrun Hbind z).
          destruct (classic (pre_bv body' z)) as [Hpb | Hpb]; [ now right | left ].
          apply (splice_fv_r _ _ _ Hres). constructor; [| exact Hpb ].
          unfold K. eapply Free_Efun1; [| exact Hz ]. intros Hn. apply name_const in Hn. contradiction.
      + (* a block that is kept *)
        assert (HpreB := un_pre_fun_B _ _ _ _ Hpre).
        assert (Hbv : forall w, bound_var_fundefs B w -> ~ Dom_map vals w).
        { intros w Hw. now destruct (un_pre_bound _ _ _ w Hpre ltac:(now constructor)) as (_ & H1 & H2 & H3 & H4). }
        assert (Hbrv : forall w, bound_var_fundefs B w -> ~ Range_map vals w).
        { intros w Hw. now destruct (un_pre_bound _ _ _ w Hpre ltac:(now constructor)) as (_ & H1 & H2 & H3 & H4). }
        assert (Hbs : forall w, bound_var_fundefs B w -> ~ Dom_map s w).
        { intros w Hw. now destruct (un_pre_bound _ _ _ w Hpre ltac:(now constructor)) as (_ & H1 & H2 & H3 & H4). }
        assert (Hbr : forall w, bound_var_fundefs B w -> ~ Range_map s w).
        { intros w Hw. now destruct (un_pre_bound _ _ _ w Hpre ltac:(now constructor)) as (_ & H1 & H2 & H3 & H4). }
        assert (Hnames : forall w, name_in_fundefs B w -> bound_var_fundefs B w).
        { intros w Hw. now apply name_in_fundefs_bound_var_fundefs. }
        assert (Hclo : forall j, j <= k -> forall f, name_in_fundefs B f ->
                   preord_val cenv P j (Vfun rho1 B f) (Vfun rho2 (unthunk_fds top vals s B) f)).
        { eapply un_rel_funs; [ exact IHk | exact HpreB | | ].
          - eapply env_ok_antimon; [ eassumption | |]; intros z Hz; now eapply Free_Efun2.
          - eapply binding_in_map_antimon; [| eassumption ]. intros z Hz. now eapply Free_Efun2. }
        assert (Hrnn : forall z, ~ name_in_fundefs B z -> ~ name_in_fundefs B (rn s z)).
        { intros z Hz. unfold rn. destruct (M.get z s) as [w |] eqn:Hg; [| assumption ].
          intros Hc. eapply Hbr; [ apply Hnames; exact Hc | eexists; eassumption ]. }
        eapply preord_exp_fun_compat; [ eapply div_bound_OOT | eapply div_bound_fun |].
        eapply preord_exp_monotonic with (k := k); [| lia ].
        eapply IHe; [ eapply un_pre_fun_k; eassumption | | ].
        * split.
          -- intros z Hz1 Hz2. destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
             ++ rewrite rn_not_dom by (apply Hbs; now apply Hnames).
                intros v1 Hg1. rewrite def_funs_eq in Hg1 by assumption. inv Hg1.
                rewrite def_funs_eq by (now apply unthunk_names_r).
                eexists. split; [ reflexivity |]. apply Hclo; [ lia | assumption ].
             ++ eapply preord_var_env_get_eq.
                ** apply (proj1 Henv).
                   --- now eapply Free_Efun1.
                   --- eapply Free_Efun1; [| exact Hz2 ].
                       intros Hc. eapply Hrnn; [ exact Hn | eapply unthunk_names_l; exact Hc ].
                ** now apply def_funs_neq.
                ** apply def_funs_neq. intros Hc. eapply Hrnn; [ exact Hn | eapply unthunk_names_l; exact Hc ].
          -- intros c0 v0 Hc0. eapply const_ok_env; [ eapply (proj2 Henv); exact Hc0 | | ].
             ++ apply def_funs_neq. intros Hc. eapply Hbv; [ apply Hnames; exact Hc | eexists; eassumption ].
             ++ apply def_funs_neq. intros Hc. apply unthunk_names_l in Hc.
                eapply Hbrv; [ apply Hnames; exact Hc | eexists; eassumption ].
        * intros z Hz. destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
          -- rewrite def_funs_eq by (now apply unthunk_names_r). eauto.
          -- rewrite def_funs_neq by (intros Hc; apply Hn; eapply unthunk_names_l; exact Hc).
             apply Hbind. eapply Free_Efun1; [| exact Hz ].
             intros Hc; apply Hn; eapply unthunk_names_l; exact Hc.
    - (* Eapp *)
      intros f t ys top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk] in *.
      destruct (M.get f vals) as [v |] eqn:Hget.
      + (* the call is removed *)
        destruct Henv as [Ha Hb].
        destruct (Hb f v Hget) as (rhoc & B & t0 & x0 & b & v2 & Hgf & Hfd & Hgv & Hnd & Hval).
        intros r cin cout Hle Hrun.
        destruct (bsf_inv cenv _ _ _ _ _ Hrun) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
        * destruct (bsf_oot0 cenv rho2 (Ehalt v)) as [tr Htr].
          exists OOT, 0, tr. split; [ exact Htr | split; [| exact I ] ].
          now apply div_bound_oot0.
        * change (cin0 + 1 <= k) in Hle.
          destruct (bs_app cenv _ _ _ _ _ _ _ Hbs)
            as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd' & Hs & Hbody0).
          rewrite Hgf in Hg. injection Hg as E1 E2 E3. subst rho' fl f'.
          rewrite Hfd in Hfd'. injection Hfd' as Et Exs Eb. subst t0 xs eb.
          destruct vs as [| a [| ? ?]]; simpl in Hs; try discriminate. inv Hs.
          assert (Hndapp : ~ div rho1 (Eapp f t ys)).
          { intros Hd. eapply (Hnd a).
            eapply div_app; [ exact Hd | exact Hgf | exact Hl | exact Hfd | reflexivity ]. }
          destruct r as [| v1].
          -- destruct (bsf_oot0 cenv rho2 (Ehalt v)) as [tr Htr].
             exists OOT, 0, tr. split; [ exact Htr | split; [| exact I ] ].
             now apply div_bound_not_div.
          -- destruct (bsf_halt cenv _ _ _ Hgv) as [tr Htr].
             exists (Res v2), 1, tr. split; [ exact Htr | split ].
             ++ now apply div_bound_not_div.
             ++ simpl. eapply preord_val_monotonic; [ eapply Hval; [ exact Hbody0 | lia ] |].
                change (k - (cin0 + 1) <= k - cin0). lia.
      + eapply preord_exp_app_compat.
        * eapply div_bound_app.
        * eapply div_bound_OOT.
        * apply (proj1 Henv); now constructor.
        * eapply env_ok_list; [ eassumption | |]; intros y Hy.
          -- now constructor.
          -- constructor. now apply in_map.
    - (* Eprim_val *)
      intros x p e IHe top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk] in *.
      destruct (un_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxv & Hxr & Hxd & Hxs).
      eapply preord_exp_prim_val_compat.
      + eapply div_bound_primval.
      + eapply div_bound_OOT.
      + intros m Hlt. eapply (IHk m Hlt); [ eapply un_pre_k_prim_val; eassumption | | ].
        * eapply env_ok_set;
            [ eapply env_ok_mono; [ eassumption | lia ] | | assumption | assumption | assumption | assumption | | ].
          -- rewrite preord_val_eq. reflexivity.
          -- intros z Hz Hn. eapply Free_Eprim_val; [ congruence | assumption ].
          -- intros z Hz Hn. eapply Free_Eprim_val; [ congruence | assumption ].
        * eapply binding_set_k; [ eassumption |].
          intros z Hz Hn. eapply Free_Eprim_val; [ congruence | assumption ].
    - (* Eprim *)
      intros x p ys e IHe top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk] in *.
      eapply preord_exp_prim_compat.
      + eapply div_bound_OOT.
      + eapply env_ok_list; [ eassumption | |]; intros y Hy.
        * now constructor.
        * constructor. now apply in_map.
    - (* Ehalt *)
      intros x top vals s rho1 rho2 Hpre Henv Hbind. cbn [unthunk] in *.
      eapply preord_exp_halt_compat.
      + eapply div_bound_OOT.
      + eapply div_bound_base.
      + apply (proj1 Henv); now constructor.
  Qed.

End UnSem.


(** * The top-level theorem *)

Theorem unthunk_correct_top cenv e :
  well_scoped e ->
  well_scoped (unthunk true (M.empty _) (M.empty _) e) /\
  occurs_free (unthunk true (M.empty _) (M.empty _) e) \subset occurs_free e /\
  bound_var (unthunk true (M.empty _) (M.empty _) e) \subset bound_var e /\
  (forall k rho1 rho2,
      preord_env_P cenv (div_bound cenv) (occurs_free e) k rho1 rho2 ->
      binding_in_map (occurs_free e) rho1 ->
      preord_exp cenv (div_bound cenv) (div_bound cenv) k (e, rho1)
                 (unthunk true (M.empty _) (M.empty _) e, rho2)).
Proof.
  intros [Hub Hdis].
  assert (Hpre : un_pre (M.empty var) (M.empty var) e).
  { split; [ assumption | split; [ assumption |] ].
    constructor. intros z Hz. inv Hz.
    match goal with H : Ensembles.In _ (_ :|: _) z |- _ => inv H end.
    - match goal with H : Ensembles.In _ (_ :|: _) z |- _ => inv H end.
      + match goal with H : Ensembles.In _ (_ :|: _) z |- _ => inv H end.
        * match goal with H : Ensembles.In _ (Dom_map _) z |- _ => apply Dom_map_empty_var in H; inv H end.
        * match goal with H : Ensembles.In _ (Range_map _) z |- _ => apply Range_map_empty_var in H; inv H end.
      + match goal with H : Ensembles.In _ (Dom_map _) z |- _ => apply Dom_map_empty_var in H; inv H end.
    - match goal with H : Ensembles.In _ (Range_map _) z |- _ => apply Range_map_empty_var in H; inv H end. }
  assert (Hfv : occurs_free (unthunk true (M.empty _) (M.empty _) e) \subset occurs_free e).
  { intros z Hz. destruct (proj1 unthunk_fv e true _ _ Hpre z Hz) as [[z0 [Hz0 Heq]] | Hr].
    - rewrite rn_empty in Heq. now subst.
    - apply Range_map_empty_var in Hr. inv Hr. }
  assert (Hbv := unthunk_bv_exp e true (M.empty var) (M.empty var)).
  split; [| split; [ exact Hfv | split; [ exact Hbv |] ] ].
  - split; [ now apply unthunk_ub |].
    eapply Disjoint_Included; [ exact Hfv | exact Hbv | exact Hdis ].
  - intros k rho1 rho2 Henv Hbind. eapply un_rel_all; [ exact Hpre | | ].
    + split.
      * intros z Hz1 Hz2. rewrite rn_empty. now apply Henv.
      * intros c v Hc. rewrite M.gempty in Hc. discriminate.
    + intros z Hz. apply Hfv in Hz. destruct (Hbind z Hz) as [v1 Hv1].
      destruct (Henv z Hz v1 Hv1) as [v2 [Hv2 _]]. eauto.
Qed.
