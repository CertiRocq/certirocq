(* Correctness of [tail_calls] and [inline_case] *)

From Stdlib Require Import Lists.List NArith.BinNat PArith.BinPos micromega.Lia
     Sets.Ensembles Relations.Relations Arith.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.Ensembles_util
        LambdaANF.List_util LambdaANF.tactics LambdaANF.map_util LambdaANF.set_util
        LambdaANF.functions LambdaANF.term_util LambdaANF.algebra
        LambdaANF.logical_relations LambdaANF.bounds.
Require Import LambdaANF.rename LambdaANF.alpha_conv LambdaANF.shrink_cps_correct
        LambdaANF.merge_dup_funs_correct.
Require Import LambdaANF.state LambdaANF.merge_dup_funs LambdaANF.case_inline.

Import ListNotations.

Close Scope Z_scope.
Local Open Scope alg_scope.


(** * Evaluations that stop one step before the end *)

Ltac unfold_all :=
  try unfold zero in *;
  try unfold one_ctx in *;
  try unfold one in *;
  try unfold one_i in *;
  try unfold HRes in *;
  try unfold HRexp_f in *; try unfold fuel_res in *; try unfold fuel_res_exp in *; try unfold fuel_res_pre in *;
  try unfold HRexp_t in *; try unfold trace_res in *; try unfold trace_res_exp in *; try unfold trace_res_pre in *.

Section Cut.

  Context (cenv : ctor_env).

  Lemma one_fuel (e : exp) : @one nat fuel_res_exp e = 1.
  Proof. reflexivity. Qed.

  Lemma one_trace (e : exp) :
    @one (nat * nat) trace_res_exp e =
    match e with
    | Eletapp _ _ _ _ _ | Eapp _ _ _ | Eprim_val _ _ _ => (0, 1)
    | _ => (1, 0)
    end.
  Proof. destruct e; reflexivity. Qed.

  Lemma bstep_fuel_run_eq rho e c r cout c' cout' :
    @bstep cenv nat fuel_res (nat * nat) trace_res rho e c r cout ->
    c' = (c <+> @one nat (@HRexp_f nat fuel_res) e) ->
    cout' = (cout <+> @one (nat * nat) (@HRexp_t (nat * nat) trace_res) e) ->
    @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rho e c' r cout'.
  Proof. intros Hs -> ->. econstructor 2. exact Hs. Qed.

  (* The last step of an evaluation that returns a value is a [Ehalt]: with one
     step less, the evaluation runs out of fuel with one [Ehalt] less in its trace *)
  Lemma bstep_cut_last :
    forall rho e c r (cout : nat * nat),
      @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rho e c r cout ->
      forall v, r = Res v ->
      exists c', c = S c' /\ 1 <= fst cout /\
            @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rho e c' OOT (fst cout - 1, snd cout).
  Proof.
    intros rho e c r cout Hstep.
    set (P := fun rho e (c : nat) (r : @res val) (cout : nat * nat) =>
                forall v, r = Res v ->
                (exists x, e = Ehalt x /\ c = 0 /\ cout = (0, 0)) \/
                (exists c', c = S c' /\ 1 <= fst cout /\
                      @bstep cenv nat fuel_res (nat * nat) trace_res rho e c' OOT (fst cout - 1, snd cout))).
    set (P0 := fun rho e (c : nat) (r : @res val) (cout : nat * nat) =>
                 forall v, r = Res v ->
                 exists c', c = S c' /\ 1 <= fst cout /\
                       @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rho e c' OOT (fst cout - 1, snd cout)).
    induction Hstep using bstep_fuel_ind' with (P := P) (P0 := P0); unfold P, P0 in *;
      intros w Heq; subst.
    - (* constr *)
      edestruct IHHstep as [c' [Hc [Hle Hs]]]; [ reflexivity |]. subst.
      right. exists c'. split; [ reflexivity | split; [ eassumption |] ].
      econstructor; eauto.
    - (* proj *)
      edestruct IHHstep as [c' [Hc [Hle Hs]]]; [ reflexivity |]. subst.
      right. exists c'. split; [ reflexivity | split; [ eassumption |] ].
      econstructor; eauto.
    - (* case *)
      edestruct IHHstep as [c' [Hc [Hle Hs]]]; [ reflexivity |]. subst.
      right. exists c'. split; [ reflexivity | split; [ eassumption |] ].
      econstructor; eauto.
    - (* app *)
      edestruct IHHstep as [c' [Hc [Hle Hs]]]; [ reflexivity |]. subst.
      right. exists c'. split; [ reflexivity | split; [ eassumption |] ].
      econstructor; eauto.
    - (* letapp *)
      edestruct IHHstep2 as [c' [Hc [Hle Hs]]]; [ reflexivity |]. subst.
      right. exists (cin1 + c'). destruct cout1 as [t1 a1]. destruct cout2 as [t2 a2].
      simpl in *. split; [ simpl; lia | split; [ lia |] ].
      replace (t1 + t2 - 1, a1 + a2) with ((t1, a1) <+> (t2 - 1, a2)).
      2:{ simpl. f_equal. lia. }
      econstructor; eauto.
    - (* letapp OOT *) discriminate.
    - (* fun *)
      edestruct IHHstep as [c' [Hc [Hle Hs]]]; [ reflexivity |]. subst.
      right. exists c'. split; [ reflexivity | split; [ eassumption |] ].
      econstructor; eauto.
    - (* prim_val *)
      edestruct IHHstep as [c' [Hc [Hle Hs]]]; [ reflexivity |]. subst.
      right. exists c'. split; [ reflexivity | split; [ eassumption |] ].
      econstructor; eauto.
    - (* halt *)
      left. eexists. split; [ reflexivity | split; reflexivity ].
    - (* OOT *) discriminate.
    - (* step *)
      edestruct IHHstep as [[x [He [Hc Hcout]]] | [c' [Hc [Hle Hs]]]]; [ reflexivity | |]; subst.
      + exists 0. split; [ reflexivity |]. simpl. split; [ lia |].
        econstructor 1. simpl. unfold_all. simpl. lia.
      + exists (c' + 1). destruct cout as [t a]. simpl in Hle.
        split; [ unfold_all; simpl; lia |].
        split; [ unfold_all; destruct e; simpl; lia |].
        eapply bstep_fuel_run_eq. eassumption.
        * unfold_all. simpl. lia.
        * unfold_all. destruct e; simpl; f_equal; lia.
  Qed.

  (* Inversion of the evaluation of a call *)
  Lemma bstep_letapp_inv rho x f t ys e c r (cout : nat * nat) :
    @bstep cenv nat fuel_res (nat * nat) trace_res rho (Eletapp x f t ys e) c r cout ->
    exists rhoc fl f' vs xs eb rhof,
      rho ! f = Some (Vfun rhoc fl f') /\ get_list ys rho = Some vs /\
      find_def f' fl = Some (t, xs, eb) /\
      set_lists xs vs (def_funs fl fl rhoc rhoc) = Some rhof /\
      ((exists v c1 c2 cout1 cout2,
           @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rhof eb c1 (Res v) cout1 /\
           @bstep_fuel cenv nat fuel_res (nat * nat) trace_res (M.set x v rho) e c2 r cout2 /\
           c = c1 + c2 /\ cout = (fst cout1 + fst cout2, snd cout1 + snd cout2)) \/
       (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res rhof eb c OOT cout /\ r = OOT)).
  Proof.
    intros H. inv H.
    - do 7 eexists. split; [ eassumption | split; [ eassumption | split; [ eassumption | split; [ eassumption |] ] ] ].
      left. do 5 eexists. split; [ eassumption | split; [ eassumption |] ].
      destruct cout1, cout2. split; reflexivity.
    - do 7 eexists. split; [ eassumption | split; [ eassumption | split; [ eassumption | split; [ eassumption |] ] ] ].
      right. split; [ eassumption | reflexivity ].
  Qed.

  Lemma bstep_halt_inv rho x c r (cout : nat * nat) :
    @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rho (Ehalt x) c r cout ->
    (c = 0 /\ r = OOT /\ cout = (0, 0)) \/
    (exists v, rho ! x = Some v /\ c = 1 /\ r = Res v /\ cout = (1, 0)).
  Proof.
    intros H. inv H.
    - left. unfold_all. simpl in *. split; [ lia | split; reflexivity ].
    - inv H0. right. eexists. split; [ eassumption |]. unfold_all. simpl. auto.
  Qed.

End Cut.


(** * [tail_calls]: syntactic facts *)

Lemma tail_calls_names B :
  name_in_fundefs (tail_calls_fds B) <--> name_in_fundefs B.
Proof. induction B; simpl; [ rewrite IHB |]; reflexivity. Qed.

Lemma tail_calls_find_def f B t xs e :
  find_def f B = Some (t, xs, e) ->
  find_def f (tail_calls_fds B) = Some (t, xs, tail_calls e).
Proof.
  induction B; simpl; intros H; [| discriminate ].
  destruct (M.elt_eq f v); [ inv H; reflexivity | eauto ].
Qed.

Lemma tail_calls_Eletapp x f ft ys e :
  (e = Ehalt x /\ tail_calls (Eletapp x f ft ys e) = Eapp f ft ys) \/
  tail_calls (Eletapp x f ft ys e) = Eletapp x f ft ys (tail_calls e).
Proof.
  destruct e; simpl; auto.
  destruct (Pos.eqb_spec x v); subst; auto.
Qed.

Lemma tail_calls_vars :
  (forall e, occurs_free (tail_calls e) \subset occurs_free e /\
        bound_var (tail_calls e) \subset bound_var e) /\
  (forall B, occurs_free_fundefs (tail_calls_fds B) \subset occurs_free_fundefs B /\
        bound_var_fundefs (tail_calls_fds B) \subset bound_var_fundefs B).
Proof.
  exp_defs_induction IHe IHl IHB;
    try (destruct IHe as [IHf IHb]); try (destruct IHB as [IHBf IHBb]).
  - simpl. repeat normalize_occurs_free. repeat normalize_bound_var. split; sets.
  - simpl. split; sets.
  - destruct IHl as [IHlf IHlb]. simpl in *.
    repeat normalize_occurs_free. repeat normalize_bound_var. split; sets.
  - simpl. repeat normalize_occurs_free. repeat normalize_bound_var. split; sets.
  - destruct (tail_calls_Eletapp x f ft ys e) as [[-> ->] | ->].
    + repeat normalize_occurs_free. repeat normalize_bound_var. split; [| now sets ].
      rewrite Setminus_Same_set_Empty_set. now sets.
    + repeat normalize_occurs_free. repeat normalize_bound_var. split; sets.
  - simpl. repeat normalize_occurs_free. repeat normalize_bound_var. rewrite !tail_calls_names. split; sets.
  - simpl. split; sets.
  - simpl. repeat normalize_occurs_free. repeat normalize_bound_var. split; sets.
  - simpl. repeat normalize_occurs_free. repeat normalize_bound_var. split; sets.
  - simpl. split; sets.
  - simpl. repeat normalize_occurs_free. repeat normalize_bound_var. rewrite !tail_calls_names. split; sets.
  - simpl. split; sets.
Qed.

Lemma tail_calls_bv e : bound_var (tail_calls e) \subset bound_var e.
Proof. apply tail_calls_vars. Qed.

Lemma tail_calls_fv e : occurs_free (tail_calls e) \subset occurs_free e.
Proof. apply tail_calls_vars. Qed.

Lemma tail_calls_bv_fds B : bound_var_fundefs (tail_calls_fds B) \subset bound_var_fundefs B.
Proof. apply tail_calls_vars. Qed.

Lemma tail_calls_unique_bindings :
  (forall e, unique_bindings e -> unique_bindings (tail_calls e)) /\
  (forall B, unique_bindings_fundefs B -> unique_bindings_fundefs (tail_calls_fds B)).
Proof.
  exp_defs_induction IHe IHl IHB; intros Hun; inv Hun.
  - simpl. constructor; eauto. intros Hc. eapply tail_calls_bv in Hc. eauto.
  - constructor.
  - match goal with H : unique_bindings (Ecase _ _) |- _ => specialize (IHl H) end.
    simpl in *. constructor; eauto.
    eapply Disjoint_Included; [ | | eassumption ].
    + eapply (tail_calls_bv (Ecase _ _)).
    + eapply tail_calls_bv.
  - simpl. constructor; eauto. intros Hc. eapply tail_calls_bv in Hc. eauto.
  - destruct (tail_calls_Eletapp x f ft ys e) as [[-> ->] | ->].
    + constructor.
    + constructor; eauto. intros Hc. eapply tail_calls_bv in Hc. eauto.
  - simpl. constructor; eauto.
    eapply Disjoint_Included; [ | | eassumption ].
    + eapply tail_calls_bv_fds.
    + eapply tail_calls_bv.
  - constructor.
  - simpl. constructor; eauto. intros Hc. eapply tail_calls_bv in Hc. eauto.
  - simpl. constructor; eauto. intros Hc. eapply tail_calls_bv in Hc. eauto.
  - constructor.
  - simpl. constructor.
    + intros Hc. eapply tail_calls_bv in Hc. eauto.
    + intros Hc. eapply tail_calls_bv_fds in Hc. eauto.
    + eapply Disjoint_Included_l; [ eapply tail_calls_bv | eassumption ].
    + eapply Disjoint_Included_l; [ eapply tail_calls_bv_fds | eassumption ].
    + eapply Disjoint_Included; [ eapply tail_calls_bv_fds | eapply tail_calls_bv | eassumption ].
    + eassumption.
    + eassumption.
    + eauto.
    + eauto.
  - constructor.
Qed.


(** * Closures of related blocks of functions *)

Section FunVals.

  Context (cenv : ctor_env) (PG : @PostGT nat (nat * nat)).

  (* Closures of two blocks with the same names, parameters and tags are related,
     when their bodies are related and the free variables of the first block hold
     related values *)
  Lemma preord_val_fundefs (R : exp -> exp -> Prop) k B1 B2 rho1 rho2 :
    (forall f t xs e1, find_def f B1 = Some (t, xs, e1) ->
                  exists e2, find_def f B2 = Some (t, xs, e2) /\ R e1 e2) ->
    (forall x, name_in_fundefs B1 x <-> name_in_fundefs B2 x) ->
    (forall m e1 e2 rho1' rho2', m < k -> R e1 e2 ->
       preord_env_P cenv PG (occurs_free e1) m rho1' rho2' ->
       preord_exp cenv PG PG m (e1, rho1') (e2, rho2')) ->
    preord_env_P cenv PG (occurs_free_fundefs B1) k rho1 rho2 ->
    forall f, preord_val cenv PG k (Vfun rho1 B1 f) (Vfun rho2 B2 f).
  Proof.
    intros Hfd Hnames. induction k as [k IHk] using lt_wf_rec1.
    intros Hexp Henv f. rewrite preord_val_eq.
    intros vs1 vs2 j t xs e1 rho1' Hlen Hf1 Hset1.
    edestruct Hfd as [e2 [Hf2 HR]]; [ eassumption |].
    edestruct (@set_lists_length val) with (rho' := def_funs B2 B2 rho2 rho2) as [rho2' Hset2];
      [ eassumption | symmetry; eassumption |].
    exists xs, e2, rho2'. split; [ eassumption | split; [ now eauto |] ].
    intros Hlt Hall. eapply Hexp; [ eassumption | eassumption |].
    eapply preord_env_P_set_lists_l with (P1 := name_in_fundefs B1 :|: occurs_free_fundefs B1);
      [| | eassumption | symmetry; eassumption | eassumption ].
    - intros x Hx v Hget.
      destruct (Decidable_name_in_fundefs B1) as [Hdec]. destruct (Hdec x) as [Hn | Hn].
      + rewrite def_funs_eq in Hget; [| eassumption ]. inv Hget.
        eexists. rewrite def_funs_eq; [| now apply Hnames ]. split; [ reflexivity |].
        eapply IHk; [ eassumption | | ].
        * intros. eapply Hexp; eauto. lia.
        * eapply preord_env_P_monotonic; [| eassumption ]. lia.
      + inv Hx; [ contradiction |].
        rewrite def_funs_neq in Hget; [| eassumption ].
        edestruct Henv as [v2 [Hget2 Hv]]; [ eassumption | eassumption |].
        eexists. rewrite def_funs_neq; [| rewrite <- Hnames; eassumption ].
        split; [ eassumption |]. eapply preord_val_monotonic; [ eassumption | lia ].
    - intros x Hnin Hfv. eapply find_def_correct in Hf1.
      eapply occurs_free_in_fun in Hfv; [| eassumption ].
      inv Hfv; [ contradiction | eassumption ].
  Qed.

  Lemma preord_env_P_def_funs_rel (R : exp -> exp -> Prop) k B1 B2 e rho1 rho2 :
    (forall f t xs e1, find_def f B1 = Some (t, xs, e1) ->
                  exists e2, find_def f B2 = Some (t, xs, e2) /\ R e1 e2) ->
    (forall x, name_in_fundefs B1 x <-> name_in_fundefs B2 x) ->
    (forall m e1 e2 rho1' rho2', m < k -> R e1 e2 ->
       preord_env_P cenv PG (occurs_free e1) m rho1' rho2' ->
       preord_exp cenv PG PG m (e1, rho1') (e2, rho2')) ->
    preord_env_P cenv PG (occurs_free (Efun B1 e)) k rho1 rho2 ->
    preord_env_P cenv PG (occurs_free e) k (def_funs B1 B1 rho1 rho1) (def_funs B2 B2 rho2 rho2).
  Proof.
    intros Hfd Hnames Hexp Henv x Hx v Hget.
    destruct (Decidable_name_in_fundefs B1) as [Hdec]. destruct (Hdec x) as [Hn | Hn].
    - rewrite def_funs_eq in Hget; [| eassumption ]. inv Hget.
      eexists. rewrite def_funs_eq; [| now apply Hnames ]. split; [ reflexivity |].
      eapply preord_val_fundefs; [ eassumption | eassumption | eassumption |].
      eapply preord_env_P_antimon; [ eassumption |]. intros z Hz. now eapply Free_Efun2.
    - rewrite def_funs_neq in Hget; [| eassumption ].
      edestruct Henv as [v2 [Hget2 Hv]]; [ now eapply Free_Efun1 | eassumption |].
      eexists. rewrite def_funs_neq; [| rewrite <- Hnames; eassumption ]. eauto.
  Qed.

End FunVals.


(** * [tail_calls]: semantic correctness *)

Ltac ib_lia := unfold inline_bound in *; unfold_all; simpl in *; destructAll; lia.

Section TailCalls.

  Context (cenv : ctor_env).

  (* [Eletapp y f t ys (Ehalt y)] makes one step more than [Eapp f t ys] *)
  Lemma preord_exp_tail_call k L G rho1 rho2 y f t ys :
    1 <= L ->
    preord_var_env cenv (inline_bound G G) k rho1 rho2 f f ->
    Forall2 (preord_var_env cenv (inline_bound G G) k rho1 rho2) ys ys ->
    preord_exp cenv (inline_bound L G) (inline_bound G G) k
               (Eletapp y f t ys (Ehalt y), rho1) (Eapp f t ys, rho2).
  Proof.
    intros HL Hf Hys v1 cin cout Hleq Hstep. inv Hstep.
    - (* out of fuel at the call *)
      exists OOT, cin, <0>. split; [ econstructor 1; unfold_all; simpl in *; lia |].
      split; [ ib_lia | exact I ].
    - assert (Hleq' : cin0 + 1 <= k) by (unfold_all; simpl in *; lia). clear Hleq.
      inv H.
      + (* the call returns *)
        match goal with
        | [ Hb : bstep_fuel _ _ _ cin1 (Res _) _, Hk : bstep_fuel _ (M.set _ _ _) (Ehalt _) _ _ _ |- _ ] =>
          rename Hb into Hbody1; rename Hk into Hcont
        end.
        edestruct Hf as [w [Hget2 Hw]]; [ eassumption |].
        rewrite preord_val_eq in Hw. destruct w; try (simpl in Hw; contradiction).
        edestruct preord_var_env_get_list as [vs2 [Hgetl2 Hvs]]; [ eassumption | eassumption |].
        edestruct (Hw vs vs2 (k - 1)) as [xs2 [e2 [rhoc2' [Hf2 [Hset2 Hbody]]]]];
          [ eapply Forall2_length; eassumption | eassumption | eauto |].
        assert (Hc1 : cin1 + cin2 + 1 <= k) by (unfold_all; simpl in *; lia).
        edestruct Hbody with (cin := cin1) as [r2 [c2b [cout2b [Hb2 [Hpost Hres]]]]];
          [ lia | | | exact Hbody1 |].
        { eapply Forall2_monotonic; [| eassumption ]. intros. eapply preord_val_monotonic; [ eassumption | lia ]. }
        { unfold_all; simpl; lia. }
        destruct r2 as [| w2]; [ contradiction |]. simpl in Hres.
        inv Hcont.
        * (* out of fuel at the [Ehalt] *)
          edestruct bstep_cut_last as [c2' [Hc2 [Hle Hcut]]]; [ exact Hb2 | reflexivity |]. subst.
          exists OOT, (c2' + 1), ((fst cout2b - 1, snd cout2b) <+> (0, 1)). split.
          { eapply bstep_fuel_run_eq; [ econstructor; eauto; rewrite <- Hset2; reflexivity
                                      | unfold_all; simpl; lia | reflexivity ]. }
          split; [| exact I ].
          destruct cout1 as [t1 a1]; destruct cout2b as [t2 a2].
          unfold inline_bound in *. unfold_all. simpl in *. lia.
        * (* the result is returned *)
          inv H. match goal with Hg : (M.set _ _ _) ! _ = Some _ |- _ => rewrite M.gss in Hg; inv Hg end.
          exists (Res w2), (c2b + 1), (cout2b <+> (0, 1)). split.
          { eapply bstep_fuel_run_eq; [ econstructor; eauto; rewrite <- Hset2; reflexivity
                                      | unfold_all; simpl; lia | reflexivity ]. }
          split.
          -- destruct cout1 as [t1 a1]; destruct cout2b as [t2 a2].
             unfold inline_bound in *. unfold_all. simpl in *. lia.
          -- simpl. eapply preord_val_monotonic; [ eassumption | unfold_all; simpl; lia ].
      + (* the call runs out of fuel *)
        match goal with
        | [ Hb : bstep_fuel _ _ _ _ OOT _ |- _ ] => rename Hb into Hbody1
        end.
        edestruct Hf as [w [Hget2 Hw]]; [ eassumption |].
        rewrite preord_val_eq in Hw. destruct w; try (simpl in Hw; contradiction).
        edestruct preord_var_env_get_list as [vs2 [Hgetl2 Hvs]]; [ eassumption | eassumption |].
        edestruct (Hw vs vs2 (k - 1)) as [xs2 [e2 [rhoc2' [Hf2 [Hset2 Hbody]]]]];
          [ eapply Forall2_length; eassumption | eassumption | eauto |].
        edestruct Hbody with (cin := cin0) as [r2 [c2b [cout2b [Hb2 [Hpost Hres]]]]];
          [ lia | | | exact Hbody1 |].
        { eapply Forall2_monotonic; [| eassumption ]. intros. eapply preord_val_monotonic; [ eassumption | lia ]. }
        { unfold_all; simpl; lia. }
        destruct r2 as [| w2]; [| contradiction ].
        exists OOT, (c2b + 1), (cout2b <+> (0, 1)). split.
        { eapply bstep_fuel_run_eq; [ econstructor; eauto; rewrite <- Hset2; reflexivity
                                    | unfold_all; simpl; lia | reflexivity ]. }
        split; [| exact I ].
        destruct cout0 as [t1 a1]; destruct cout2b as [t2 a2].
        unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

End TailCalls.

Section TailCallsMain.

  Context (cenv : ctor_env).

  Local Notation P := (inline_bound 1 1).

  Lemma Forall2_fst_map (f : exp -> exp) (l : list (ctor_tag * exp)) :
    Forall2 (fun p p' => fst p = fst p') l (map (fun b => (fst b, f (snd b))) l).
  Proof. induction l; simpl; constructor; auto. Qed.

  Lemma tail_calls_correct_exp k :
    forall e rho1 rho2,
      preord_env_P cenv P (occurs_free e) k rho1 rho2 ->
      preord_exp cenv P P k (e, rho1) (tail_calls e, rho2).
  Proof.
    induction k as [k IHk] using lt_wf_rec1. intros e. revert k IHk.
    induction e using exp_ind'; intros k IHk rho1 rho2 Henv;
      assert (Hprops := inline_bound_compat cenv 1 1 (le_n 1)); destruct Hprops.
    - (* Econstr *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_constr_compat; [ now eauto | now eauto | | ].
      + eapply Forall2_same. intros x Hin. eapply Henv. now constructor.
      + intros m vs1 vs2 Hlt Hall. eapply IHe; [ intros; eapply IHk; eauto; lia |].
        eapply preord_env_P_extend.
        * eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. sets.
        * rewrite preord_val_eq. split; [ reflexivity | eassumption ].
    - (* Ecase [] *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_case_nil_compat. now eauto.
    - (* Ecase *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_case_cons_compat; [ now eauto | now eauto | now eauto | | | | ].
      + eapply Forall2_fst_map.
      + eapply Henv. now constructor.
      + intros m Hlt. eapply IHe; [ intros; eapply IHk; eauto; lia |].
        eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
        normalize_occurs_free. sets.
      + eapply (IHe0 k IHk rho1 rho2).
        eapply preord_env_P_antimon; [ eassumption |]. normalize_occurs_free. sets.
    - (* Eproj *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_proj_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + intros m v1 v2 Hlt Hval. eapply IHe; [ intros; eapply IHk; eauto; lia |].
        eapply preord_env_P_extend; [| eassumption ].
        eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
        normalize_occurs_free. sets.
    - (* Eletapp *)
      destruct (tail_calls_Eletapp x f ft ys e) as [[-> ->] | ->].
      + eapply preord_exp_tail_call; [ lia | |].
        * eapply Henv. constructor. now left.
        * eapply Forall2_same. intros z Hin. eapply Henv. constructor. now right.
      + eapply preord_exp_letapp_compat; [ now eauto | now eauto | now eauto | | | ].
        * eapply Henv. constructor. now left.
        * eapply Forall2_same. intros z Hin. eapply Henv. constructor. now right.
        * intros m v1 v2 Hlt Hval. eapply IHe; [ intros; eapply IHk; eauto; lia |].
          eapply preord_env_P_extend; [| eassumption ].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. sets.
    - (* Efun *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_fun_compat; [ now eauto | now eauto | ].
      eapply IHe; [ intros; eapply IHk; eauto; lia |].
      eapply preord_env_P_def_funs_rel with (R := fun e1 e2 => e2 = tail_calls e1).
      + intros. eexists. split; [ eapply tail_calls_find_def; eassumption | reflexivity ].
      + intros z. split; intros Hz;
          [ eapply (proj2 (tail_calls_names _)) | eapply (proj1 (tail_calls_names _)) ]; eassumption.
      + intros m e1 e2 rho1' rho2' Hlt -> Henv'. eapply IHk; [ lia | eassumption ].
      + eapply preord_env_P_monotonic; [| eassumption ]. lia.
    - (* Eapp *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_app_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + eapply Forall2_same. intros z Hin. eapply Henv. now constructor.
    - (* Eprim_val *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_prim_val_compat; [ now eauto | now eauto | ].
      intros m Hlt. eapply IHe; [ intros; eapply IHk; eauto; lia |].
      eapply preord_env_P_extend; [| rewrite preord_val_eq; reflexivity ].
      eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
      normalize_occurs_free. sets.
    - (* Eprim *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_prim_compat; [ now eauto | ].
      eapply Forall2_same. intros z Hin. eapply Henv. now constructor.
    - (* Ehalt *)
      cbn [tail_calls tail_calls_fds map fst snd]. eapply preord_exp_halt_compat; [ now eauto | now eauto | ].
      eapply Henv. now constructor.
  Qed.

End TailCallsMain.

Theorem tail_calls_correct_top cenv e :
  well_scoped e ->
  well_scoped (tail_calls e) /\
  occurs_free (tail_calls e) \subset occurs_free e /\
  bound_var (tail_calls e) \subset bound_var e /\
  (forall k rho1 rho2,
      preord_env_P cenv (inline_bound 1 1) (occurs_free e) k rho1 rho2 ->
      preord_exp cenv (inline_bound 1 1) (inline_bound 1 1) k (e, rho1) (tail_calls e, rho2)).
Proof.
  intros [Hun Hdis].
  split; [ split |].
  - now apply tail_calls_unique_bindings.
  - eapply Disjoint_Included; [ eapply tail_calls_fv | eapply tail_calls_bv | eassumption ].
  - split; [ apply tail_calls_fv | split; [ apply tail_calls_bv |] ].
    intros. now apply tail_calls_correct_exp.
Qed.


(** * [inline_case]: the pass without the state *)

(* [replace_call] *)
Fixpoint rc (f s : var) (brs : list (ctor_tag * exp)) (e : exp) {struct e} : option exp :=
  match e with
  | Econstr x c ys k => option_map (Econstr x c ys) (rc f s brs k)
  | Eproj x c n y k => option_map (Eproj x c n y) (rc f s brs k)
  | Eprim_val x p k => option_map (Eprim_val x p) (rc f s brs k)
  | Eprim x p ys k => option_map (Eprim x p ys) (rc f s brs k)
  | Efun fds k => option_map (Efun fds) (rc f s brs k)
  | Eletapp r g gt ys k =>
    if Pos.eqb g f then
      match ys with
      | [x] =>
        match k with
        | Ehalt r' =>
          if Pos.eqb r r' then
            Some (Ecase x (List.map (fun b => (fst b, rename_exp (M.set s x (M.empty var)) (snd b))) brs))
          else None
        | _ => None
        end
      | _ => None
      end
    else option_map (Eletapp r g gt ys) (rc f s brs k)
  | Ecase _ _ | Eapp _ _ _ | Ehalt _ => None
  end.

(* [inline_case] *)
Fixpoint ic (e : exp) : exp :=
  match e with
  | Econstr x c ys k => Econstr x c ys (ic k)
  | Ecase x bs => Ecase x (List.map (fun b => (fst b, ic (snd b))) bs)
  | Eproj x c n y k => Eproj x c n y (ic k)
  | Eletapp x f ft ys k => Eletapp x f ft ys (ic k)
  | Efun fds k =>
    let fds' := ic_fds fds in
    let k' := ic k in
    match fds' with
    | Fcons f t [s] (Ecase s' brs) Fnil =>
      if Pos.eqb s s' && Nat.eqb (occ f (Ecase s' brs)) 0 && Nat.eqb (occ f k') 1 then
        match rc f s brs k' with
        | Some e' => e'
        | None => Efun fds' k'
        end
      else Efun fds' k'
    | _ => Efun fds' k'
    end
  | Eapp f ft ys => Eapp f ft ys
  | Eprim_val x p k => Eprim_val x p (ic k)
  | Eprim x p ys k => Eprim x p ys (ic k)
  | Ehalt x => Ehalt x
  end
with ic_fds (fds : fundefs) : fundefs :=
  match fds with
  | Fcons f t xs e fds' => Fcons f t xs (ic e) (ic_fds fds')
  | Fnil => Fnil
  end.

Lemma replace_call_rc f s t brs e cd :
  replace_call f s t brs e cd = (rc f s brs e, cd).
Proof.
  revert cd. induction e using exp_ind'; intros cd; simpl; unfold bind, ret;
    try (rewrite IHe; reflexivity); try reflexivity.
  destruct (Pos.eqb f0 f); [| rewrite IHe; reflexivity ].
  destruct ys as [| y [| ? ?]]; try reflexivity.
  destruct e; try reflexivity. destruct (Pos.eqb x v); reflexivity.
Qed.

Lemma inline_case_ic :
  (forall e cd, inline_case e cd = (ic e, cd)) /\
  (forall B cd, inline_case_fds B cd = (ic_fds B, cd)).
Proof.
  exp_defs_induction IHe IHl IHB; intros cd; simpl; unfold bind, ret in *;
    try (rewrite IHe; reflexivity); try reflexivity.
  - specialize (IHl cd). simpl in IHl. unfold bind, ret in IHl. rewrite IHe.
    match type of IHl with (let (_, _) := ?X in _) = _ => destruct X eqn:Hgo end.
    inv IHl. reflexivity.
  - rewrite IHB, IHe.
    destruct (ic_fds f2) as [f t xs body fds'' |]; [| reflexivity ].
    destruct xs as [| s [| ? ?]]; try reflexivity.
    destruct body; try reflexivity.
    destruct fds''; try reflexivity.
    match goal with |- (if ?b then _ else _) _ = _ => destruct b end; [| reflexivity ].
    rewrite replace_call_rc. destruct (rc f s l (ic e)); reflexivity.
  - rewrite IHe, IHB. reflexivity.
Qed.


(** * [inline_case]: syntactic facts *)

Lemma occ_list_zero y ys : occ_list y ys = 0 -> ~ List.In y ys.
Proof.
  unfold occ_list. induction ys as [| z ys IH]; simpl; [ now intros _ [] |].
  destruct (Pos.eqb_spec y z); simpl; [ lia |].
  intros H [-> | Hin]; [ congruence | eapply IH; eassumption ].
Qed.

Lemma occ_list_app y l1 l2 : occ_list y (l1 ++ l2) = occ_list y l1 + occ_list y l2.
Proof. unfold occ_list. now rewrite filter_app, length_app. Qed.

Lemma occ_list_cons y z l : occ_list y (z :: l) = occ_list y [z] + occ_list y l.
Proof. unfold occ_list. simpl. destruct (Pos.eqb y z); reflexivity. Qed.

Lemma occ_list_self y : occ_list y [y] = 1.
Proof. unfold occ_list. simpl. now rewrite Pos.eqb_refl. Qed.

Lemma occ_list_In y l : List.In y l -> 1 <= occ_list y l.
Proof.
  intros Hin. destruct (occ_list y l) eqn:Heq; [| lia ].
  exfalso. eapply occ_list_zero; eassumption.
Qed.

Lemma occ_Ecase_cons y x c e l :
  occ y (Ecase x ((c, e) :: l)) = occ y e + occ y (Ecase x l).
Proof. simpl. lia. Qed.

(* A variable that is not used is not free *)
Lemma occ_zero_not_free :
  (forall e y, occ y e = 0 -> ~ occurs_free e y) /\
  (forall B y, occ_fds y B = 0 -> ~ occurs_free_fundefs B y).
Proof.
  exp_defs_induction IHe IHl IHB; intros y Hocc Hfree.
  - simpl in Hocc. inv Hfree.
    + eapply occ_list_zero; [| eassumption ]. lia.
    + eapply IHe; [| eassumption ]. lia.
  - inv Hfree. simpl in Hocc. rewrite occ_list_self in Hocc. lia.
  - rewrite occ_Ecase_cons in Hocc. inv Hfree.
    + eapply IHl; [| now constructor ]. lia.
    + eapply IHe; [| eassumption ]. lia.
    + eapply IHl; [| eassumption ]. lia.
  - simpl in Hocc. inv Hfree.
    + rewrite occ_list_self in Hocc. lia.
    + eapply IHe; [| eassumption ]. lia.
  - simpl in Hocc. rewrite occ_list_cons in Hocc. inv Hfree.
    + match goal with H : List.In _ (_ :: _) |- _ => destruct H as [-> | Hin] end.
      * rewrite occ_list_self in Hocc. lia.
      * eapply occ_list_zero; [| eassumption ]. lia.
    + eapply IHe; [| eassumption ]. lia.
  - simpl in Hocc. inv Hfree.
    + eapply IHe; [| eassumption ]. lia.
    + eapply IHB; [| eassumption ]. lia.
  - simpl in Hocc. rewrite occ_list_cons in Hocc. inv Hfree.
    + rewrite occ_list_self in Hocc. lia.
    + eapply occ_list_zero; [| eassumption ]. lia.
  - simpl in Hocc. inv Hfree. eapply IHe; [| eassumption ]. lia.
  - simpl in Hocc. inv Hfree.
    + eapply occ_list_zero; [| eassumption ]. lia.
    + eapply IHe; [| eassumption ]. lia.
  - simpl in Hocc. inv Hfree. rewrite occ_list_self in Hocc. lia.
  - simpl in Hocc. inv Hfree.
    + eapply IHe; [| eassumption ]. lia.
    + eapply IHB; [| eassumption ]. lia.
  - inv Hfree.
Qed.

Lemma occ_not_free e y : occ y e = 0 -> ~ occurs_free e y.
Proof. apply occ_zero_not_free. Qed.

Lemma occ_list_map_rn y σ l :
  (forall z, rn σ z = y -> occ_list z l = 0) ->
  occ_list y (List.map (rn σ) l) = 0.
Proof.
  unfold occ_list. induction l as [| z l IH]; intros H; simpl; [ reflexivity |].
  destruct (Pos.eqb_spec y (rn σ z)).
  - specialize (H z (eq_sym e)). simpl in H. rewrite Pos.eqb_refl in H. simpl in H. lia.
  - simpl. eapply IH. intros w Hw. specialize (H w Hw). simpl in H.
    destruct (Pos.eqb w z); simpl in H; lia.
Qed.

(* No use of [y] after renaming, if no variable that is renamed to [y] is used *)
Lemma occ_rename_exp y σ :
  (forall e, (forall z, rn σ z = y -> occ z e = 0) -> occ y (rename_exp σ e) = 0) /\
  (forall B, (forall z, rn σ z = y -> occ_fds z B = 0) -> occ_fds y (rename_fds σ B) = 0).
Proof.
  assert (Hl : forall l, (forall z, rn σ z = y -> occ_list z l = 0) -> occ_list y (List.map (rn σ) l) = 0)
    by (intros; now apply occ_list_map_rn).
  assert (Hl1 : forall v, (forall z, rn σ z = y -> occ_list z [v] = 0) -> occ_list y [rn σ v] = 0)
    by (intros v; apply (Hl [v])).
  exp_defs_induction IHe IHl IHB; intros H;
    try (match goal with |- occ _ (rename_exp _ (Ecase _ (_ :: _))) = _ => fail 1 | _ => idtac end;
         cbn [rename_exp rename_fds occ occ_fds] in * ).
  - rewrite (Hl l), IHe; [ reflexivity | |]; intros z Hz; specialize (H z Hz); lia.
  - simpl. rewrite (Hl1 v); [ reflexivity |]. intros z Hz; specialize (H z Hz); simpl in H; lia.
  - change (rename_exp σ (Ecase v ((c, e) :: l))) with
        (Ecase (rn σ v) ((c, rename_exp σ e) :: List.map (fun b => (fst b, rename_exp σ (snd b))) l)).
    rewrite occ_Ecase_cons.
    change (occ y (Ecase (rn σ v) (List.map (fun b => (fst b, rename_exp σ (snd b))) l)))
      with (occ y (rename_exp σ (Ecase v l))).
    rewrite IHe, IHl; [ reflexivity | |]; intros z Hz; specialize (H z Hz); rewrite occ_Ecase_cons in H; lia.
  - rewrite (Hl1 v0), IHe; [ reflexivity | |]; intros z Hz; specialize (H z Hz); simpl in H; lia.
  - change (rn σ f :: List.map (rn σ) ys) with (List.map (rn σ) (f :: ys)).
    rewrite (Hl (f :: ys)), IHe; [ reflexivity | |]; intros z Hz; specialize (H z Hz); lia.
  - rewrite IHe, IHB; [ reflexivity | |]; intros z Hz; specialize (H z Hz); lia.
  - change (rn σ v :: List.map (rn σ) l) with (List.map (rn σ) (v :: l)).
    rewrite (Hl (v :: l)); [ reflexivity |]. intros z Hz; specialize (H z Hz); lia.
  - eapply IHe. intros z Hz; specialize (H z Hz); lia.
  - rewrite (Hl l), IHe; [ reflexivity | |]; intros z Hz; specialize (H z Hz); lia.
  - rewrite (Hl1 v); [ reflexivity |]. intros z Hz; specialize (H z Hz); simpl in H; lia.
  - rewrite IHe, IHB; [ reflexivity | |]; intros z Hz; specialize (H z Hz); lia.
  - reflexivity.
Qed.

(** Free variables of renamed terms *)

Lemma rename_exp_fv σ e :
  Disjoint _ (Dom_map σ) (bound_var e) ->
  occurs_free (rename_exp σ e) \subset image (rn σ) (occurs_free e).
Proof.
  intros Hdis. rewrite merge_dup_funs_correct.rename_exp_ns.
  rewrite <- (proj1 (Disjoint_dom_rename_all_eq σ)); [| eassumption ].
  eapply rename_all_occurs_free.
Qed.

Lemma image_rn_single s x S :
  image (rn (M.set s x (M.empty var))) S \subset [set x] :|: (S \\ [set s]).
Proof.
  intros z [y [Hy Heq]]. subst. unfold rn. destruct (Pos.eq_dec y s) as [-> | Hneq].
  - rewrite M.gss. now left.
  - rewrite M.gso, M.gempty by assumption. right. constructor; [ assumption |].
    intros Hc; inv Hc; congruence.
Qed.

Lemma Dom_map_single s x : Dom_map (M.set s x (M.empty var)) <--> [set s].
Proof.
  split; intros z Hz.
  - destruct Hz as [y Hy]. destruct (Pos.eq_dec z s) as [-> | Hneq]; [ reflexivity |].
    rewrite M.gso, M.gempty in Hy by assumption. discriminate.
  - inv Hz. eexists. apply M.gss.
Qed.


(** * The call replaced by [replace_call] *)

Section ReplaceCall.

  Context (f s : var) (brs : list (ctor_tag * exp)).

  Lemma rc_call_rename x :
    Ecase x (List.map (fun b => (fst b, rename_exp (M.set s x (M.empty var)) (snd b))) brs) =
    rename_exp (M.set s x (M.empty var)) (Ecase s brs).
  Proof. simpl. unfold rn. now rewrite M.gss. Qed.

  Lemma rc_bv k e' :
    rc f s brs k = Some e' ->
    bound_var e' \subset bound_var k :|: bound_var (Ecase s brs).
  Proof.
    revert e'. induction k using exp_ind'; intros e' Hrc; simpl in Hrc; try discriminate;
      try (destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]; inv Hrc;
           specialize (IHk _ eq_refl); repeat normalize_bound_var;
           eapply Union_Included; [ eapply Included_trans; [ eassumption | ] |]; now sets).
    - destruct (Pos.eqb_spec f0 f).
      + destruct ys as [| y [|]]; try discriminate. destruct k; try discriminate.
        destruct (Pos.eqb_spec x v); try discriminate. inv Hrc.
        rewrite rc_call_rename, bound_var_rename_exp. now sets.
      + destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
        specialize (IHk _ eq_refl). repeat normalize_bound_var.
        eapply Union_Included; [ eapply Included_trans; [ eassumption | ] |]; now sets.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
      specialize (IHk _ eq_refl). repeat normalize_bound_var.
      eapply Union_Included; [| eapply Included_trans; [ eassumption | ] ]; now sets.
  Qed.

  Lemma rc_fv k e' :
    rc f s brs k = Some e' ->
    ~ bound_var (Ecase s brs) s ->
    forall z, occurs_free e' z -> occurs_free k z \/ (occurs_free (Ecase s brs) z /\ z <> s).
  Proof.
    intros Hrc Hs. revert e' Hrc. induction k using exp_ind'; intros e' Hrc z Hz; simpl in Hrc;
      try discriminate.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
      inv Hz; [ left; now constructor |].
      edestruct IHk as [Hz' | Hz']; [ reflexivity | eassumption | left; now constructor | now right ].
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
      inv Hz; [ left; now constructor |].
      edestruct IHk as [Hz' | Hz']; [ reflexivity | eassumption | left; now constructor | now right ].
    - destruct (Pos.eqb_spec f0 f).
      + destruct ys as [| y [|]]; try discriminate. destruct k; try discriminate.
        destruct (Pos.eqb_spec x v); try discriminate. inv Hrc.
        rewrite rc_call_rename in Hz. eapply rename_exp_fv in Hz.
        * eapply image_rn_single in Hz. inv Hz.
          -- inv H. left. constructor. now right; left.
          -- inv H. right. split; [ assumption |]. intros Hc; apply H1; now subst.
        * rewrite Dom_map_single. eapply Disjoint_Singleton_l. eassumption.
      + destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
        inv Hz; [ left; now constructor |].
        edestruct IHk as [Hz' | Hz']; [ reflexivity | eassumption | left; now constructor | now right ].
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
      inv Hz.
      + edestruct IHk as [Hz' | Hz']; [ reflexivity | eassumption | left; now constructor | now right ].
      + left. now eapply Free_Efun2.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
      inv Hz. edestruct IHk as [Hz' | Hz']; [ reflexivity | eassumption | left; now constructor | now right ].
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
      inv Hz; [ left; now constructor |].
      edestruct IHk as [Hz' | Hz']; [ reflexivity | eassumption | left; now constructor | now right ].
  Qed.

  (* The call to [f] is the only use of [f] that is removed *)
  Lemma rc_occ_pos k e' :
    rc f s brs k = Some e' -> 1 <= occ f k.
  Proof.
    revert e'. induction k using exp_ind'; intros e' Hrc; simpl in Hrc; try discriminate;
      try (destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ];
           specialize (IHk _ eq_refl); simpl; lia);
      try (destruct (Pos.eqb_spec f0 f); [ subst; simpl; rewrite occ_list_cons, occ_list_self; lia |];
           destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ];
           specialize (IHk _ eq_refl); simpl; lia).
  Qed.

  Lemma rc_occ k e' :
    rc f s brs k = Some e' ->
    occ f k = 1 -> occ f (Ecase s brs) = 0 -> s <> f ->
    occ f e' = 0.
  Proof.
    intros Hrc Hk1 Hb Hsf. revert e' Hrc Hk1.
    induction k using exp_ind'; intros e' Hrc Hk1; simpl in Hrc; try discriminate;
      try (destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]; inv Hrc;
           assert (Hpos := rc_occ_pos _ _ Hk); simpl in *;
           rewrite IHk; [ lia | reflexivity | lia ]).
    - destruct (Pos.eqb_spec f0 f).
      + destruct ys as [| y [|]]; try discriminate. destruct k; try discriminate.
        destruct (Pos.eqb_spec x v); try discriminate. inv Hrc.
        rewrite rc_call_rename. eapply occ_rename_exp.
        intros z Hz. unfold rn in Hz. destruct (Pos.eq_dec z s) as [-> | Hneq].
        * rewrite M.gss in Hz. subst. simpl in Hk1.
          rewrite occ_list_cons, occ_list_self in Hk1. lia.
        * rewrite M.gso, M.gempty in Hz by assumption. subst. assumption.
      + destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
        assert (Hpos := rc_occ_pos _ _ Hk). simpl in *. rewrite occ_list_cons in *.
        rewrite IHk; [ lia | reflexivity | lia ].
  Qed.

  Lemma rc_ub k e' :
    rc f s brs k = Some e' ->
    unique_bindings k -> unique_bindings (Ecase s brs) ->
    Disjoint _ (bound_var k) (bound_var (Ecase s brs)) ->
    unique_bindings e'.
  Proof.
    revert e'. induction k using exp_ind'; intros e' Hrc Hun Hunb Hdis; simpl in Hrc; try discriminate.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc. inv Hun.
      constructor; [| eapply IHk; eauto ].
      + intros Hc. eapply rc_bv in Hc; [| eassumption ]. inv Hc; [ contradiction |].
        eapply Hdis. constructor; [| eassumption ]. now constructor.
      + eapply Disjoint_Included_l; [| eassumption ]. normalize_bound_var. now sets.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc. inv Hun.
      constructor; [| eapply IHk; eauto ].
      + intros Hc. eapply rc_bv in Hc; [| eassumption ]. inv Hc; [ contradiction |].
        eapply Hdis. constructor; [| eassumption ]. now constructor.
      + eapply Disjoint_Included_l; [| eassumption ]. normalize_bound_var. now sets.
    - destruct (Pos.eqb_spec f0 f).
      + destruct ys as [| y [|]]; try discriminate. destruct k; try discriminate.
        destruct (Pos.eqb_spec x v); try discriminate. inv Hrc.
        rewrite rc_call_rename, merge_dup_funs_correct.rename_exp_ns.
        now eapply unique_bindings_rename_all_ns.
      + destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc. inv Hun.
        constructor; [| eapply IHk; eauto ].
        * intros Hc. eapply rc_bv in Hc; [| eassumption ]. inv Hc; [ contradiction |].
          eapply Hdis. constructor; [| eassumption ]. now constructor.
        * eapply Disjoint_Included_l; [| eassumption ]. normalize_bound_var. now sets.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc. inv Hun.
      constructor; [ eapply IHk; eauto | eassumption |].
      + eapply Disjoint_Included_l; [| eassumption ]. normalize_bound_var. now sets.
      + eapply Disjoint_Included_l; [ eapply rc_bv; eassumption |].
        eapply Union_Disjoint_l; [ now sets |].
        eapply Disjoint_Included_r; [| eapply Disjoint_sym; eassumption ]. normalize_bound_var. now sets.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc. inv Hun.
      constructor; [| eapply IHk; eauto ].
      + intros Hc. eapply rc_bv in Hc; [| eassumption ]. inv Hc; [ contradiction |].
        eapply Hdis. constructor; [| eassumption ]. now constructor.
      + eapply Disjoint_Included_l; [| eassumption ]. normalize_bound_var. now sets.
    - destruct (rc f s brs k) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc. inv Hun.
      constructor; [| eapply IHk; eauto ].
      + intros Hc. eapply rc_bv in Hc; [| eassumption ]. inv Hc; [ contradiction |].
        eapply Hdis. constructor; [| eassumption ]. now constructor.
      + eapply Disjoint_Included_l; [| eassumption ]. normalize_bound_var. now sets.
  Qed.

End ReplaceCall.


(** * The stateless pass: bound and free variables *)

Lemma ic_names B : name_in_fundefs (ic_fds B) <--> name_in_fundefs B.
Proof. induction B; simpl; [ rewrite IHB |]; reflexivity. Qed.

Lemma ic_find_def f B t xs e :
  find_def f B = Some (t, xs, e) ->
  find_def f (ic_fds B) = Some (t, xs, ic e).
Proof.
  induction B; simpl; intros H; [| discriminate ].
  destruct (M.elt_eq f v); [ inv H; reflexivity | eauto ].
Qed.

(* The shape of [ic (Efun B k)] *)
Lemma ic_Efun B k :
  (exists f t s body brs e',
      B = Fcons f t [s] body Fnil /\ ic body = Ecase s brs /\
      occ f (Ecase s brs) = 0 /\ occ f (ic k) = 1 /\
      rc f s brs (ic k) = Some e' /\ ic (Efun B k) = e') \/
  ic (Efun B k) = Efun (ic_fds B) (ic k).
Proof.
  destruct B as [f t xs body B' |]; [| right; reflexivity ].
  destruct xs as [| s [|]]; try (right; cbn [ic ic_fds]; destruct (ic body); reflexivity).
  destruct B'; try (right; cbn [ic ic_fds]; destruct (ic body); reflexivity).
  cbn [ic ic_fds]. destruct (ic body) eqn:Hbody; try (right; reflexivity).
  destruct (Pos.eqb_spec s v); [ subst | right; reflexivity ].
  destruct (Nat.eqb_spec (occ f (Ecase v l)) 0) as [Hocc1 |]; [| right; reflexivity ].
  destruct (Nat.eqb_spec (occ f (ic k)) 1) as [Hocc2 |]; [| right; reflexivity ].
  destruct (rc f v l (ic k)) eqn:Hrc; [| right; reflexivity ].
  left. do 6 eexists. split; [ reflexivity | split; [ eassumption |] ]. eauto.
Qed.

Lemma ic_bv :
  (forall e, bound_var (ic e) \subset bound_var e) /\
  (forall B, bound_var_fundefs (ic_fds B) \subset bound_var_fundefs B).
Proof.
  exp_defs_induction IHe IHl IHB.
  - cbn [ic]. rewrite !bound_var_Econstr. now eapply Included_Union_compat.
  - reflexivity.
  - change (ic (Ecase v ((c, e) :: l))) with
        (Ecase v ((c, ic e) :: List.map (fun b => (fst b, ic (snd b))) l)).
    rewrite !bound_var_Ecase_cons. eapply Included_Union_compat; [ exact IHe | exact IHl ].
  - cbn [ic]. rewrite !bound_var_Eproj. now eapply Included_Union_compat.
  - cbn [ic]. rewrite !bound_var_Eletapp. now eapply Included_Union_compat.
  - destruct (ic_Efun f2 e) as [[f [t [s [body [brs [e' [-> [Hbody [_ [_ [Hrc ->]]]]]]]]]]] | ->].
    + eapply Included_trans; [ eapply rc_bv; eassumption |].
      rewrite <- Hbody. rewrite bound_var_Efun.
      intros z [z' Hz | z' Hz]; [ right; now apply IHe |].
      left. eapply IHB. cbn [ic_fds].
      eapply (proj2 (bound_var_fundefs_Fcons _ _ _ _ _)). right. right. left. exact Hz.
    + rewrite !bound_var_Efun. now eapply Included_Union_compat.
  - reflexivity.
  - cbn [ic]. rewrite !bound_var_Eprim_val. now eapply Included_Union_compat.
  - cbn [ic]. rewrite !bound_var_Eprim. now eapply Included_Union_compat.
  - reflexivity.
  - cbn [ic_fds]. rewrite !bound_var_fundefs_Fcons.
    eapply Included_Union_compat; [ reflexivity |].
    eapply Included_Union_compat; [ reflexivity |]. now eapply Included_Union_compat.
  - reflexivity.
Qed.

Lemma ic_bv_exp e : bound_var (ic e) \subset bound_var e.
Proof. apply ic_bv. Qed.

Lemma ic_bv_fds B : bound_var_fundefs (ic_fds B) \subset bound_var_fundefs B.
Proof. apply ic_bv. Qed.

Lemma ic_names_iff B x : name_in_fundefs (ic_fds B) x <-> name_in_fundefs B x.
Proof. split; intros H; eapply ic_names; eassumption. Qed.

Lemma ic_fv :
  (forall e, unique_bindings e -> forall z, occurs_free (ic e) z -> occurs_free e z) /\
  (forall B, unique_bindings_fundefs B -> forall z, occurs_free_fundefs (ic_fds B) z -> occurs_free_fundefs B z).
Proof.
  exp_defs_induction IHe IHl IHB; intros Hun z Hz.
  - inv Hun. cbn [ic] in Hz. inv Hz; [ now constructor |]. eapply Free_Econstr2; eauto.
  - exact Hz.
  - inv Hun.
    change (ic (Ecase v ((c, e) :: l))) with
        (Ecase v ((c, ic e) :: List.map (fun b => (fst b, ic (snd b))) l)) in Hz.
    inv Hz.
    + constructor.
    + eapply Free_Ecase2. eauto.
    + eapply Free_Ecase3. eapply IHl; eauto.
  - inv Hun. cbn [ic] in Hz. inv Hz; [ now constructor |]. eapply Free_Eproj2; eauto.
  - inv Hun. cbn [ic] in Hz. inv Hz; [ now constructor |]. eapply Free_Eletapp2; eauto.
  - inv Hun. destruct (ic_Efun f2 e) as [[f [t [s [body [brs [e' [-> [Hbody [Hocc1 [Hocc2 [Hrc Heq]]]]]]]]]]] | Heq];
      rewrite Heq in Hz.
    + match goal with H : unique_bindings_fundefs (Fcons _ _ _ _ _) |- _ => inv H end.
      assert (Hsf : s <> f).
      { intros Hc; subst. match goal with H : ~ FromList [_] _ |- _ => apply H end. now left. }
      assert (Hzf : z <> f).
      { intros ->. eapply occ_not_free; [| exact Hz ]. eapply rc_occ; eassumption. }
      eapply rc_fv in Hz; [| eassumption |].
      * destruct Hz as [Hz | [Hz Hzs]].
        -- eapply Free_Efun1; [| now eauto ]. intros Hc. inv Hc; [ inv H; congruence | inv H ].
        -- eapply Free_Efun2. rewrite <- Hbody in Hz.
           eapply IHB; [ now constructor |]. cbn [ic_fds].
           constructor; [ assumption | | now intros Hc; inv Hc | assumption ].
           intros [Hc | []]. congruence.
      * rewrite <- Hbody. intros Hc. eapply ic_bv_exp in Hc.
        eapply H9. constructor; [ eassumption | now left ].
    + inv Hz.
      * eapply Free_Efun1; [| now eauto ]. intros Hc.
        match goal with H : ~ name_in_fundefs (ic_fds _) _ |- _ => apply H end.
        now eapply ic_names_iff.
      * eapply Free_Efun2. eauto.
  - exact Hz.
  - inv Hun. cbn [ic] in Hz. inv Hz. eapply Free_Eprim_val; eauto.
  - inv Hun. cbn [ic] in Hz. inv Hz; [ now constructor |]. eapply Free_Eprim2; eauto.
  - exact Hz.
  - inv Hun. cbn [ic_fds] in Hz. inv Hz.
    + constructor; eauto. intros Hc.
      match goal with H : ~ name_in_fundefs (ic_fds _) _ |- _ => apply H end.
      now eapply ic_names_iff.
    + eapply Free_Fcons2; eauto.
  - inv Hz.
Qed.

Lemma ic_ub :
  (forall e, unique_bindings e -> unique_bindings (ic e)) /\
  (forall B, unique_bindings_fundefs B -> unique_bindings_fundefs (ic_fds B)).
Proof.
  exp_defs_induction IHe IHl IHB; intros Hun.
  - inv Hun. cbn [ic]. constructor; eauto. intros Hc. eapply ic_bv_exp in Hc. eauto.
  - exact Hun.
  - inv Hun.
    change (ic (Ecase v ((c, e) :: l))) with
        (Ecase v ((c, ic e) :: List.map (fun b => (fst b, ic (snd b))) l)).
    constructor; [ exact (IHl ltac:(eassumption)) | eauto |].
    eapply Disjoint_Included; [| | eassumption ].
    + exact (ic_bv_exp (Ecase v l)).
    + eapply ic_bv_exp.
  - inv Hun. cbn [ic]. constructor; eauto. intros Hc. eapply ic_bv_exp in Hc. eauto.
  - inv Hun. cbn [ic]. constructor; eauto. intros Hc. eapply ic_bv_exp in Hc. eauto.
  - inv Hun. destruct (ic_Efun f2 e) as [[f [t [s [body [brs [e' [-> [Hbody [Hocc1 [Hocc2 [Hrc ->]]]]]]]]]]] | ->].
    + specialize (IHB ltac:(eassumption)). cbn [ic_fds] in IHB. inv IHB.
      eapply rc_ub; [ eassumption | now eauto | rewrite <- Hbody; eassumption |].
      rewrite <- Hbody. eapply Disjoint_Included; [ eapply ic_bv_exp | eapply ic_bv_exp |].
      eapply Disjoint_Included_r; [| eassumption ]. normalize_bound_var. now sets.
    + constructor; eauto.
      eapply Disjoint_Included; [ eapply ic_bv_fds | eapply ic_bv_exp | eassumption ].
  - exact Hun.
  - inv Hun. cbn [ic]. constructor; eauto. intros Hc. eapply ic_bv_exp in Hc. eauto.
  - inv Hun. cbn [ic]. constructor; eauto. intros Hc. eapply ic_bv_exp in Hc. eauto.
  - exact Hun.
  - inv Hun. cbn [ic_fds]. constructor.
    + intros Hc. eapply ic_bv_exp in Hc. eauto.
    + intros Hc. eapply ic_bv_fds in Hc. eauto.
    + eapply Disjoint_Included_l; [ eapply ic_bv_exp | eassumption ].
    + eapply Disjoint_Included_l; [ eapply ic_bv_fds | eassumption ].
    + eapply Disjoint_Included; [ eapply ic_bv_fds | eapply ic_bv_exp | eassumption ].
    + eassumption.
    + eassumption.
    + eauto.
    + eauto.
  - exact Hun.
Qed.


(** * [inline_case]: semantic correctness *)

(* Twice the number of function definitions: a bound on the steps that the
   source makes and the target does not *)
Fixpoint nfun (e : exp) : nat :=
  match e with
  | Econstr _ _ _ k | Eproj _ _ _ _ k | Eletapp _ _ _ _ k
  | Eprim_val _ _ k | Eprim _ _ _ k => nfun k
  | Ecase _ bs =>
    (fix go (bs : list (ctor_tag * exp)) : nat :=
       match bs with
       | [] => 0
       | (_, e') :: bs' => nfun e' + go bs'
       end) bs
  | Efun fds k => 2 + nfun_fds fds + nfun k
  | Eapp _ _ _ | Ehalt _ => 0
  end
with nfun_fds (fds : fundefs) : nat :=
  match fds with
  | Fcons _ _ _ e fds' => nfun e + nfun_fds fds'
  | Fnil => 0
  end.

Lemma nfun_find_def f B t xs e :
  find_def f B = Some (t, xs, e) -> nfun e <= nfun_fds B.
Proof.
  induction B; simpl; intros H; [| discriminate ].
  destruct (M.elt_eq f v); [ inv H; lia |]. specialize (IHB H). lia.
Qed.

Lemma inline_bound_mon L1 L2 G :
  L1 <= L2 -> inclusion _ (inline_bound L1 G) (inline_bound L2 G).
Proof.
  intros Hle [[[e1 rho1] c1] [t1 a1]] [[[e2 rho2] c2] [t2 a2]] H.
  unfold inline_bound in *. lia.
Qed.

(** Renamings *)

Lemma rn_empty x : rn (M.empty var) x = x.
Proof. unfold rn. now rewrite M.gempty. Qed.

Lemma rn_not_dom (σ : M.t var) x : ~ Dom_map σ x -> rn σ x = x.
Proof.
  intros H. unfold rn. destruct (M.get x σ) eqn:Hget; auto.
  exfalso. apply H. eexists. eassumption.
Qed.

Lemma rn_dom (σ : M.t var) x : Dom_map σ x -> Range_map σ (rn σ x).
Proof. intros [y Hy]. unfold rn. rewrite Hy. eexists. eassumption. Qed.

Lemma rn_neq (σ : M.t var) x y : ~ Dom_map σ y -> ~ Range_map σ y -> x <> y -> rn σ x <> y.
Proof.
  intros Hd Hr Hneq. unfold rn. destruct (M.get x σ) eqn:Hget; auto.
  intros ->. apply Hr. eexists. eassumption.
Qed.

Lemma rename_exp_compose (σ1 σ2 σ3 : M.t var) :
  (forall x, rn σ1 (rn σ2 x) = rn σ3 x) ->
  (forall e, rename_exp σ1 (rename_exp σ2 e) = rename_exp σ3 e) /\
  (forall B, rename_fds σ1 (rename_fds σ2 B) = rename_fds σ3 B).
Proof.
  intros Heq.
  assert (Hl : forall l, List.map (rn σ1) (List.map (rn σ2) l) = List.map (rn σ3) l)
    by (intros l; rewrite map_map; apply map_ext; auto).
  exp_defs_induction IHe IHl IHB; cbn [rename_exp rename_fds]; rewrite ?Hl, ?Heq, ?IHe, ?IHB;
    try reflexivity.
  cbn [rename_exp] in IHl. injection IHl as _ IHl'. cbn [List.map fst snd].
  now rewrite IHe, IHl'.
Qed.

Lemma rn_compose_single (σ : M.t var) s x y :
  rn σ (rn (M.set s x (M.empty var)) y) = rn (M.set s (rn σ x) σ) y.
Proof.
  unfold rn at 2 3. destruct (Pos.eq_dec y s) as [-> | Hneq].
  - now rewrite !M.gss.
  - rewrite !M.gso, M.gempty by assumption. reflexivity.
Qed.

Lemma rename_exp_empty :
  (forall e, rename_exp (M.empty var) e = e) /\
  (forall B, rename_fds (M.empty var) B = B).
Proof.
  assert (Hl : forall l, List.map (rn (M.empty var)) l = l).
  { intros l. rewrite <- (map_id l) at 2. apply map_ext. apply rn_empty. }
  exp_defs_induction IHe IHl IHB; cbn [rename_exp rename_fds]; rewrite ?Hl, ?rn_empty, ?IHe, ?IHB;
    try reflexivity.
  cbn [rename_exp] in IHl. injection IHl as IHl'.
  cbn [List.map fst snd]. now rewrite IHe, IHl'.
Qed.

(* A free variable that is not renamed stays free *)
Lemma rename_exp_fv_keep (σ : M.t var) y :
  ~ Dom_map σ y ->
  (forall e, occurs_free e y -> occurs_free (rename_exp σ e) y) /\
  (forall B, occurs_free_fundefs B y -> occurs_free_fundefs (rename_fds σ B) y).
Proof.
  intros Hy.
  assert (Hl : forall l, List.In y l -> List.In y (List.map (rn σ) l)).
  { intros l Hin. rewrite <- (rn_not_dom σ y) by assumption. now apply in_map. }
  exp_defs_induction IHe IHl IHB; intros Hfree; inv Hfree; cbn [rename_exp rename_fds].
  - eapply Free_Econstr1. now apply Hl.
  - eapply Free_Econstr2; eauto.
  - rewrite rn_not_dom by assumption. constructor.
  - rewrite rn_not_dom by assumption. constructor.
  - eapply Free_Ecase2. eauto.
  - eapply Free_Ecase3. specialize (IHl ltac:(eassumption)). exact IHl.
  - rewrite rn_not_dom by assumption. constructor.
  - eapply Free_Eproj2; eauto.
  - eapply Free_Eletapp1. change (List.In y (List.map (rn σ) (f :: ys))). now apply Hl.
  - eapply Free_Eletapp2; eauto.
  - eapply Free_Efun1; eauto. intros Hc. apply (proj1 (name_in_fundefs_rename_fds_iff _ _ _)) in Hc. eauto.
  - eapply Free_Efun2; eauto.
  - rewrite rn_not_dom by assumption. constructor.
  - eapply Free_Eapp2. now apply Hl.
  - eapply Free_Eprim_val; eauto.
  - eapply Free_Eprim1. now apply Hl.
  - eapply Free_Eprim2; eauto.
  - rewrite rn_not_dom by assumption. constructor.
  - eapply Free_Fcons1; eauto. intros Hc. apply (proj1 (name_in_fundefs_rename_fds_iff _ _ _)) in Hc. eauto.
  - eapply Free_Fcons2; eauto.
Qed.

(* Extending related environments with a variable that the renaming does not touch *)
Lemma preord_env_P_inj_set_rn cenv PG (S : Ensemble var) k (σ : M.t var) rho1 rho2 x v1 v2 :
  preord_env_P_inj cenv PG (S \\ [set x]) k (rn σ) rho1 rho2 ->
  preord_val cenv PG k v1 v2 ->
  ~ Dom_map σ x -> ~ Range_map σ x ->
  preord_env_P_inj cenv PG S k (rn σ) (M.set x v1 rho1) (M.set x v2 rho2).
Proof.
  intros Henv Hv Hd Hr y Hy w Hget. destruct (Pos.eq_dec y x) as [-> | Hneq].
  - rewrite M.gss in Hget. inv Hget. rewrite rn_not_dom by assumption.
    rewrite M.gss. eauto.
  - rewrite M.gso in Hget by assumption.
    edestruct Henv as [w2 [Hget2 Hw]]; [ constructor; [ eassumption | intros Hc; inv Hc; congruence ] | eassumption |].
    rewrite M.gso; [ eauto | now eapply rn_neq ].
Qed.

Lemma preord_env_P_inj_vars cenv PG (S : Ensemble var) k (σ : M.t var) rho1 rho2 ys :
  preord_env_P_inj cenv PG S k (rn σ) rho1 rho2 ->
  FromList ys \subset S ->
  Forall2 (preord_var_env cenv PG k rho1 rho2) ys (List.map (rn σ) ys).
Proof.
  intros Henv. induction ys as [| y ys IH]; intros Hsub; simpl; constructor.
  - eapply Henv. eapply Hsub. now left.
  - eapply IH. intros z Hz. eapply Hsub. now right.
Qed.

(** An inlined function that is not the one of [replace_call] *)

Lemma rc_not_halt f s brs E x : rc f s brs E <> Some (Ehalt x).
Proof.
  destruct E; simpl; try discriminate;
    try (destruct (rc f s brs E); simpl; discriminate).
  destruct (Pos.eqb v0 f).
  - destruct l as [| y [|]]; try discriminate. destruct E; try discriminate.
    destruct (Pos.eqb v v1); discriminate.
  - destruct (rc f s brs E); simpl; discriminate.
Qed.

Lemma rc_rc_none f s brs f2 s2 brs2 E E' :
  rc f2 s2 brs2 E = Some E' -> f <> f2 -> rc f s brs E' = None.
Proof.
  revert E'. induction E using exp_ind'; intros E' Hrc Hneq; simpl in Hrc; try discriminate;
    try (destruct (rc f2 s2 brs2 E) eqn:Hk; simpl in Hrc; [| discriminate ]; inv Hrc;
         simpl; now rewrite IHE).
  destruct (Pos.eqb_spec f0 f2).
  - destruct ys as [| y [|]]; try discriminate. destruct E; try discriminate.
    destruct (Pos.eqb_spec x v); try discriminate. inv Hrc. reflexivity.
  - destruct (rc f2 s2 brs2 E) eqn:Hk; simpl in Hrc; [| discriminate ]. inv Hrc.
    simpl. destruct (Pos.eqb_spec f0 f); [| now rewrite IHE ].
    subst. destruct ys as [| y [|]]; try reflexivity. destruct e; try reflexivity.
    exfalso. eapply rc_not_halt. eassumption.
Qed.

Lemma ic_Efun_kept f s brs B K e' :
  rc f s brs (ic (Efun B K)) = Some e' ->
  ~ name_in_fundefs B f ->
  ic (Efun B K) = Efun (ic_fds B) (ic K).
Proof.
  intros Hrc Hf. destruct (ic_Efun B K) as [[f2 [t2 [s2 [body2 [brs2 [e2 [-> [_ [_ [_ [Hrc2 Heq]]]]]]]]]]] | Heq];
    [| exact Heq ].
  rewrite Heq in Hrc. erewrite rc_rc_none in Hrc; [ discriminate | eassumption |].
  intros ->. apply Hf. now left.
Qed.

Lemma preord_env_P_inj_set_lists_rn cenv PG (S : Ensemble var) k (σ : M.t var) rho1 rho2 rho1' rho2' xs vs1 vs2 :
  preord_env_P_inj cenv PG (S \\ FromList xs) k (rn σ) rho1 rho2 ->
  Forall2 (preord_val cenv PG k) vs1 vs2 ->
  Disjoint _ (FromList xs) (Dom_map σ :|: Range_map σ) ->
  set_lists xs vs1 rho1 = Some rho1' -> set_lists xs vs2 rho2 = Some rho2' ->
  preord_env_P_inj cenv PG S k (rn σ) rho1' rho2'.
Proof.
  revert S vs1 vs2 rho1' rho2'. induction xs as [| x xs IH]; intros S vs1 vs2 rho1' rho2' Henv Hall Hdis Hs1 Hs2.
  - destruct vs1; [| discriminate ]. destruct vs2; [| discriminate ]. inv Hs1. inv Hs2.
    eapply preord_env_P_inj_antimon; [ eassumption |]. normalize_sets. now sets.
  - destruct vs1 as [| v1 vs1]; [ discriminate |]. destruct vs2 as [| v2 vs2]; [ discriminate |].
    simpl in Hs1, Hs2.
    destruct (set_lists xs vs1 rho1) as [r1 |] eqn:Hr1; [| discriminate ].
    destruct (set_lists xs vs2 rho2) as [r2 |] eqn:Hr2; [| discriminate ]. inv Hs1. inv Hs2. inv Hall.
    eapply preord_env_P_inj_set_rn; [ | eassumption | | ].
    + eapply IH; [ | eassumption | | eassumption | eassumption ].
      * eapply preord_env_P_inj_antimon; [ eassumption |]. normalize_sets.
        rewrite Setminus_Union. now sets.
      * eapply Disjoint_Included_l; [| eassumption ]. normalize_sets. now sets.
    + intros Hc. eapply Hdis. constructor; [ now left | now left ].
    + intros Hc. eapply Hdis. constructor; [ now left | now right ].
Qed.

Section ICSem.

  Context (cenv : ctor_env) (G : nat).

  Local Notation PG := (inline_bound G G).

  (* The conditions under which a term is related to its translation renamed by [σ] *)
  Definition ic_pre (e : exp) (σ : M.t var) :=
    nfun e <= G /\
    unique_bindings e /\
    Disjoint _ (bound_var e) (occurs_free e :|: Dom_map σ :|: Range_map σ).

  Definition ic_rel (k : nat) :=
    forall e σ rho1 rho2,
      ic_pre e σ ->
      preord_env_P_inj cenv PG (occurs_free (ic e)) k (rn σ) rho1 rho2 ->
      preord_exp cenv (inline_bound (nfun e) G) PG k (e, rho1) (rename_exp σ (ic e), rho2).

  Lemma ic_rel_PG k e σ rho1 rho2 :
    ic_rel k ->
    ic_pre e σ ->
    preord_env_P_inj cenv PG (occurs_free (ic e)) k (rn σ) rho1 rho2 ->
    preord_exp cenv PG PG k (e, rho1) (rename_exp σ (ic e), rho2).
  Proof.
    intros Hrel Hpre Henv. eapply preord_exp_post_monotonic; [| eapply Hrel; eassumption ].
    eapply inline_bound_mon. apply Hpre.
  Qed.

  (* Closures of a block and of its translation *)
  Lemma preord_val_ic k B rho1 rho2 (σ : M.t var) :
    (forall m, m < k -> ic_rel m) ->
    nfun_fds B <= G ->
    unique_bindings_fundefs B ->
    Disjoint _ (bound_var_fundefs B) (occurs_free_fundefs B :|: Dom_map σ :|: Range_map σ) ->
    preord_env_P_inj cenv PG (occurs_free_fundefs (ic_fds B)) k (rn σ) rho1 rho2 ->
    forall f, preord_val cenv PG k (Vfun rho1 B f) (Vfun rho2 (rename_fds σ (ic_fds B)) f).
  Proof.
    intros Hrel Hn Hun Hdis. induction k as [k IHk] using lt_wf_rec1.
    intros Henv f. rewrite preord_val_eq.
    intros vs1 vs2 j t xs e1 rho1' Hlen Hf1 Hset1.
    assert (Hf2 := find_def_rename_fds σ _ _ _ _ _ (ic_find_def _ _ _ _ _ Hf1)).
    edestruct (@set_lists_length val) with (rho' := def_funs (rename_fds σ (ic_fds B)) (rename_fds σ (ic_fds B)) rho2 rho2)
      as [rho2' Hset2]; [ eassumption | symmetry; eassumption |].
    exists xs, (rename_exp σ (ic e1)), rho2'. split; [ eassumption | split; [ now eauto |] ].
    intros Hlt Hall.
    assert (Hin := find_def_correct _ _ _ _ _ Hf1).
    edestruct unique_bindings_fun_in_fundefs as [Hun1 [Hf1b [Hf1x [Hdn [Hdxn [Hdx Hnd]]]]]]; [ eassumption | eassumption |].
    assert (Hbv := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hin).
    eapply ic_rel_PG; [ eapply Hrel; lia | |].
    - split; [ eapply Nat.le_trans; [ eapply nfun_find_def; eassumption | eassumption ] |].
      split; [ eassumption |].
      eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |].
      + constructor. intros z [z' Hb Hfr]. eapply occurs_free_in_fun in Hfr; [| eassumption ].
        inv Hfr; [ eapply Hdx; now constructor |]. inv H; [ eapply Hdn; now constructor |].
        eapply Hdis. constructor; [ eapply Hbv; right; right; eassumption | now left; left ].
      + eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis ] ].
        * intros z Hz. eapply Hbv. right. right. eassumption.
        * now sets.
      + eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis ] ].
        * intros z Hz. eapply Hbv. right. right. eassumption.
        * now sets.
    - eapply preord_env_P_inj_set_lists_rn; [ | eassumption | | symmetry; eassumption | eassumption ].
      + intros z [Hz Hzx] w Hget.
        destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn' | Hn'].
        * rewrite def_funs_eq in Hget; [| eassumption ]. inv Hget.
          assert (Hdz : ~ Dom_map σ z) by (intros Hc; eapply Hdis; constructor;
                                            [ eapply name_in_fundefs_bound_var_fundefs; eassumption | now left; right ]).
          rewrite rn_not_dom by assumption.
          eexists. rewrite def_funs_eq.
          2:{ eapply name_in_fundefs_rename_fds_iff. eapply ic_names_iff. eassumption. }
          split; [ reflexivity |].
          eapply IHk; [ eassumption | intros; eapply Hrel; lia |].
          eapply preord_env_P_inj_monotonic; [| eassumption ]. lia.
        * rewrite def_funs_neq in Hget; [| eassumption ].
          assert (Hfz : occurs_free_fundefs (ic_fds B) z).
          { eapply find_def_correct in Hf2. 
            assert (Hin2 := find_def_correct _ _ _ _ _ (ic_find_def _ _ _ _ _ Hf1)).
            eapply occurs_free_in_fun in Hz; [| eassumption ].
            inv Hz; [ contradiction |]. inv H; [| eassumption ].
            exfalso. apply Hn'. now eapply ic_names_iff. }
          edestruct Henv as [w2 [Hget2 Hw]]; [ eassumption | eassumption |].
          eexists. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
          rewrite def_funs_neq; [ eassumption |].
          intros Hc. apply (proj1 (name_in_fundefs_rename_fds_iff _ _ _)) in Hc.
          apply (proj1 (ic_names_iff _ _)) in Hc.
          destruct (Classical_Prop.classic (Dom_map σ z)) as [Hd | Hd].
          -- eapply Hdis. constructor; [ eapply name_in_fundefs_bound_var_fundefs; eassumption |].
             right. now eapply rn_dom.
          -- rewrite rn_not_dom in Hc by assumption. contradiction.
      + eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis ] ].
        * intros z Hz. eapply Hbv. now right; left.
        * now sets.
  Qed.

  (* A call of the inlined function makes two steps more than the inlined case:
     the call and the [Ehalt] *)
  Lemma ic_call k r f gt x (σ : M.t var) rho1 rho2 rhod t s body brs :
    (forall m, m < k -> ic_rel m) ->
    rho1 ! f = Some (Vfun rhod (Fcons f t [s] body Fnil) f) ->
    ic body = Ecase s brs ->
    ic_pre body (M.set s (rn σ x) σ) ->
    ~ occurs_free (Ecase s brs) f ->
    (forall y, occurs_free (Ecase s brs) y -> y <> s -> rhod ! y = rho1 ! y) ->
    preord_env_P_inj cenv PG (occurs_free (rename_exp (M.set s x (M.empty var)) (Ecase s brs)))
                     k (rn σ) rho1 rho2 ->
    preord_exp cenv (inline_bound (nfun body + 1) G) PG k
               (Eletapp r f gt [x] (Ehalt r), rho1)
               (rename_exp σ (rename_exp (M.set s x (M.empty var)) (Ecase s brs)), rho2).
  Proof.
    intros Hrel Hf Hbody Hpre Hfb Hagree Henv.
    rewrite (proj1 (rename_exp_compose σ _ (M.set s (rn σ x) σ) (rn_compose_single σ s x))).
    rewrite <- Hbody.
    assert (Hx : occurs_free (rename_exp (M.set s x (M.empty var)) (Ecase s brs)) x).
    { simpl. unfold rn at 1. rewrite M.gss. constructor. }
    assert (Hbodyrel : forall vx rhof,
               1 <= k ->
               rho1 ! x = Some vx ->
               set_lists [s] [vx] (def_funs (Fcons f t [s] body Fnil) (Fcons f t [s] body Fnil) rhod rhod) = Some rhof ->
               preord_exp cenv (inline_bound (nfun body) G) PG (k - 1) (body, rhof)
                          (rename_exp (M.set s (rn σ x) σ) (ic body), rho2)).
    { intros vx rhof Hk1 Hgx Hset. simpl in Hset. inv Hset.
      eapply Hrel; [ lia | eassumption |].
      intros y Hy w Hgetw. rewrite Hbody in Hy. destruct (Pos.eq_dec y s) as [-> | Hneq].
      - rewrite M.gss in Hgetw. inv Hgetw. unfold rn at 1. rewrite M.gss.
        edestruct (Henv x Hx) as [w2 [Hget2 Hw]]; [ eassumption |].
        eexists. split; [ eassumption |]. eapply preord_val_monotonic; [ eassumption | lia ].
      - rewrite M.gso in Hgetw by assumption.
        assert (Hyf : y <> f) by (intros ->; contradiction).
        rewrite M.gso in Hgetw by assumption.
        rewrite Hagree in Hgetw by assumption.
        unfold rn at 1. rewrite M.gso by assumption. fold (rn σ y).
        edestruct (Henv y) as [w2 [Hget2 Hw]]; [| eassumption |].
        + eapply rename_exp_fv_keep; [| eassumption ].
          intros [w' Hw']. rewrite M.gso, M.gempty in Hw' by assumption. discriminate.
        + eexists. split; [ eassumption |]. eapply preord_val_monotonic; [ eassumption | lia ]. }
    intros v1 cin cout Hleq Hstep. inv Hstep.
    - (* out of fuel at the call *)
      exists OOT, cin, <0>. split; [ econstructor 1; unfold_all; simpl in *; lia |].
      split; [ ib_lia | exact I ].
    - assert (Hleq' : cin0 + 1 <= k) by (unfold_all; simpl in *; lia). clear Hleq.
      edestruct bstep_letapp_inv as [rhoc [fl [f' [vs [xs [eb [rhof [Hgf [Hgl [Hfd [Hset Hev]]]]]]]]]]];
        [ eassumption |].
      rewrite Hf in Hgf. injection Hgf as Heq1 Heq2 Heq3. subst rhoc fl f'.
      simpl in Hfd. destruct (M.elt_eq f f); [| congruence ]. inv Hfd.
      simpl in Hgl. destruct (rho1 ! x) as [vx |] eqn:Hgx; [| discriminate ]. inv Hgl.
      destruct Hev as [[v [c1 [c2 [cout1 [cout2 [Hbody1 [Hcont [Hc Hcout]]]]]]]] | [Hbody1 Hr]].
      + (* the call returns *)
        subst cin0 cout0.
        edestruct (Hbodyrel vx rhof) as [r2 [c2b [cout2b [Hb2 [Hpost Hres]]]]];
          [ lia | reflexivity | eassumption | | exact Hbody1 |].
        { unfold_all; simpl; lia. }
        destruct r2 as [| w2]; [ contradiction |]. simpl in Hres.
        destruct (bstep_halt_inv cenv _ _ _ _ _ Hcont) as [[-> [-> ->]] | [w [Hgw [-> [-> ->]]]]].
        * (* out of fuel at the [Ehalt] *)
          edestruct bstep_cut_last as [c2' [Hc2 [Hle Hcut]]]; [ exact Hb2 | reflexivity |]. subst.
          exists OOT, c2', (fst cout2b - 1, snd cout2b). split; [ exact Hcut |].
          split; [| exact I ].
          destruct cout1 as [t1 a1]; destruct cout2b as [t2 a2].
          unfold inline_bound in *. unfold_all. simpl in *. lia.
        * (* the result is returned *)
          rewrite M.gss in Hgw. inv Hgw.
          exists (Res w2), c2b, cout2b. split; [ exact Hb2 |].
          split.
          -- destruct cout1 as [t1 a1]; destruct cout2b as [t2 a2].
             unfold inline_bound in *. unfold_all. simpl in *. lia.
          -- simpl. eapply preord_val_monotonic; [ eassumption | unfold_all; simpl; lia ].
      + (* the call runs out of fuel *)
        subst v1.
        edestruct (Hbodyrel vx rhof) as [r2 [c2b [cout2b [Hb2 [Hpost Hres]]]]];
          [ lia | reflexivity | eassumption | | exact Hbody1 |].
        { unfold_all; simpl; lia. }
        destruct r2 as [| w2]; [| contradiction ].
        exists OOT, c2b, cout2b. split; [ exact Hb2 |].
        split; [| exact I ].
        destruct cout0 as [t1 a1]; destruct cout2b as [t2 a2].
        unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  Lemma inline_bound_Efun_l L :
    post_Efun_l (inline_bound L G) (inline_bound (S L) G).
  Proof.
    intro; intros. destruct cout1 as [t1 a1]; destruct cout2 as [t2 a2].
    unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  Lemma ic_pre_bind e e0 (σ : M.t var) (X : Ensemble var) :
    ic_pre e σ -> nfun e0 <= nfun e -> unique_bindings e0 ->
    bound_var e0 \subset bound_var e ->
    occurs_free e0 \subset occurs_free e :|: X ->
    Disjoint _ (bound_var e0) X ->
    ic_pre e0 σ.
  Proof.
    intros [Hn [Hun Hdis]] Hn0 Hun0 Hbv Hfv HX.
    split; [ lia | split; [ assumption |] ].
    constructor. intros z Hz. inv Hz. inv H0; [ inv H1 |].
    - eapply Hfv in H0. inv H0.
      + eapply Hdis. constructor; [ now apply Hbv | now left; left ].
      + eapply HX. now constructor.
    - eapply Hdis. constructor; [ now apply Hbv | now left; right ].
    - eapply Hdis. constructor; [ now apply Hbv | now right ].
  Qed.

  (* What holds along the code before the call of an inlined function *)
  Definition spine_inv K (σ : M.t var) rho1 f t s body brs rhod :=
    rho1 ! f = Some (Vfun rhod (Fcons f t [s] body Fnil) f) /\
    (forall y, occurs_free (Ecase s brs) y -> y <> s -> rhod ! y = rho1 ! y) /\
    unique_bindings K /\
    Disjoint _ (bound_var K) (occurs_free K) /\
    Disjoint _ (bound_var K) (Dom_map σ :|: Range_map σ :|: [set f] :|:
                              (occurs_free (Ecase s brs) \\ [set s]) :|: bound_var body) /\
    Disjoint _ (bound_var body) (occurs_free K).

  Lemma spine_inv_set K K2 (σ : M.t var) rho1 f t s body brs rhod x0 v :
    spine_inv K σ rho1 f t s body brs rhod ->
    bound_var K x0 -> bound_var K2 \subset bound_var K -> ~ bound_var K2 x0 ->
    occurs_free K2 \subset occurs_free K :|: [set x0] ->
    unique_bindings K2 ->
    spine_inv K2 σ (M.set x0 v rho1) f t s body brs rhod.
  Proof.
    intros [Hf [Hag [Hun [Hdis1 [Hdis2 Hdisb]]]]] Hx0 Hbv Hx0' Hfv Hun2.
    assert (Hx0f : x0 <> f).
    { intros ->. eapply Hdis2. constructor; [ eassumption | now left; left; right ]. }
    split; [ rewrite M.gso by congruence; assumption |].
    split.
    { intros y Hy Hys. rewrite M.gso; [ now eauto |].
      intros ->. eapply Hdis2. constructor; [ eassumption | left; right; constructor; [ assumption |] ].
      intros Hc; inv Hc; congruence. }
    split; [ assumption |].
    split; [| split ].
    - constructor. intros z [z' Hb Hfr]. eapply Hfv in Hfr. destruct Hfr as [z' Hfr | z' Hfr].
      + eapply Hdis1. constructor; [ now apply Hbv | eassumption ].
      + inv Hfr. contradiction.
    - eapply Disjoint_Included_l; eassumption.
    - constructor. intros z [z' Hb Hfr]. eapply Hfv in Hfr. destruct Hfr as [z' Hfr | z' Hfr].
      + eapply Hdisb. now constructor.
      + inv Hfr. eapply Hdis2. constructor; [ eassumption | now right ].
  Qed.

  Lemma spine_inv_def_funs K K2 (σ : M.t var) rho1 f t s body brs rhod B2 :
    spine_inv K σ rho1 f t s body brs rhod ->
    name_in_fundefs B2 \subset bound_var K -> bound_var K2 \subset bound_var K ->
    Disjoint _ (bound_var K2) (name_in_fundefs B2) ->
    occurs_free K2 \subset occurs_free K :|: name_in_fundefs B2 ->
    unique_bindings K2 ->
    spine_inv K2 σ (def_funs B2 B2 rho1 rho1) f t s body brs rhod.
  Proof.
    intros [Hf [Hag [Hun [Hdis1 [Hdis2 Hdisb]]]]] Hn Hbv Hdn Hfv Hun2.
    assert (Hnf : ~ name_in_fundefs B2 f).
    { intros Hc. eapply Hdis2. constructor; [ now apply Hn | now left; left; right ]. }
    split; [ rewrite def_funs_neq by assumption; assumption |].
    split.
    { intros y Hy Hys. rewrite def_funs_neq; [ now eauto |].
      intros Hc. eapply Hdis2. constructor; [ now apply Hn | left; right; constructor; [ assumption |] ].
      intros Hc'; inv Hc'; congruence. }
    split; [ assumption |].
    split; [| split ].
    - constructor. intros z [z' Hb Hfr]. eapply Hfv in Hfr. destruct Hfr as [z' Hfr | z' Hfr].
      + eapply Hdis1. constructor; [ now apply Hbv | eassumption ].
      + eapply Hdn. now constructor.
    - eapply Disjoint_Included_l; eassumption.
    - constructor. intros z [z' Hb Hfr]. eapply Hfv in Hfr. destruct Hfr as [z' Hfr | z' Hfr].
      + eapply Hdisb. now constructor.
      + eapply Hdis2. constructor; [ now apply Hn | now right ].
  Qed.

  (* The environments after the definition of a block and of its translation *)
  Lemma ic_def_funs_env k B (σ : M.t var) rho1 rho2 (S : Ensemble var) :
    (forall m, m < k -> ic_rel m) ->
    nfun_fds B <= G -> unique_bindings_fundefs B ->
    Disjoint _ (bound_var_fundefs B) (occurs_free_fundefs B :|: Dom_map σ :|: Range_map σ) ->
    preord_env_P_inj cenv PG ((S \\ name_in_fundefs B) :|: occurs_free_fundefs (ic_fds B)) k (rn σ) rho1 rho2 ->
    preord_env_P_inj cenv PG S k (rn σ) (def_funs B B rho1 rho1)
                     (def_funs (rename_fds σ (ic_fds B)) (rename_fds σ (ic_fds B)) rho2 rho2).
  Proof.
    intros Hrel Hn Hun Hdis Henv z Hz w Hget.
    destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn' | Hn'].
    - rewrite def_funs_eq in Hget; [| eassumption ]. inv Hget.
      assert (Hdz : ~ Dom_map σ z).
      { intros Hc; eapply Hdis; constructor;
          [ eapply name_in_fundefs_bound_var_fundefs; eassumption | now left; right ]. }
      rewrite rn_not_dom by assumption.
      eexists. rewrite def_funs_eq.
      2:{ eapply name_in_fundefs_rename_fds_iff. eapply ic_names_iff. eassumption. }
      split; [ reflexivity |].
      eapply preord_val_ic; [ eassumption | eassumption | eassumption | eassumption |].
      eapply preord_env_P_inj_antimon; [ eassumption | now sets ].
    - rewrite def_funs_neq in Hget; [| eassumption ].
      edestruct Henv as [w2 [Hget2 Hw]]; [ left; constructor; eassumption | eassumption |].
      eexists. split; [| eassumption ].
      rewrite def_funs_neq; [ eassumption |].
      intros Hc. apply (proj1 (name_in_fundefs_rename_fds_iff _ _ _)) in Hc.
      apply (proj1 (ic_names_iff _ _)) in Hc.
      destruct (Classical_Prop.classic (Dom_map σ z)) as [Hd | Hd].
      + eapply Hdis. constructor; [ eapply name_in_fundefs_bound_var_fundefs; eassumption |].
        right. now eapply rn_dom.
      + rewrite rn_not_dom in Hc by assumption. contradiction.
  Qed.

  Lemma ic_halt K r : ic K = Ehalt r -> K = Ehalt r.
  Proof.
    destruct K; try (cbn [ic]; congruence).
    destruct (ic_Efun f K) as [[f2 [t2 [s2 [body2 [brs2 [e2 [-> [_ [_ [_ [Hrc Heq]]]]]]]]]]] | Heq];
      rewrite Heq; [| discriminate ].
    intros ->. exfalso. eapply rc_not_halt. eassumption.
  Qed.

  Lemma Dom_map_set_incl (σ : M.t var) x y : Dom_map (M.set x y σ) \subset [set x] :|: Dom_map σ.
  Proof.
    intros z [w Hw]. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now left |].
    rewrite M.gso in Hw by assumption. right. eexists. eassumption.
  Qed.

  Lemma Range_map_set_incl (σ : M.t var) x y : Range_map (M.set x y σ) \subset [set y] :|: Range_map σ.
  Proof.
    intros z [w Hw]. destruct (Pos.eq_dec w x) as [-> | Hneq].
    - rewrite M.gss in Hw. inv Hw. now left.
    - rewrite M.gso in Hw by assumption. right. eexists. eassumption.
  Qed.

  (* The code before the call of an inlined function, against the same code that ends
     with the inlined case *)
  Lemma ic_spine K :
    forall k e' (σ : M.t var) rho1 rho2 f t s body brs rhod,
      (forall m, m < k -> ic_rel m) ->
      rc f s brs (ic K) = Some e' ->
      ic body = Ecase s brs ->
      occ f (ic K) = 1 ->
      ~ occurs_free (Ecase s brs) f -> s <> f ->
      nfun K + nfun body + 2 <= G ->
      unique_bindings body ->
      Disjoint _ (bound_var body) (occurs_free body :|: Dom_map σ :|: Range_map σ :|: [set s]) ->
      spine_inv K σ rho1 f t s body brs rhod ->
      preord_env_P_inj cenv PG (occurs_free e') k (rn σ) rho1 rho2 ->
      preord_exp cenv (inline_bound (nfun body + 1) G) PG k (K, rho1) (rename_exp σ e', rho2).
  Proof.
    induction K using exp_ind';
      intros k e' σ rho1 rho2 fi ti si body brs rhod Hrel Hrc Hbody Hocc Hfb Hsf HG Hunb Hdisb Hinv Henv;
      assert (Hprops := inline_bound_compat cenv (nfun body + 1) G ltac:(lia)); destruct Hprops;
      assert (Hinv' := Hinv); destruct Hinv' as [Hf [Hag [Hun [Hdis1 [Hdis2 Hdisb2]]]]];
      try (simpl in Hrc; discriminate);
      try (match goal with |- preord_exp' _ _ _ _ _ (Efun _ _, _) _ => fail 1 | _ => idtac end;
           cbn [ic] in Hrc, Hocc).
    - (* Econstr *)
      simpl in Hrc. destruct (rc fi si brs (ic K)) as [e2 |] eqn:Hrc2; [| discriminate ]. inv Hrc.
      assert (Hpos := rc_occ_pos _ _ _ _ _ Hrc2). simpl in Hocc. inv Hun.
      cbn [rename_exp]. eapply preord_exp_constr_compat; [ now eauto | now eauto | | ].
      + eapply preord_env_P_inj_vars; [ eassumption |]. intros z Hz. now eapply Free_Econstr1.
      + intros m vs1 vs2 Hlt Hall.
        eapply IHK; [ intros; eapply Hrel; lia | exact Hrc2 | exact Hbody | lia | assumption | assumption
                    | simpl in HG; lia | assumption | assumption | |].
        * eapply spine_inv_set; [ eassumption | | | assumption | | assumption ].
          -- now constructor.
          -- intros z Hz. now constructor.
          -- normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
             left. right. constructor; [ assumption | intros Hc; inv Hc; congruence ].
        * eapply preord_env_P_inj_set_rn.
          -- eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
             normalize_occurs_free. now sets.
          -- rewrite preord_val_eq. split; [ reflexivity | eassumption ].
          -- intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; left ].
          -- intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; right ].
    - (* Eproj *)
      simpl in Hrc. destruct (rc fi si brs (ic K)) as [e2 |] eqn:Hrc2; [| discriminate ]. inv Hrc.
      assert (Hpos := rc_occ_pos _ _ _ _ _ Hrc2). simpl in Hocc. inv Hun.
      cbn [rename_exp]. eapply preord_exp_proj_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + intros m w1 w2 Hlt Hw.
        eapply IHK; [ intros; eapply Hrel; lia | exact Hrc2 | exact Hbody | lia | assumption | assumption
                    | simpl in HG; lia | assumption | assumption | |].
        * eapply spine_inv_set; [ eassumption | | | assumption | | assumption ].
          -- now constructor.
          -- intros z Hz. now constructor.
          -- normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
             left. right. constructor; [ assumption | intros Hc; inv Hc; congruence ].
        * eapply preord_env_P_inj_set_rn; [ | eassumption | |].
          -- eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
             normalize_occurs_free. now sets.
          -- intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; left ].
          -- intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; right ].
    - (* Eletapp *)
      simpl in Hrc. destruct (Pos.eqb_spec f fi) as [-> | Hneq].
      + (* the call *)
        destruct ys as [| y [|]]; try discriminate.
        destruct (ic K) eqn:HK; try discriminate.
        destruct (Pos.eqb_spec x v); try discriminate. subst. inv Hrc.
        apply ic_halt in HK. subst K.
        rewrite rc_call_rename in Henv |- *.
        eapply ic_call; [ eassumption | eassumption | eassumption | | eassumption | eassumption | eassumption ].
        split; [ simpl in HG; lia | split; [ assumption |] ].
        assert (Hy : occurs_free (Eletapp v fi ft [y] (Ehalt v)) y) by (constructor; now right; left).
        eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |].
        * eapply Disjoint_Included_r; [| exact Hdisb ]. now sets.
        * eapply Disjoint_Included_r; [ eapply Dom_map_set_incl |].
          eapply Union_Disjoint_r; [| eapply Disjoint_Included_r; [| exact Hdisb ]; now sets ].
          eapply Disjoint_Included_r; [| exact Hdisb ]. now sets.
        * eapply Disjoint_Included_r; [ eapply Range_map_set_incl |].
          eapply Union_Disjoint_r; [| eapply Disjoint_Included_r; [| exact Hdisb ]; now sets ].
          eapply Disjoint_Singleton_r. intros Hc.
          destruct (Classical_Prop.classic (Dom_map σ y)) as [Hd | Hd].
          -- eapply Hdisb. constructor; [ eassumption | left; right; now eapply rn_dom ].
          -- rewrite rn_not_dom in Hc by assumption. eapply Hdisb2. constructor; eassumption.
      + (* another call *)
        destruct (rc fi si brs (ic K)) as [e2 |] eqn:Hrc2; [| discriminate ]. inv Hrc.
        assert (Hpos := rc_occ_pos _ _ _ _ _ Hrc2). simpl in Hocc. inv Hun.
        cbn [rename_exp]. eapply preord_exp_letapp_compat; [ now eauto | now eauto | now eauto | | | ].
        * eapply Henv. constructor. now left.
        * eapply preord_env_P_inj_vars; [ eassumption |]. intros z Hz. constructor. now right.
        * intros m w1 w2 Hlt Hw.
          eapply IHK; [ intros; eapply Hrel; lia | exact Hrc2 | exact Hbody | rewrite occ_list_cons in Hocc; lia
                      | assumption | assumption | simpl in HG; lia | assumption | assumption | |].
          -- eapply spine_inv_set; [ eassumption | | | assumption | | assumption ].
             ++ now constructor.
             ++ intros z Hz. now constructor.
             ++ normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq']; [ now right |].
                left. right. constructor; [ assumption | intros Hc; inv Hc; congruence ].
          -- eapply preord_env_P_inj_set_rn; [ | eassumption | |].
             ++ eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
                normalize_occurs_free. now sets.
             ++ intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; left ].
             ++ intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; right ].
    - (* Efun *)
      assert (Hnf : ~ name_in_fundefs f2 fi).
      { intros Hc. eapply Hdis2. constructor; [| now left; left; right ].
        normalize_bound_var. left. now eapply name_in_fundefs_bound_var_fundefs. }
      pose proof (ic_Efun_kept fi si brs f2 K e' Hrc Hnf) as Hkept.
      rewrite Hkept in Hrc, Hocc.
      simpl in Hrc. destruct (rc fi si brs (ic K)) as [e2 |] eqn:Hrc2; [| discriminate ]. inv Hrc.
      assert (Hpos := rc_occ_pos _ _ _ _ _ Hrc2). simpl in Hocc. inv Hun.
      cbn [rename_exp]. eapply preord_exp_fun_compat; [ now eauto | now eauto | ].
      eapply IHK; [ intros; eapply Hrel; lia | exact Hrc2 | exact Hbody | lia | assumption | assumption
                  | simpl in HG; lia | assumption | assumption | |].
      + eapply spine_inv_def_funs; [ eassumption | | | | | assumption ].
        * normalize_bound_var. intros z Hz. left. now eapply name_in_fundefs_bound_var_fundefs.
        * normalize_bound_var. now sets.
        * eapply Disjoint_Included_r; [ eapply name_in_fundefs_bound_var_fundefs |].
          eassumption.
        * intros z Hz. destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hn | Hn];
            [ now right | left; now eapply Free_Efun1 ].
      + eapply ic_def_funs_env.
        * intros; eapply Hrel; lia.
        * simpl in HG. lia.
        * assumption.
        * eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |].
          -- eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis1 ] ].
             ++ intros z Hz. now eapply Bound_Efun1.
             ++ intros z Hz. now eapply Free_Efun2.
          -- eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis2 ] ];
               [ normalize_bound_var; now sets | now sets ].
          -- eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis2 ] ];
               [ normalize_bound_var; now sets | now sets ].
        * eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
          intros z Hz. inv Hz.
          -- match goal with H : Ensembles.In _ (_ \\ _) _ |- _ => destruct H as [Hz1 Hz2] end.
             eapply Free_Efun1; [| eassumption ].
             intros Hc. apply Hz2. eapply ic_names_iff. eassumption.
          -- now eapply Free_Efun2.
    - (* Eprim_val *)
      simpl in Hrc. destruct (rc fi si brs (ic K)) as [e2 |] eqn:Hrc2; [| discriminate ]. inv Hrc.
      assert (Hpos := rc_occ_pos _ _ _ _ _ Hrc2). simpl in Hocc. inv Hun.
      cbn [rename_exp]. eapply preord_exp_prim_val_compat; [ now eauto | now eauto | ].
      intros m Hlt.
      eapply IHK; [ intros; eapply Hrel; lia | exact Hrc2 | exact Hbody | lia | assumption | assumption
                  | simpl in HG; lia | assumption | assumption | |].
      + eapply spine_inv_set; [ eassumption | | | assumption | | assumption ].
        * now constructor.
        * intros z Hz. now constructor.
        * normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
          left. constructor; [ assumption | intros Hc; inv Hc; congruence ].
      + eapply preord_env_P_inj_set_rn; [ | rewrite preord_val_eq; reflexivity | |].
        * eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. now sets.
        * intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; left ].
        * intros Hc. eapply Hdis2. constructor; [ now constructor | now left; left; left; right ].
    - (* Eprim *)
      simpl in Hrc. destruct (rc fi si brs (ic K)) as [e2 |] eqn:Hrc2; [| discriminate ]. inv Hrc.
      cbn [rename_exp]. eapply preord_exp_prim_compat; [ now eauto |].
      eapply preord_env_P_inj_vars; [ eassumption |]. intros z Hz. now eapply Free_Eprim1.
  Qed.

  Lemma Forall2_fst_map_gen (g : ctor_tag * exp -> ctor_tag * exp) (l : list (ctor_tag * exp)) :
    (forall b, fst (g b) = fst b) ->
    Forall2 (fun p p' => fst p = fst p') l (List.map g l).
  Proof. intros Hg. induction l; simpl; constructor; auto. Qed.

  Lemma nfun_Ecase_cons x c e l :
    nfun (Ecase x ((c, e) :: l)) = nfun e + nfun (Ecase x l).
  Proof. reflexivity. Qed.

  Lemma ic_correct k : ic_rel k.
  Proof.
    induction k as [k IHk] using lt_wf_rec1. intros e. revert k IHk.
    induction e using exp_ind'; intros k IHk σ rho1 rho2 Hpre Henv;
      assert (Hpre' := Hpre); destruct Hpre' as [HG [Hun Hdis]];
      assert (Hprops := inline_bound_compat cenv (nfun _) G HG); destruct Hprops.
    - (* Econstr *)
      inv Hun. cbn [ic rename_exp]. eapply preord_exp_constr_compat; [ now eauto | now eauto | | ].
      + eapply preord_env_P_inj_vars; [ eassumption |]. intros z Hz. now eapply Free_Econstr1.
      + intros m vs1 vs2 Hlt Hall. eapply IHe; [ intros; eapply IHk; lia | |].
        * eapply ic_pre_bind with (X := [set v]); [ eassumption | simpl; lia | eassumption | | | ].
          -- intros z Hz. now constructor.
          -- normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
             left. right. constructor; [ assumption | intros Hc; inv Hc; congruence ].
          -- eapply Disjoint_Singleton_r. eassumption.
        * eapply preord_env_P_inj_set_rn.
          -- eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
             cbn [ic]. normalize_occurs_free. now sets.
          -- rewrite preord_val_eq. split; [ reflexivity | eassumption ].
          -- intros Hc. eapply Hdis. constructor; [ now constructor | now left; right ].
          -- intros Hc. eapply Hdis. constructor; [ now constructor | now right ].
    - (* Ecase [] *)
      cbn [ic rename_exp]. eapply preord_exp_case_nil_compat. now eauto.
    - (* Ecase *)
      inv Hun.
      change (ic (Ecase v ((c, e) :: l))) with
          (Ecase v ((c, ic e) :: List.map (fun b => (fst b, ic (snd b))) l)) in *.
      cbn [rename_exp List.map fst snd].
      eapply preord_exp_case_cons_compat; [ now eauto | now eauto | now eauto | | | | ].
      + rewrite map_map. eapply Forall2_fst_map_gen. reflexivity.
      + eapply Henv. now constructor.
      + intros m Hlt. eapply preord_exp_post_monotonic;
          [ eapply inline_bound_mon with (L1 := nfun e); rewrite nfun_Ecase_cons; lia |].
        eapply IHe; [ intros; eapply IHk; lia | |].
        * eapply ic_pre_bind with (X := Empty_set _); [ eassumption | rewrite nfun_Ecase_cons; lia
                                                     | eassumption | | | now sets ].
          -- normalize_bound_var. now sets.
          -- normalize_occurs_free. now sets.
        * eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
          intros z Hz. now eapply Free_Ecase2.
      + eapply preord_exp_post_monotonic;
          [ eapply inline_bound_mon with (L1 := nfun (Ecase v l)); rewrite nfun_Ecase_cons; lia |].
        specialize (IHe0 k IHk σ rho1 rho2). cbn [ic rename_exp] in IHe0. eapply IHe0.
        * eapply ic_pre_bind with (X := Empty_set _); [ eassumption | rewrite nfun_Ecase_cons; lia
                                                     | eassumption | | | now sets ].
          -- normalize_bound_var. now sets.
          -- normalize_occurs_free. now sets.
        * eapply preord_env_P_inj_antimon; [ eassumption |]. intros z Hz.
          inv Hz; [ now constructor | now eapply Free_Ecase3; eapply Free_Ecase2 | ].
          eapply Free_Ecase3. eapply Free_Ecase3. eassumption.
    - (* Eproj *)
      inv Hun. cbn [ic rename_exp]. eapply preord_exp_proj_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + intros m w1 w2 Hlt Hw. eapply IHe; [ intros; eapply IHk; lia | |].
        * eapply ic_pre_bind with (X := [set v]); [ eassumption | simpl; lia | eassumption | | | ].
          -- intros z Hz. now constructor.
          -- normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
             left. right. constructor; [ assumption | intros Hc; inv Hc; congruence ].
          -- eapply Disjoint_Singleton_r. eassumption.
        * eapply preord_env_P_inj_set_rn; [ | eassumption | |].
          -- eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
             cbn [ic]. normalize_occurs_free. now sets.
          -- intros Hc. eapply Hdis. constructor; [ now constructor | now left; right ].
          -- intros Hc. eapply Hdis. constructor; [ now constructor | now right ].
    - (* Eletapp *)
      inv Hun. cbn [ic rename_exp]. eapply preord_exp_letapp_compat; [ now eauto | now eauto | now eauto | | | ].
      + eapply Henv. constructor. now left.
      + eapply preord_env_P_inj_vars; [ eassumption |]. intros z Hz. constructor. now right.
      + intros m w1 w2 Hlt Hw. eapply IHe; [ intros; eapply IHk; lia | |].
        * eapply ic_pre_bind with (X := [set x]); [ eassumption | simpl; lia | eassumption | | | ].
          -- intros z Hz. now constructor.
          -- normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right |].
             left. right. constructor; [ assumption | intros Hc; inv Hc; congruence ].
          -- eapply Disjoint_Singleton_r. eassumption.
        * eapply preord_env_P_inj_set_rn; [ | eassumption | |].
          -- eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
             cbn [ic]. normalize_occurs_free. now sets.
          -- intros Hc. eapply Hdis. constructor; [ now constructor | now left; right ].
          -- intros Hc. eapply Hdis. constructor; [ now constructor | now right ].
    - (* Efun *)
      inv Hun.
      destruct (ic_Efun f2 e) as [[f [t [s [body [brs [e' [-> [Hbody [Hocc1 [Hocc2 [Hrc Heq]]]]]]]]]]] | Heq].
      + (* the function is inlined *)
        rewrite Heq in Henv |- *.
        match goal with H : unique_bindings_fundefs (Fcons _ _ _ _ _) |- _ => assert (Hunf := H); inv H end.
        assert (Hsf : s <> f).
        { intros Hc; subst. match goal with H : ~ FromList [_] _ |- _ => apply H end. now left. }
        assert (Hfb : ~ occurs_free (Ecase s brs) f) by (eapply occ_not_free; eassumption).
        eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := S (nfun body + 1)); simpl; lia |].
        eapply preord_exp_Efun_l; [ eapply (inline_bound_compat cenv _ G); simpl in HG; lia
                                  | eapply inline_bound_Efun_l |].
        eapply ic_spine with (rhod := rho1); [ intros; eapply IHk; lia | eassumption | eassumption | eassumption
                                            | eassumption | eassumption | simpl in HG; lia | eassumption | | | ].
        * (* the body *)
          assert (Hbe : bound_var body \subset bound_var (Efun (Fcons f t [s] body Fnil) e)).
          { intros z Hz. eapply Bound_Efun1. now eapply Bound_Fcons3. }
          eapply Union_Disjoint_r; [ eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |] |].
          -- constructor. intros z0 [z Hb Hfr].
             destruct (Pos.eq_dec z s) as [-> | Hzs].
             { eapply H9. constructor; [ exact Hb | now left ]. }
             destruct (Pos.eq_dec z f) as [-> | Hzf]; [ now apply H7 |].
             eapply Hdis. constructor; [ now apply Hbe |]. left; left.
             eapply Free_Efun2. constructor; [ assumption | | now intros Hc; inv Hc | assumption ].
             intros [Hc | []]. congruence.
          -- eapply Disjoint_Included_l; [ exact Hbe | eapply Disjoint_Included_r; [| exact Hdis ]; now sets ].
          -- eapply Disjoint_Included_l; [ exact Hbe | eapply Disjoint_Included_r; [| exact Hdis ]; now sets ].
          -- eapply Disjoint_Included_r; [| exact H9 ]. intros z Hz. inv Hz. now left.
        * (* the invariant *)
          assert (Hee : bound_var e \subset bound_var (Efun (Fcons f t [s] body Fnil) e)).
          { intros z Hz. now eapply Bound_Efun2. }
          assert (Hfe : forall z, occurs_free e z -> z <> f -> occurs_free (Efun (Fcons f t [s] body Fnil) e) z).
          { intros z Hz Hzf. eapply Free_Efun1; [| eassumption ]. intros Hc. inv Hc; [ inv H; congruence | inv H ]. }
          assert (Hfbv : ~ bound_var e f).
          { intros Hc. eapply H3. constructor; [ eassumption | now eapply Bound_Fcons1; left ]. }
          split; [ rewrite def_funs_eq; [ reflexivity | now left ] |].
          split.
          { intros y Hy Hys. rewrite def_funs_neq; [ reflexivity |].
            intros Hc. inv Hc; [ inv H; contradiction | inv H ]. }
          split; [ assumption |].
          split; [| split ].
          -- constructor. intros z0 [z Hb Hfr]. destruct (Pos.eq_dec z f) as [-> | Hzf]; [ now apply Hfbv |].
             eapply Hdis. constructor; [ now apply Hee | left; left; now apply Hfe ].
          -- eapply Union_Disjoint_r; [ eapply Union_Disjoint_r; [ eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |] |] |].
             ++ eapply Disjoint_Included_l; [ exact Hee | eapply Disjoint_Included_r; [| exact Hdis ]; now sets ].
             ++ eapply Disjoint_Included_l; [ exact Hee | eapply Disjoint_Included_r; [| exact Hdis ]; now sets ].
             ++ eapply Disjoint_Singleton_r. assumption.
             ++ constructor. intros z0 [z Hb [Hfr Hzs]].
                assert (Hzf : z <> f) by (intros ->; now apply Hfb).
                rewrite <- Hbody in Hfr. eapply (proj1 ic_fv) in Hfr; [| assumption ].
                eapply Hdis. constructor; [ now apply Hee |]. left; left.
                eapply Free_Efun2. constructor; [ assumption | | now intros Hc; inv Hc | assumption ].
                intros [Hc | []]. subst. apply Hzs. reflexivity.
             ++ eapply Disjoint_Included_r; [| exact H3 ]. intros z Hz. now eapply Bound_Fcons3.
          -- constructor. intros z0 [z Hb Hfr]. destruct (Pos.eq_dec z f) as [-> | Hzf]; [ now apply H7 |].
             eapply Hdis. constructor; [ eapply Bound_Efun1; now eapply Bound_Fcons3 | left; left; now apply Hfe ].
        * eapply preord_env_P_inj_def_funs_neq_l; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
          eapply Disjoint_Included_r with (s2 := [set f]).
          { intros z Hz. destruct Hz as [z Hz | z Hz]; [ exact Hz | inv Hz ]. }
          eapply Disjoint_Singleton_r. eapply occ_not_free. eapply rc_occ; eassumption.
      + (* the functions are kept *)
        rewrite Heq in Henv |- *. cbn [rename_exp].
        eapply preord_exp_fun_compat; [ now eauto | now eauto | ].
        eapply preord_exp_post_monotonic; [ eapply inline_bound_mon with (L1 := nfun e); simpl; lia |].
        eapply IHe; [ intros; eapply IHk; lia | |].
        * eapply ic_pre_bind with (X := name_in_fundefs f2); [ eassumption | simpl; lia | eassumption | | | ].
          -- intros z Hz. now eapply Bound_Efun2.
          -- intros z Hz. destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hn | Hn];
               [ now right | left; now eapply Free_Efun1 ].
          -- eapply Disjoint_Included_r; [ eapply name_in_fundefs_bound_var_fundefs | eassumption ].
        * eapply ic_def_funs_env.
          -- intros; eapply IHk; lia.
          -- simpl in HG. lia.
          -- assumption.
          -- eapply Union_Disjoint_r; [ eapply Union_Disjoint_r |].
             ++ eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis ] ].
                ** intros z Hz. now eapply Bound_Efun1.
                ** intros z Hz. left; left. now eapply Free_Efun2.
             ++ eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis ] ];
                  [ intros z Hz; now eapply Bound_Efun1 | now sets ].
             ++ eapply Disjoint_Included_l; [| eapply Disjoint_Included_r; [| exact Hdis ] ];
                  [ intros z Hz; now eapply Bound_Efun1 | now sets ].
          -- eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
             intros z Hz. inv Hz.
             ++ match goal with H : Ensembles.In _ (_ \\ _) _ |- _ => destruct H as [Hz1 Hz2] end.
                eapply Free_Efun1; [| eassumption ].
                intros Hc. apply Hz2. eapply ic_names_iff. eassumption.
             ++ now eapply Free_Efun2.
    - (* Eapp *)
      cbn [ic rename_exp]. eapply preord_exp_app_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + eapply preord_env_P_inj_vars; [ eassumption |]. intros z Hz. now constructor.
    - (* Eprim_val *)
      inv Hun. cbn [ic rename_exp]. eapply preord_exp_prim_val_compat; [ now eauto | now eauto | ].
      intros m Hlt. eapply IHe; [ intros; eapply IHk; lia | |].
      + eapply ic_pre_bind with (X := [set v]); [ eassumption | simpl; lia | eassumption | | | ].
        * intros z Hz. now constructor.
        * normalize_occurs_free. intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |].
          left. constructor; [ assumption | intros Hc; inv Hc; congruence ].
        * eapply Disjoint_Singleton_r. eassumption.
      + eapply preord_env_P_inj_set_rn; [ | rewrite preord_val_eq; reflexivity | |].
        * eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].
          cbn [ic]. normalize_occurs_free. now sets.
        * intros Hc. eapply Hdis. constructor; [ now constructor | now left; right ].
        * intros Hc. eapply Hdis. constructor; [ now constructor | now right ].
    - (* Eprim *)
      cbn [ic rename_exp]. eapply preord_exp_prim_compat; [ now eauto |].
      eapply preord_env_P_inj_vars; [ eassumption |]. intros z Hz. now eapply Free_Eprim1.
    - (* Ehalt *)
      cbn [ic rename_exp]. eapply preord_exp_halt_compat; [ now eauto | now eauto | ].
      eapply Henv. now constructor.
  Qed.

End ICSem.

Lemma Dom_map_empty_var : Dom_map (M.empty var) <--> Empty_set var.
Proof. split; intros z Hz; [ destruct Hz as [w Hw]; rewrite M.gempty in Hw; discriminate | inv Hz ]. Qed.

Lemma Range_map_empty_var : Range_map (M.empty var) <--> Empty_set var.
Proof. split; intros z Hz; [ destruct Hz as [w Hw]; rewrite M.gempty in Hw; discriminate | inv Hz ]. Qed.

Theorem inline_case_correct_top cenv e :
  well_scoped e ->
  well_scoped (ic e) /\
  occurs_free (ic e) \subset occurs_free e /\
  bound_var (ic e) \subset bound_var e /\
  (forall k rho1 rho2,
      preord_env_P cenv (inline_bound (nfun e) (nfun e)) (occurs_free e) k rho1 rho2 ->
      preord_exp cenv (inline_bound (nfun e) (nfun e)) (inline_bound (nfun e) (nfun e)) k
                 (e, rho1) (ic e, rho2)).
Proof.
  intros [Hun Hdis].
  assert (Hfv : occurs_free (ic e) \subset occurs_free e) by (intros z Hz; eapply (proj1 ic_fv); eassumption).
  split; [ split |].
  - now apply ic_ub.
  - eapply Disjoint_Included; [ eassumption | eapply ic_bv_exp | eassumption ].
  - split; [ assumption | split; [ apply ic_bv_exp |] ].
    intros k rho1 rho2 Henv.
    rewrite <- (proj1 rename_exp_empty (ic e)).
    eapply ic_correct.
    + split; [ lia | split; [ assumption |] ].
      rewrite Dom_map_empty_var, Range_map_empty_var. now rewrite !Union_Empty_set_neut_r.
    + intros z Hz. unfold rn. rewrite M.gempty. eapply Henv. now apply Hfv.
Qed.
