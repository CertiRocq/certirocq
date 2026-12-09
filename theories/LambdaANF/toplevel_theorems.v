
From Stdlib Require Import NArith.BinNat Relations.Relations MSets.MSets MSets.MSetRBT
        Lists.List micromega.Lia Sets.Ensembles.

Require Import LambdaANF.term LambdaANF.eval LambdaANF.term_util LambdaANF.identifiers LambdaANF.ctx LambdaANF.set_util
        LambdaANF.Ensembles_util LambdaANF.List_util LambdaANF.size_cps LambdaANF.tactics LambdaANF.relations LambdaANF.rel_comp
        LambdaANF.uncurry LambdaANF.bounds LambdaANF.shrink_cps LambdaANF.shrink_cps_toplevel
        LambdaANF.closure_conversion LambdaANF.closure_conversion_util LambdaANF.hoisting
        LambdaANF.lambda_lifting LambdaANF.lambda_lifting_correct LambdaANF.uncurry_correct
        LambdaANF.dead_param_elim LambdaANF.dead_param_elim_correct.
Require Export LambdaANF.logical_relations LambdaANF.logical_relations_cc LambdaANF.alpha_conv
        LambdaANF.inline_letapp LambdaANF.inline LambdaANF.inline_correct LambdaANF.algebra LambdaANF.state.
Require Import Common.compM.
Require Import compcert.lib.Coqlib.

Import ListNotations.

Close Scope Z_scope.



Section ToplevelTheorems.

  Context (cenv : ctor_env).
  Context (clo_tag : ctor_tag).
  Context (clo_itag : ind_tag).

  (** Conditions on the identifiers of a program and its pool of identifiers: none, or
      the bound variables and the pool are above [z] *)

  Definition any (e : exp) (c : comp_data) : Prop := True.

  Definition above (z : var) (e : exp) (c : comp_data) : Prop :=
    (forall x, x \in bound_var e -> z < x) /\ z < state.next_var c.

  (* New bound variables taken from the pool are above [z] *)
  Lemma above_fresh z e c e' c' :
    bound_var e' \subset bound_var e :|: (fun x => state.next_var c <= x) ->
    state.next_var c <= state.next_var c' ->
    above z e c -> above z e' c'.
  Proof.
    intros Hsub Hle [Hbv Hnv]. split; [| zify; lia ].
    intros x Hin. eapply Hsub in Hin. inv Hin; [ now eauto |].
    unfold Ensembles.In in *. zify; lia.
  Qed.

  Lemma above_subset z e e' c :
    bound_var e' \subset bound_var e -> above z e c -> above z e' c.
  Proof.
    intros Hsub Ha. eapply above_fresh; [| | eassumption ]. now sets. reflexivity.
  Qed.

  (** Correctness spec for (composition of) "identity" transformations *)

  Definition correct (Pre Post : exp -> comp_data -> Prop)
             (trans :  exp -> comp_data -> error exp * comp_data) :=
    forall e c,
      well_scoped e ->                                            (* src is well-scoped *)
      max_var e 1 < state.next_var c ->                           (* the pool of identifiers is fresh *)
      Pre e c ->                                                  (* the condition on the identifiers of the src *)
      exists (e' : exp) (c' : state.comp_data),
        trans e c = (Ret e', c') /\                               (* the transformation successfully terminates *)
        well_scoped e' /\                                         (* trg is well-scoped *)
        max_var e' 1 < state.next_var c' /\                       (* the pool of identifiers is fresh for the target *)
        Post e' c' /\                                             (* the condition on the identifiers of the trg *)
        exists n, preord_exp_n cenv preserves_fv (post_prop cenv) n e e'. (* src and trg are in the logical relation  *)

  (** Correctness spec for closure conversion tranformations *)

  Definition correct_cc (Pre Post : exp -> comp_data -> Prop)
             (trans : exp -> comp_data ->  error exp * comp_data) :=
    forall e c,
      well_scoped e ->                                            (* src is well-scoped *)
      max_var e 1 < state.next_var c ->                           (* the pool of identifiers is fresh *)
      Pre e c ->                                                  (* the condition on the identifiers of the src *)
      exists (e' : exp) (c' : state.comp_data),
        trans e c = (Ret e', c') /\                               (* the transformation successfully terminates *)
        well_scoped e' /\                                         (* trg is well-scoped *)
        max_var e' 1 < state.next_var c' /\                       (* the pool of identifiers is fresh for the target *)
        Post e' c' /\                                             (* the condition on the identifiers of the trg *)
        exists n m,  R_n_exp cenv clo_tag preserves_fv (post_prop cenv) (* src and trg are in the logical relation  *)
                             (simple_bound 0) (simple_bound 0) n m e e'.



Section Inline.

 Lemma inline_correct St IH e d st c z :
   well_scoped e ->
   exists (e' : exp) (c' : state.comp_data) click,
     inline_top' St IH z d st e c = (Ret e', c', click) /\
     preserves_fv e e' /\
     well_scoped e' /\
     max_var e' 1 < state.next_var c' /\
     (forall (k : nat) (rho1 rho2 : env),
         preord_env_P cenv (inline_bound d d) (occurs_free e) k rho1 rho2 ->
         preord_exp cenv (inline_bound d d) (inline_bound d d) k (e, rho1) (e', rho2)) /\
     above z e' c'.
 Proof.
   intros H.
   edestruct inline_correct_top with (P1 := fun L => inline_bound L d)
                                     (PG := inline_bound d d).
   - intros. eapply inline_bound_compat. eassumption.
   - intros. eapply inline_bound_post_Eapp_l.
   - intros. eapply inline_bound_remove_steps_letapp.
   - intros. rewrite Nat.add_comm. eapply inline_bound_remove_steps_letapp_OOT.
   - reflexivity.
   - intro; intros. exact H0.
   - eapply H.
   - eapply H.
   - destructAll. do 3 eexists. split. eassumption.
     split. eassumption. split.
     split; eassumption. split. eassumption.
     split. eassumption.
     split; eassumption.
 Qed.


 (* A round whose new names start at [nv], above the free variables *)
 Lemma inline_correct_at St IH e d st c nv :
   well_scoped e ->
   (forall x, x \in occurs_free e -> x < nv) ->
   exists (e' : exp) (c' : state.comp_data) click,
     inline_top_at St IH nv d st e c = (Ret e', c', click) /\
     preserves_fv e e' /\
     well_scoped e' /\
     max_var e' 1 < state.next_var c' /\
     (forall (k : nat) (rho1 rho2 : env),
         preord_env_P cenv (inline_bound d d) (occurs_free e) k rho1 rho2 ->
         preord_exp cenv (inline_bound d d) (inline_bound d d) k (e, rho1) (e', rho2)) /\
     (forall x, x \in bound_var e' -> nv <= x) /\
     nv <= state.next_var c'.
 Proof.
   intros H Hnv.
   edestruct inline_correct_top_at with (P1 := fun L => inline_bound L d)
                                        (PG := inline_bound d d).
   - intros. eapply inline_bound_compat. eassumption.
   - intros. eapply inline_bound_post_Eapp_l.
   - intros. eapply inline_bound_remove_steps_letapp.
   - intros. rewrite Nat.add_comm. eapply inline_bound_remove_steps_letapp_OOT.
   - reflexivity.
   - intro; intros. exact H0.
   - eapply H.
   - eapply H.
   - exact Hnv.
   - destructAll. do 3 eexists. split. eassumption.
     split. eassumption. split.
     split; eassumption. split. eassumption.
     split. eassumption.
     split; eassumption.
 Qed.

 (* A round that keeps the binders of [e] and takes the names of the copies of the inlined
    bodies from the pool, which is above the variables of [e] *)
 Lemma inline_correct_keep St IH e d st c :
   well_scoped e ->
   max_var e 1 < state.next_var c ->
   exists (e' : exp) (c' : state.comp_data) click,
     inline_top_keep St IH d st e c = (Ret e', c', click) /\
     preserves_fv e e' /\
     well_scoped e' /\
     max_var e' 1 < state.next_var c' /\
     (forall (k : nat) (rho1 rho2 : env),
         preord_env_P cenv (inline_bound d d) (occurs_free e) k rho1 rho2 ->
         preord_exp cenv (inline_bound d d) (inline_bound d d) k (e, rho1) (e', rho2)) /\
     bound_var e' \subset bound_var e :|: Range (state.next_var c) (state.next_var c') /\
     state.next_var c <= state.next_var c'.
 Proof.
   intros H Hmax.
   edestruct inline_correct_top_keep with (P1 := fun L => inline_bound L d)
                                          (PG := inline_bound d d).
   - intros. eapply inline_bound_compat. eassumption.
   - intros. eapply inline_bound_post_Eapp_l.
   - intros. eapply inline_bound_remove_steps_letapp.
   - intros. rewrite Nat.add_comm. eapply inline_bound_remove_steps_letapp_OOT.
   - reflexivity.
   - intro; intros. exact H0.
   - eapply H.
   - eapply H.
   - exact Hmax.
   - destructAll. do 3 eexists. split. eassumption.
     split. eassumption. split.
     split; eassumption. split. eassumption.
     split. eassumption.
     split; eassumption.
 Qed.

 Corollary inline_correct_cor P St IH d st z :
   correct P (above z) (inline_top St IH z d st).
 Proof.
   intro; intros.
   edestruct inline_correct; eauto. destructAll.
   do 2 eexists. split.

   unfold inline_top. rewrite H2. reflexivity.
   repeat (split; [ eassumption | ]).
   eexists. econstructor. now eauto. eassumption.
   split.
   unfold inline_bound_top. eapply inline_bound_compat. lia.
   eapply post_upper_bound_div; eapply inline_bound_post_upper_bound.
 Qed.


 (* A round that keeps the binders keeps them above [z] *)
 Corollary inline_keep_cor St IH d st z :
   correct (above z) (above z) (inline_keep St IH d st).
 Proof.
   intros e c Hws Hmax Habove.
   edestruct (inline_correct_keep St IH e d st c Hws Hmax)
     as (e' & c' & click & Heq & Hfv & Hws' & Hmax' & Hsem & Hbv & Hle).
   exists e', c'. split.
   { unfold inline_keep. rewrite Heq. reflexivity. }
   split; [ exact Hws' |]. split; [ exact Hmax' |]. split.
   { eapply above_fresh; [| exact Hle | exact Habove ].
     eapply Included_trans; [ exact Hbv |]. apply Included_Union_compat; [ reflexivity |].
     intros x [Hx _]. exact Hx. }
   eexists. econstructor. now eauto. eassumption.
   split.
   unfold inline_bound_top. eapply inline_bound_compat. lia.
   eapply post_upper_bound_div; eapply inline_bound_post_upper_bound.
 Qed.

 Corollary inline_uncurry_cor P x n m :
   correct P (above x) (inline_uncurry x n m).
 Proof.
   intro; intros.
   edestruct inline_correct; eauto. destructAll.
   do 2 eexists. split.

   unfold inline_uncurry, inline_top. rewrite H2. reflexivity.
   repeat (split; [ eassumption | ]).
   eexists. econstructor. now eauto. eassumption.
   split.
   unfold inline_bound_top. eapply inline_bound_compat. lia.
   eapply post_upper_bound_div; eapply inline_bound_post_upper_bound.
 Qed.


End Inline.


Section LambdaLift.

  Lemma lambda_lift_correct e c k l b :
   well_scoped e ->
   max_var e 1 < state.next_var c ->
   exists (e' : exp) (c' : state.comp_data),
     lambda_lift k l b e c = (Ret e', c') /\
     max_var e' 1 < state.next_var c' /\
     preserves_fv e e' /\
     well_scoped e'  /\
     (forall (k : nat) (rho1 rho2 : env),
         preord_env_P cenv (ll_bound 0) (occurs_free e) k rho1 rho2 ->
         binding_in_map (occurs_free e) rho1 ->
         preord_exp cenv (ll_bound 0) (ll_bound 0) k (e, rho1) (e', rho2)) /\
     (forall z, above z e c -> above z e' c').
  Proof.
    intros.
    edestruct lambda_lift_correct_top with (P1 := ll_bound)
                                           (PG := ll_bound 0).
    - intros. eapply ll_bound_compat.
    - intros. eapply ll_bound_compat.
      exact (M.empty _). exact 0%nat.
    - eapply ll_bound_mon. lia.
    - intros. eapply ll_bound_local_steps; eauto.
    - intros. eapply ll_bound_local_app.
    - intros. eapply ll_bound_local_steps_let_app; eauto.
    - intros. eapply ll_bound_local_steps_let_app_OOT; eauto.
    - intros. eapply ll_bound_local_steps_app; eauto.
    - intros. eapply ll_bound_ctx_r; eauto.
    - eapply H.
    - eassumption.
    - eapply H.
    - destructAll. do 2 eexists. split. eassumption.
      split. eassumption.
      split. eassumption. split.
      split; eassumption.
      split. eassumption.
      intros z. eapply above_fresh; eassumption.
  Qed.

  Corollary lambda_lift_correct_corr k l b z :
    correct (above z) (above z) (lambda_lift k l b).
  Proof.
    intro; intros.
    edestruct lambda_lift_correct; eauto. destructAll.
    do 2 eexists. repeat (split; [ eassumption | ]).
    split. now eauto.
    eexists. econstructor. now eauto. eassumption. split.
    eapply ll_bound_compat. eapply post_upper_bound_div; eapply simple_bound_post_upper_bound.
  Qed.



End LambdaLift.


Section CCHoist.


  Lemma closure_conversion_hoist_correct z :
    correct_cc (above z) (above z) (closure_conversion_hoist clo_tag clo_itag).
  Proof.
    intros e c Hws Hmvar Habove.
    edestruct closure_conversion_correct.exp_closure_conv_correct
      with (boundL := simple_bound) (boundG := simple_bound 0).
    (* CC bounds *)
    - eapply simple_bound_compat.
    - eapply Hpost_locals_r.
    - eapply Hpost_locals_l.
    - eapply Hpost_locals_l0.
    - eapply HOOT.
    - eapply HPost_letapp_cc.
    - eapply HPost_letapp_OOT_cc.
    - eapply bounds.HPost_app.
    - eapply Hbase.
    (* scoping *)
    - eapply Hws.
    - eapply Hws.
    - eassumption.
    - destructAll.

      edestruct (exp_hoist x) as [e' m] eqn:Hhoist.

      edestruct exp_hoist_correct_top with
          (e := x)
          (P1 := fun n =>  hoisting_bound n m)
          (P2 := hoisting_bound m m)
          (PG := hoisting_bound m m).

      (* Hoisting bounds *)
      + intros. eapply hoisting_bound_compat. eassumption.
      + intros. eapply hoisting_bound_mon. eassumption.
      + intros. eapply hoisting_bound_post_Efun_l.
      + intros. eapply hoisting_bound_post_Efun_r. eassumption.
      + eapply hoisting_bound_compat; eauto.
      + intros. eapply hoisting_bound_mon. eassumption.
      + reflexivity.
      (* scoping *)
      + easy.
      + eapply Disjoint_sym. eassumption.
      + eassumption.
      + eassumption.
      + destructAll. do 2 eexists. split; [| split; [| split; [| split ] ] ].
        * unfold closure_conversion_hoist. rewrite H. rewrite Hhoist. simpl. reflexivity.
        * split. eassumption. sets.
        * eapply Pos.le_lt_trans; [| eassumption ].
          eapply dead_param_elim_correct.max_var_le. eapply Included_Union_compat. eassumption. eassumption.
        * eapply above_fresh; [| eassumption | eassumption ].
          eapply Included_trans; eassumption.
        * do 2 eexists. econstructor. split.
          ++ eapply preord_exp_n_refl.
             clear; firstorder.
             split. eapply simple_bound_compat. eapply post_upper_bound_div; eapply simple_bound_post_upper_bound.
          ++ eexists. split. split.
             2:{ eassumption. }
             2:{ econstructor. intros. eapply H8. eassumption.
                 eassumption.
                 split. eapply hoisting_bound_compat. lia.
                 eapply post_upper_bound_div; eapply hoisting_bound_post_upper_bound. }
             intros. eassumption.
  Qed.

End CCHoist.

Section Shrink.

  Lemma shrink_top_correct e e' m :
    well_scoped e ->
    shrink_top e = (e', m) ->
    exists m,
      well_scoped e' /\
      occurs_free e' \subset occurs_free e /\
      bound_var e' \subset bound_var e /\
      preord_exp_n cenv preserves_fv (post_prop cenv) m e e'.
  Proof.
    intros.
    intros. intros.
    assert (Hs := shrink_corresp_top cenv (fun L => inline_bound L 1) (inline_bound 1 1)).
    inv H.

    assert (Ha : let (e', n) := shrink_top e in
                 (exists m : nat,
                     (m >= n)%nat /\
                     preord_exp_n cenv preserves_fv (post_prop cenv) m e e') /\
                 unique_bindings e' /\
                 Disjoint var (occurs_free e') (bound_var e') /\
                 occurs_free e' \subset occurs_free e /\ bound_var e' \subset bound_var e).
    { eapply Hs.

      - intros. eapply inline_bound_compat. eassumption.
      - intros. eapply inline_bound_compat. lia.
      - intros. eapply inline_bound_post_Eapp_l.
      - eapply inline_bound_remove_steps_letapp.
      - assert (Hs' := inline_bound_remove_steps_letapp_OOT cenv 0 0 1).
        eassumption.
      - eapply inline_bound_ctx1.
      - eapply inline_bound_Ecase.
      - eapply inline_bound_post_upper_bound.
      - eapply inline_bound_post_upper_bound.
      - eassumption.
      - eassumption. }

    rewrite H0 in Ha. destructAll. eexists. split.
    split. eassumption. sets.
    eauto.
  Qed.


  Lemma shrink_top_with_correct fvs f e e' m :
    well_scoped e ->
    List.NoDup fvs ->
    occurs_free e \subset FromList fvs ->
    Disjoint var (FromList fvs) (bound_var e) ->
    ~ f \in FromList fvs ->
    ~ f \in bound_var e ->
    shrink_top_with fvs f e = (e', m) ->
    exists m,
      well_scoped e' /\
      occurs_free e' \subset occurs_free e /\
      bound_var e' \subset bound_var e /\
      preord_exp_n cenv preserves_fv (post_prop cenv) m e e'.
  Proof.
    intros Hws Hnd Hfv Hfvb Hf Hfb Hres.
    assert (Hs := shrink_corresp_top_with cenv (fun L => inline_bound L 1) (inline_bound 1 1)).
    inv Hws.

    assert (Ha : let (e', n) := shrink_top_with fvs f e in
                 (exists m : nat,
                     (m >= n)%nat /\
                     preord_exp_n cenv preserves_fv (post_prop cenv) m e e') /\
                 unique_bindings e' /\
                 Disjoint var (occurs_free e') (bound_var e') /\
                 occurs_free e' \subset occurs_free e /\ bound_var e' \subset bound_var e).
    { eapply Hs.
      - intros. eapply inline_bound_compat. eassumption.
      - intros. eapply inline_bound_compat. lia.
      - intros. eapply inline_bound_post_Eapp_l.
      - eapply inline_bound_remove_steps_letapp.
      - assert (Hs' := inline_bound_remove_steps_letapp_OOT cenv 0 0 1).
        eassumption.
      - eapply inline_bound_ctx1.
      - eapply inline_bound_Ecase.
      - eapply inline_bound_post_upper_bound.
      - eapply inline_bound_post_upper_bound.
      - eassumption.
      - eassumption.
      - eassumption.
      - eassumption.
      - eassumption.
      - eassumption.
      - eassumption. }

    rewrite Hres in Ha. destructAll. eexists. split.
    split. eassumption. sets.
    eauto.
  Qed.

  (* [P] is any condition that holds with fewer bound variables *)
  Corollary shrink_err_correct P :
    (forall e e' c, bound_var e' \subset bound_var e -> P e c -> P e' c) ->
    correct P P shrink_err.
  Proof.
    intros HP. intro; intros.
    destruct (shrink_top e) eqn:Hres.
    exists e0, c.
    edestruct shrink_top_correct; eauto. destructAll.
    eexists.
    unfold shrink_err.
    unfold shrink_err. rewrite Hres. reflexivity.
    split; [| split ]; eauto.

    eapply Pos.le_lt_trans. eapply max_var_le. 2: eassumption.

    sets.
  Qed.


End Shrink.

Section InlineLoop.


  (* The free variables [fvs] of the first program, which every round keeps or removes;
     they stay below the pool *)
  Lemma inline_loop_aux_correct St IH z fvs n d st :
    List.NoDup fvs ->
    correct (fun e c => above z e c /\ occurs_free e \subset FromList fvs /\
                        Disjoint var (FromList fvs) (bound_var e) /\
                        (forall x, x \in FromList fvs -> x < state.next_var c))
            (above z) (inline_loop_aux St IH n fvs d st).
  Proof.
    intros Hnd. induction n; intros e c Hws Hmax [Habove [Hfv [Hdisj Hfvs]]].
    - simpl. do 2 eexists.
      split. reflexivity.
      split. eassumption. split. eassumption.
      split. eassumption.
      eexists. eapply preord_exp_n_refl.
      intros. unfold preserves_fv. sets.
      split. eapply simple_bound_compat. eapply post_upper_bound_div; eapply simple_bound_post_upper_bound.
    - simpl.
      edestruct inline_correct_keep with (e := e) (c := c) (st := st) (d := d) (St := St) (IH := IH)
        as (e1 & c1 & click & Heq & Hpres & Hws1 & Hmax1 & Hrel1 & Hbv1 & Hnv1);
        [ eassumption | eassumption |].
      rewrite Heq.
      destruct (shrink_top_with fvs (state.next_var c1) e1) as [e2 m] eqn:Hshrink.
      assert (Hdisj1 : Disjoint var (FromList fvs) (bound_var e1)).
      { eapply Disjoint_Included_r. eassumption. eapply Union_Disjoint_r. eassumption.
        constructor. intros x Hx. inv Hx. eapply Hfvs in H. unfold Ensembles.In, Range in H0. zify. lia. }
      edestruct shrink_top_with_correct with (e := e1) as (m' & Hws2 & Hfv2 & Hbv2 & Hrel2);
        [ eassumption | eassumption | | eassumption | | | exact Hshrink | ].
      { eapply Included_trans. eassumption. eassumption. }
      { intros Hc. eapply Hfvs in Hc. zify. lia. }
      { intros Hc. eapply bound_var_leq_max_var with (y := 1%positive) in Hc. zify. lia. }
      assert (Hmax2 : max_var e2 1 < state.next_var c1).
      { eapply Pos.le_lt_trans. eapply max_var_le. 2: eassumption. sets. }
      assert (Habove2 : above z e2 c1).
      { eapply above_subset. eassumption. eapply above_fresh; [| eassumption | eassumption ].
        eapply Included_trans. eassumption. eapply Included_Union_compat. reflexivity.
        intros x Hx. unfold Ensembles.In, Range in *. zify. lia. }
      assert (Hstep : preord_exp_n cenv preserves_fv (post_prop cenv) 1 e e1).
      { econstructor 1. now eauto. eassumption.
        split. eapply inline_bound_compat. lia.
        eapply post_upper_bound_div; eapply inline_bound_post_upper_bound. }
      destruct click.
      + edestruct (IHn e2 c1) as (e3 & c3 & Heq3 & Hws3 & Hmax3 & Habove3 & n3 & Hrel3);
          [ eassumption | eassumption | |].
        { split. eassumption. split; [| split ].
          - eapply Included_trans. eassumption. eapply Included_trans; eassumption.
          - eapply Disjoint_Included_r. eassumption. eassumption.
          - intros x Hx. eapply Hfvs in Hx. zify. lia. }
        do 2 eexists. split. simpl. eassumption.
        split. eassumption. split. eassumption. split. eassumption.
        eexists. econstructor 2. eassumption. econstructor 2. eassumption. eassumption.
      + do 2 eexists. split. reflexivity.
        split. eassumption. split. eassumption. split. eassumption.
        eexists. econstructor 2. eassumption. eassumption.
  Qed.

  Lemma inline_loop_correct z bound d :
    correct (above z) (above z) (inline_shrink_loop z bound d).
  Proof.
    intros e c Hws Hmax Habove. unfold inline_shrink_loop, inline_loop.
    eapply inline_loop_aux_correct; [ | exact Hws | exact Hmax | ].
    - eapply NoDupA_NoDup. eapply PS.elements_spec2w.
    - split. eassumption. split; [| split ].
      + rewrite <- FromSet_elements. rewrite <- exp_fv_correct. sets.
      + rewrite <- FromSet_elements. rewrite <- exp_fv_correct. destruct Hws. sets.
      + intros x Hx. eapply FromSet_elements in Hx. rewrite <- exp_fv_correct in Hx.
        eapply occurs_free_leq_max_var with (y := 1%positive) in Hx. zify. lia.
  Qed.

End InlineLoop.

Section Uncurry.

  Lemma uncurry_top_correct cps e c :
   well_scoped e ->
   max_var e 1 < state.next_var c ->
   exists (e' : exp) (c' : state.comp_data),
     uncurry_top cps e c = (Ret e', c') /\
     max_var e' 1 < state.next_var c' /\
     preserves_fv e e' /\
     well_scoped e'  /\
     (forall (k : nat) (rho1 rho2 : env),
         preord_env_P cenv (simple_bound 0) (occurs_free e) k rho1 rho2 ->
         binding_in_map (occurs_free e) rho1 ->
         preord_exp cenv (simple_bound 0) (simple_bound 0) k (e, rho1) (e', rho2)).
  Proof.
    intros [Huniq Hdis] Hmax.
    specialize (simple_bound_compat cenv 0) as Hprops.
    destruct (simple_bound_compat cenv 0).
    edestruct uncurry_top_correct with (Post := simple_bound 0)
                                        (PostG := simple_bound 0); try eassumption.
    - eapply Hpost_curry.
    - eapply Hpost_idemp.
    - eapply Hpost_idemp.
    - destructAll.
      do 2 eexists.
      repeat split; try eassumption.
      + eapply H1.
      + intros; eapply H4; assumption.
  Qed.

  Corollary uncurry_top_correct_corr cps :
    correct any any (uncurry_top cps).
  Proof.
    intros e c Hscope Hmax _.
    edestruct uncurry_top_correct; eauto. destructAll.
    do 2 eexists. repeat (split; [ eassumption | ]).
    split. exact I.
    eexists.
    econstructor; try eassumption. split.
    eapply simple_bound_compat. eapply post_upper_bound_div; eapply simple_bound_post_upper_bound.
  Qed.

End Uncurry.


Section DPE.

  Lemma DPE_correct e c :
    well_scoped e ->
    max_var e 1 < state.next_var c ->
    exists (e' : exp) (c' : state.comp_data),
      DPE e c = (Ret e', c') /\
      max_var e' 1 < state.next_var c' /\
      preserves_fv e e' /\
      well_scoped e'  /\
      (forall (k : nat) (rho1 rho2 : env),
          preord_env_P cenv (ll_bound 0) (occurs_free e) k rho1 rho2 ->
          binding_in_map (occurs_free e) rho1 ->
          preord_exp cenv (simple_bound 0) (simple_bound 0) k (e, rho1) (e', rho2)) /\
      (forall z, above z e c -> above z e' c').
  Proof.
    intros.
    edestruct DPE_correct_top with (PL := simple_bound 0)
                                   (PG := simple_bound 0).
    - intros. eapply simple_bound_compat.
    - eapply H.
    - eassumption.
    - eapply H.
    - destructAll. do 2 eexists. split. eassumption.
      split. eassumption.
      split. eassumption. split.
      split; eassumption.
      split. eassumption.
      intros z. eapply above_fresh.
      eapply Included_trans. eassumption. now sets.
      rewrite H8. reflexivity.
  Qed.

  Corollary DPE_correct_corr z :
    correct (above z) (above z) DPE.
  Proof.
    intro; intros.
    edestruct DPE_correct; eauto. destructAll.
    do 2 eexists. repeat (split; [ eassumption | ]).
    split. now eauto.
    eexists. econstructor. now eauto. eassumption. split.
    eapply simple_bound_compat. eapply post_upper_bound_div; eapply simple_bound_post_upper_bound.
  Qed.

End DPE.

End ToplevelTheorems.

Require Import ExtLib.Structures.Monad LambdaANF.toplevel.
Require Import LambdaANF.merge_dup_funs LambdaANF.merge_dup_funs_correct.
Require Import LambdaANF.case_inline_correct LambdaANF.lift_literals_correct LambdaANF.eta_rec_correct
        LambdaANF.specialize_correct LambdaANF.div_bound LambdaANF.unthunk LambdaANF.unthunk_correct
        LambdaANF.eta_rec LambdaANF.sink_correct LambdaANF.apply_n LambdaANF.apply_rel
        LambdaANF.apply_n_correct LambdaANF.apply_link.
Import MonadNotation.


Section Compose.

  Context (cenv : ctor_env).

  Transparent bind.

  Lemma correct_compose P Q R (t1 t2 : anf_trans) :
    correct cenv P Q t1 ->
    correct cenv Q R t2 ->
    correct cenv P R (fun e => e <- t1 e;; t2 e).
  Proof.
    intros Ht1 Ht2. intro; intros.
    edestruct Ht1; eauto. destructAll.
    edestruct Ht2. eapply H3. eassumption. eassumption. destructAll.
    do 2 eexists. split; [| split; [| split; [| split ]]].
    - simpl. unfold bind; cbn.
      rewrite H2. rewrite H7. reflexivity.
    - eassumption.
    - assumption.
    - assumption.
    - eexists. econstructor 2; eauto.
  Qed.


  Lemma correct_cc_compose_l P Q R (t1 t2 : anf_trans) :
    correct cenv P Q t1 ->
    correct_cc cenv clo_tag Q R t2 ->
    correct_cc cenv clo_tag P R (fun e => e <- t1 e;; t2 e).
  Proof.
    intros Ht1 Ht2. intro; intros.
    edestruct Ht1; eauto. destructAll.
    edestruct Ht2. eapply H3. eassumption. eassumption. destructAll.
    do 2 eexists. split; [| split; [| split; [| split ]]].
    - simpl. unfold bind; cbn.
      rewrite H2. rewrite H7. reflexivity.
    - eassumption.
    - assumption.
    - assumption.
    - inv H11. destructAll. inv H12. destructAll.
      do 3 eexists. split.
      econstructor 2. eassumption. eassumption.
      eexists. split. split; [| eassumption ]. eassumption.
      eassumption.
  Qed.


  Lemma correct_cc_compose_r P Q R (t1 t2 : anf_trans) :
    correct_cc cenv clo_tag P Q t1 ->
    correct cenv Q R t2 ->
    correct_cc cenv clo_tag P R (fun e => e <- t1 e;; t2 e).
  Proof.
    intros Ht1 Ht2. intro; intros.
    edestruct Ht1; eauto. destructAll.
    edestruct Ht2. eapply H3. eassumption. eassumption. destructAll.
    do 2 eexists. split; [| split; [| split; [| split ]]].
    - simpl. unfold bind; cbn.
      rewrite H2. rewrite H7. reflexivity.
    - eassumption.
    - assumption.
    - assumption.
    - inv H6. destructAll. inv H12. destructAll.
      do 3 eexists. split. eassumption.
      eexists. split. split; [| eassumption ]. eassumption.
      econstructor 2; eassumption.
  Qed.


  Lemma correct_time P Q (t : anf_trans) o s :
    correct cenv P Q t ->
    correct cenv P Q (time_anf o s t).
  Proof.
    unfold time_anf.
    intros.
    destruct (time o); eauto.
  Qed.

  Lemma correct_cc_time P Q (t : anf_trans) o s :
    correct_cc cenv clo_tag P Q t ->
    correct_cc cenv clo_tag P Q (time_anf o s t).
  Proof.
    unfold time_anf.
    intros.
    destruct (time o); eauto.
  Qed.

  Opaque uncurry_top.

  (** Merging alpha-equivalent functions *)
  Lemma merge_dup_funs_correct z :
    correct cenv (above z) (above z) merge_dup_funs_trans.
  Proof.
    intros e c Hws Hmax Habove.
    assert (Hpp : post_prop cenv (simple_bound 0) (simple_bound 0)).
    { split. eapply simple_bound_compat. eapply post_upper_bound_div; eapply simple_bound_post_upper_bound. }
    destruct (merge_dup_funs_iter cenv _ _ Hpp 10 e Hws) as [Hws' [Hbv [Hfv Hrel]]].
    do 2 eexists. split; [ reflexivity |].
    split; [ exact Hws' |].
    split; [| split; [ exact (above_subset _ _ _ _ Hbv Habove) | exact Hrel ] ].
    eapply Pos.le_lt_trans; [| exact Hmax ].
    apply max_var_le. now apply Included_Union_compat.
  Qed.

  Lemma correct_id_trans P :
    correct cenv P P id_trans.
  Proof.
    intro; intros.
    do 2 eexists. split. reflexivity.
    split. eassumption.
    split. eassumption.
    split. eassumption.
    eexists. econstructor 1.
    3:{ split. eapply simple_bound_compat. eapply post_upper_bound_div; eapply simple_bound_post_upper_bound. }
    intros. eapply preord_exp_refl.
    eapply simple_bound_compat. eassumption.
    clear. firstorder.
  Qed.

  Lemma unthunk_correct :
    correct cenv any any unthunk_trans.
  Proof.
    intros e c Hws Hmax _.
    destruct (unthunk_correct_top cenv e Hws) as [Hws' [Hfv [Hbv Hrel]]].
    exists (unthunk true (M.empty _) (M.empty _) e), c. split; [ reflexivity |].
    split; [ exact Hws' |]. split; [| split; [ exact I |] ].
    - eapply Pos.le_lt_trans; [| exact Hmax ]. apply max_var_le. now apply Included_Union_compat.
    - exists 1%nat. econstructor 1.
      + intros k rho1 rho2 Henv Hbind. now eapply Hrel.
      + exact Hfv.
      + split; [ eapply div_bound_compat | eapply div_bound_post_div ].
  Qed.

  Lemma lift_literals_correct :
    correct cenv any any lift_literals_trans.
  Proof.
    intros e c Hws Hmax _.
    destruct (lift_literals_correct_top cenv e c Hws Hmax) as [e' [c' [Heq [Hws' [Hfv [Hmax' Hrel]]]]]].
    exists e', c'. split.
    { unfold lift_literals_trans. now rewrite Heq. }
    split; [ exact Hws' |]. split; [ exact Hmax' |]. split; [ exact I |].
    exists 1%nat. econstructor 1.
    + intros k rho1 rho2 Henv _. now eapply Hrel.
    + exact Hfv.
    + split; [ eapply inline_bound_compat; lia | eapply post_upper_bound_div; eapply inline_bound_post_upper_bound ].
  Qed.

  Lemma inline_case_correct :
    correct cenv any any inline_case_trans.
  Proof.
    intros e c Hws Hmax _.
    destruct (inline_case_correct_top cenv e Hws) as [Hws' [Hfv [Hbv Hrel]]].
    do 2 eexists. split; [ reflexivity |].
    split; [ exact Hws' |]. split; [| split; [ exact I |] ].
    - eapply Pos.le_lt_trans; [| exact Hmax ]. apply max_var_le. now apply Included_Union_compat.
    - exists 1%nat. econstructor 1.
      + intros k rho1 rho2 Henv _. now eapply Hrel.
      + exact Hfv.
      + split; [ eapply inline_bound_compat; lia | eapply post_upper_bound_div; eapply inline_bound_post_upper_bound ].
  Qed.

  Lemma sink_correct :
    correct cenv any any sink_trans.
  Proof.
    intros e c Hws Hmax _.
    destruct (sink_correct_top cenv e Hws) as [Hws' [Hfv [Hbv Hrel]]].
    exists (sink None (M.empty _) e), c. split; [ reflexivity |].
    split; [ exact Hws' |]. split; [| split; [ exact I |] ].
    - eapply Pos.le_lt_trans; [| exact Hmax ]. apply max_var_le. now apply Included_Union_compat.
    - exists 1%nat. econstructor 1.
      + intros k rho1 rho2 Henv Hbind. now eapply Hrel.
      + exact Hfv.
      + split; [ eapply div_bound_compat | eapply div_bound_post_div ].
  Qed.

  Lemma eta_correct :
    correct cenv any any eta_trans.
  Proof.
    intros e c Hws Hmax _.
    destruct (eta_correct_top cenv e c Hws Hmax) as [e' [c' [Heq [Hws' [Hfv [Hmax' Hrel]]]]]].
    exists e', c'. split.
    { unfold eta_trans. now rewrite Heq. }
    split; [ exact Hws' |]. split; [ exact Hmax' |]. split; [ exact I |].
    exists 1%nat. econstructor 1.
    + intros k rho1 rho2 Henv _. now eapply Hrel.
    + exact Hfv.
    + split; [ eapply inline_bound_compat; lia | eapply post_upper_bound_div; eapply inline_bound_post_upper_bound ].
  Qed.

  Lemma tail_calls_correct :
    correct cenv any any tail_calls_trans.
  Proof.
    intros e c Hws Hmax _.
    destruct (tail_calls_correct_top cenv e Hws) as [Hws' [Hfv [Hbv Hrel]]].
    do 2 eexists. split; [ reflexivity |].
    split; [ exact Hws' |]. split; [| split; [ exact I |] ].
    - eapply Pos.le_lt_trans; [| exact Hmax ]. apply max_var_le. now apply Included_Union_compat.
    - exists 1%nat. econstructor 1.
      + intros k rho1 rho2 Henv _. now eapply Hrel.
      + exact Hfv.
      + split; [ eapply inline_bound_compat; lia | eapply post_upper_bound_div; eapply inline_bound_post_upper_bound ].
  Qed.

  Lemma specialize_correct z :
    correct cenv (above z) (above z) specialize_trans.
  Proof.
    intros e c Hws Hmax Habove.
    destruct (specialize_correct_top cenv 40 e c Hws Hmax) as [e' [c' [Heq [Hws' [Hfv [Hmax' Hrel]]]]]].
    destruct (specialize_names 40 e c e' c' Heq) as [Hbv Hnext].
    exists e', c'. split.
    { unfold specialize_trans. now rewrite Heq. }
    split; [ exact Hws' |]. split; [ exact Hmax' |].
    split; [ exact (above_fresh _ _ _ _ _ Hbv Hnext Habove) |].
    exists 1%nat. econstructor 1.
    + intros k rho1 rho2 Henv _. now eapply Hrel.
    + exact Hfv.
    + split; [ eapply inline_bound_compat; lia | eapply post_upper_bound_div; eapply inline_bound_post_upper_bound ].
  Qed.

End Compose.


(** * The pipeline *)

(* The apply pass runs *)
Definition apply_on (o : anf_options) : bool := andb (opt_apply o) (negb (cps o)).

(* A pass that relates its input and its output by [Rel], with a condition on the
   identifiers of the input and one on those of the output *)
Definition correct_rel (Pre Post : exp -> state.comp_data -> Prop) (Rel : exp -> exp -> Prop)
           (trans : anf_trans) : Prop :=
  forall e c,
    well_scoped e ->
    (max_var e 1 < state.next_var c)%positive ->
    Pre e c ->
    exists (e' : exp) (c' : state.comp_data),
      trans e c = (Ret e', c') /\
      well_scoped e' /\
      (max_var e' 1 < state.next_var c')%positive /\
      Post e' c' /\
      Rel e e'.

Section Rel.

Transparent bind.

Lemma correct_rel_compose P Q R (R1 R2 R3 : exp -> exp -> Prop) (t1 t2 : anf_trans) :
  (forall a b c, R1 a b -> R2 b c -> R3 a c) ->
  correct_rel P Q R1 t1 -> correct_rel Q R R2 t2 -> correct_rel P R R3 (fun e => e <- t1 e;; t2 e).
Proof.
  intros Hcomp Ht1 Ht2 e c Hws Hmax Hpre.
  destruct (Ht1 e c Hws Hmax Hpre) as (e1 & c1 & Heq1 & Hws1 & Hmax1 & Hq & Hr1).
  destruct (Ht2 e1 c1 Hws1 Hmax1 Hq) as (e2 & c2 & Heq2 & Hws2 & Hmax2 & Hpost & Hr2).
  exists e2, c2.
  split; [| split; [ exact Hws2 | split; [ exact Hmax2 | split; [ exact Hpost | eapply Hcomp; eassumption ] ] ] ].
  simpl. unfold bind; cbn. rewrite Heq1. exact Heq2.
Qed.

Lemma correct_rel_time P Q (Rel : exp -> exp -> Prop) (t : anf_trans) o s :
  correct_rel P Q Rel t -> correct_rel P Q Rel (time_anf o s t).
Proof. unfold time_anf. intros. destruct (time o); eauto. Qed.

End Rel.

Ltac destruct_option := match goal with |- context [if ?b then _ else _] => destruct b end.

(* The passes before closure conversion. [cl] composes one of them with the rest.
   The first inlining pass puts the bound variables above the pool given to the pipeline. *)
Ltac front_steps cl :=
  eapply cl; [ eapply correct_time; now eapply shrink_err_correct |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply unthunk_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply lift_literals_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply inline_case_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply sink_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply eta_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply tail_calls_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply shrink_err_correct | now eapply correct_id_trans ] |];
  eapply cl; [ eapply correct_time; now eapply uncurry_top_correct_corr |];
  eapply cl; [ eapply correct_time; now eapply inline_uncurry_cor |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply inline_loop_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply specialize_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply inline_loop_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply lambda_lift_correct_corr | now eapply correct_id_trans ] |];
  eapply cl; [ eapply correct_time; eapply shrink_err_correct; now eapply above_subset |].

(* The passes between closure conversion and the apply pass *)
Ltac mid_steps cl :=
  eapply cl; [ eapply correct_time; eapply shrink_err_correct; now eapply above_subset |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply inline_loop_correct | now eapply correct_id_trans ] |];
  eapply cl; [ destruct_option; [ eapply correct_time; now eapply DPE_correct_corr | now eapply correct_id_trans ] |];
  eapply cl; [ eapply correct_time; eapply shrink_err_correct; now eapply above_subset |];
  eapply cl; [ destruct_option;
               [ eapply correct_time; unfold inline_lifted; now eapply inline_keep_cor
               | now eapply correct_id_trans ] |];
  eapply cl; [ eapply correct_time; now eapply merge_dup_funs_correct |].


(** ** Without the apply pass *)

Section Pipeline.

  Context (cenv : ctor_env).

  Theorem anf_pipeline_correct opts v :
    apply_on opts = false ->
    correct_cc cenv clo_tag any (above v) (anf_pipeline v opts).
  Proof.
    intros Hoff. unfold anf_pipeline. unfold apply_on in Hoff. rewrite Hoff.
    front_steps correct_cc_compose_l.
    eapply correct_cc_compose_r; [ eapply correct_cc_time; now eapply closure_conversion_hoist_correct |].
    mid_steps correct_compose.
    do 6 (eapply correct_compose; [ now eapply correct_id_trans |]).
    now eapply correct_id_trans.
  Qed.

  (* The relation of the pipeline keeps programs closed *)
  Lemma R_n_exp_closed P PG n m e1 e2 :
    R_n_exp cenv clo_tag preserves_fv (post_prop cenv) P PG n m e1 e2 ->
    closed_exp e1 ->
    closed_exp e2.
  Proof.
    intros Hrel Hc. destruct Hrel as (e3 & Hrel1 & e4 & [Hwf _] & Hrel2).
    assert (Htr : Transitive preserves_fv) by (clear; now firstorder).
    eapply preord_exp_n_wf_pres in Hrel1; [| exact Htr ].
    eapply preord_exp_n_wf_pres in Hrel2; [| exact Htr ].
    eapply closed_preserved with (wf_pres := preserves_fv); [ now auto | exact Hc |].
    eapply Htr; [ exact Hrel1 |]. eapply Htr; [ exact Hwf | exact Hrel2 ].
  Qed.

  (* Top-level correctness for whole programs. The target is closed, binds each variable
     once, and its bound variables are above [var]. *)
  Corollary anf_pipeline_whole_program_correct var opts e c :

    apply_on opts = false ->

    closed_exp e ->

    well_scoped e ->
    (max_var e 1 < state.next_var c)%positive ->

    exists (e' : exp) (c' : state.comp_data),
      anf_pipeline var opts e c = (Ret e', c') /\

      refines cenv value_ref_cc e e' /\

      closed_exp e' /\
      unique_bindings e' /\
      (forall x, x \in bound_var e' -> (var < x)%positive).
  Proof.
    intros Hoff Hc Hws Hmax.
    edestruct (anf_pipeline_correct opts var Hoff e c Hws Hmax I)
      as (e' & c' & Heq & [Hun _] & _ & [Habove _] & n & m & Hrel).
    do 2 eexists.

    split. eassumption.

    split; [| split; [| split ] ].

    - eapply R_n_exp_in_refines; eauto.

      clear; now firstorder.
      clear; now firstorder.
      eapply simple_bound_post_upper_bound.

    - eapply R_n_exp_closed; eassumption.

    - eassumption.

    - eassumption.
  Qed.


  Lemma preord_exp_n_wf_mon wf1 wf2 p k e1 e2 :
    inclusion _ wf1 wf2 ->
    preord_exp_n cenv wf1 p k e1 e2 ->
    preord_exp_n cenv wf2 p k e1 e2.
  Proof.
    intros H1 H2. induction H2; eauto.
    now econstructor 1; eauto.
    now econstructor 2; eauto.
  Qed.

  Lemma R_n_exp_wf_mon ctag wf1 wf2 p P PG k m e1 e2 :
    inclusion _ wf1 wf2 ->
    R_n_exp cenv ctag wf1 p P PG k m e1 e2 ->
    R_n_exp cenv ctag wf2 p P PG k m e1 e2.
  Proof.
    intros H1 H2. inv H2. inv H. inv H2. destructAll.
    eexists. split. now eapply preord_exp_n_wf_mon.
    eexists. split; eauto. now eapply preord_exp_n_wf_mon.
  Qed.


  (* The relation of the pipeline adds no free variables *)
  Lemma R_n_exp_fv P PG n m e1 e2 :
    R_n_exp cenv clo_tag preserves_fv (post_prop cenv) P PG n m e1 e2 ->
    occurs_free e2 \subset occurs_free e1.
  Proof.
    intros Hrel. destruct Hrel as (e3 & Hrel1 & e4 & [Hwf _] & Hrel2).
    assert (Htr : Transitive preserves_fv) by (clear; now firstorder).
    eapply preord_exp_n_wf_pres in Hrel1; [| exact Htr ].
    eapply preord_exp_n_wf_pres in Hrel2; [| exact Htr ].
    change (preserves_fv e1 e2).
    eapply Htr; [ exact Hrel1 |]. eapply Htr; [ exact Hwf | exact Hrel2 ].
  Qed.

  (* Top-level correctness for linking. Each target binds each variable once and its bound
     variables are above its [v]. The first target is closed and the second uses only [x]. *)
  Corollary anf_pipeline_linking_correct lf x v1 v2 o1 o2 e1 e2 c1 c2 :

    apply_on o1 = false ->
    apply_on o2 = false ->

    closed_exp e1 ->
    well_scoped e1 ->
    (max_var e1 1 < state.next_var c1)%positive ->

    occurs_free e2 \subset [set x] ->
    well_scoped e2 ->
    (max_var e2 1 < state.next_var c2)%positive ->

    exists (e1' e2' : exp) (c1' c2' : state.comp_data),
      anf_pipeline v1 o1 e1 c1 = (Ret e1', c1') /\
      anf_pipeline v2 o2 e2 c2 = (Ret e2', c2') /\

      refines cenv value_ref_cc (link lf x e1 e2) (link lf x e1' e2') /\

      closed_exp e1' /\
      unique_bindings e1' /\
      (forall y, y \in bound_var e1' -> (v1 < y)%positive) /\

      occurs_free e2' \subset [set x] /\
      unique_bindings e2' /\
      (forall y, y \in bound_var e2' -> (v2 < y)%positive).
  Proof.
    intros Hoff1 Hoff2 Hc1 Hws1 Hmax1 Hfv2 Hws2 Hmax2.
    edestruct (anf_pipeline_correct o1 v1 Hoff1 e1 c1 Hws1 Hmax1 I)
      as (e1' & c1' & Heq1 & [Hun1 _] & _ & [Habove1 _] & n1 & m1 & Hrel1).
    edestruct (anf_pipeline_correct o2 v2 Hoff2 e2 c2 Hws2 Hmax2 I)
      as (e2' & c2' & Heq2 & [Hun2 _] & _ & [Habove2 _] & n2 & m2 & Hrel2).
    exists e1', e2', c1', c2'.

    split. eassumption.
    split. eassumption.

    split; [| split; [| split; [| split; [| split; [| split ] ] ] ] ].

    - eapply R_n_exp_in_refines.

      6:{ eapply Rel_exp_n_preserves_linking; eauto.
          - intros P PG Hpp. eapply Hpp.
          - eapply simple_bound_compat. }

      now eauto.
      clear; now firstorder.
      clear; now firstorder.
      eapply simple_bound_post_upper_bound.

      eapply link_closed; eauto.

    - eapply R_n_exp_closed; eassumption.

    - eassumption.

    - eassumption.

    - eapply Included_trans; [| eassumption ]. eapply R_n_exp_fv. eassumption.

    - eassumption.

    - eassumption.
  Qed.

End Pipeline.


(** ** With the apply pass *)

Section PipelineApply.

  (* Before the apply pass the programs run with the table [cenv], which has no closure
     constructor; after it with [cenv'], which has the two closure constructors in one type *)
  Context (cenv cenv' : ctor_env)
          (Hext : forall c i, M.get c cenv = Some i -> M.get c cenv' = Some i)
          (Hclo : M.get clo_tag cenv = None)
          (Hcc : exists i1 i2, M.get clo_tag cenv' = Some i1 /\ M.get clo2_tag cenv' = Some i2 /\
                          ctor_ind_tag i1 = ctor_ind_tag i2).

  Notation link_rel := (ap_link cenv cenv' clo_tag clo2_tag apply_fun_tag).

  (* The passes from closure conversion on *)
  Definition R_pa (e1 e4 : exp) : Prop :=
    exists n l e2 e3,
      preord_exp_n cenv preserves_fv (post_prop cenv) n e1 e2 /\
      link_rel e2 e3 /\
      preord_exp_n cenv' preserves_fv (post_prop cenv') l e3 e4.

  Definition correct_ap (Pre Post : exp -> state.comp_data -> Prop) : anf_trans -> Prop :=
    correct_rel Pre Post
                (fun e e' => exists n m l, R_ap cenv cenv' clo_tag clo2_tag apply_fun_tag n m l e e').

  Lemma correct_ap_compose_l P Q R (t1 t2 : anf_trans) :
    correct cenv P Q t1 -> correct_ap Q R t2 -> correct_ap P R (fun e => e <- t1 e;; t2 e).
  Proof.
    intros H1 H2. eapply correct_rel_compose; [| exact H1 | exact H2 ].
    intros a b c [n0 Hab] (n & m & l & e2 & e3 & Hb & Hlink & Hpost).
    destruct Hb as (x & Hx & Hrest).
    exists (n0 + n)%nat, m, l, e2, e3. split; [| split; [ exact Hlink | exact Hpost ] ].
    exists x. split; [ eapply preord_exp_n_trans; eassumption | exact Hrest ].
  Qed.

  Lemma correct_ap_cc P Q R (t1 t2 : anf_trans) :
    correct_cc cenv clo_tag P Q t1 -> correct_rel Q R R_pa t2 ->
    correct_ap P R (fun e => e <- t1 e;; t2 e).
  Proof.
    intros H1 H2. eapply correct_rel_compose; [| exact H1 | exact H2 ].
    intros a b c (n & m & Hab) (n' & l & e2 & e3 & Hpre & Hlink & Hpost).
    destruct Hab as (x & Hx & y & Hxy & Hy).
    exists n, (m + n')%nat, l, e2, e3. split; [| split; [ exact Hlink | exact Hpost ] ].
    exists x. split; [ exact Hx |]. exists y. split; [ exact Hxy | eapply preord_exp_n_trans; eassumption ].
  Qed.

  Lemma correct_pa_compose_l P Q R (t1 t2 : anf_trans) :
    correct cenv P Q t1 -> correct_rel Q R R_pa t2 -> correct_rel P R R_pa (fun e => e <- t1 e;; t2 e).
  Proof.
    intros H1 H2. eapply correct_rel_compose; [| exact H1 | exact H2 ].
    intros a b c [n0 Hab] (n & l & e2 & e3 & Hpre & Hlink & Hpost).
    exists (n0 + n)%nat, l, e2, e3. split; [ eapply preord_exp_n_trans; eassumption | split; assumption ].
  Qed.

  Lemma correct_pa_link P Q R (t1 t2 : anf_trans) :
    correct_rel P Q link_rel t1 -> correct cenv' Q R t2 -> correct_rel P R R_pa (fun e => e <- t1 e;; t2 e).
  Proof.
    intros H1 H2. eapply correct_rel_compose; [| exact H1 | exact H2 ].
    intros a b c Hlink [l Hpost]. exists 1%nat, l, a, b. split; [| split; assumption ].
    eapply preord_exp_n_refl with (P := simple_bound 0) (PG := simple_bound 0).
    - intros e z Hz. exact Hz.
    - split; [ eapply simple_bound_compat | eapply post_upper_bound_div; eapply simple_bound_post_upper_bound ].
  Qed.

  (* The new bound variables are names from the pool *)
  Lemma apply_n_link z : correct_rel (above z) (above z) link_rel apply_n_trans.
  Proof.
    intros e c Hws Hmax Habove.
    assert (Hneq : clo_tag <> clo2_tag) by (unfold clo_tag, clo2_tag; congruence).
    assert (Hs := apply_n_correct_top cenv cenv' clo_tag clo2_tag apply_fun_tag sel_fun_tag
                                      Hext Hclo Hneq Hcc e c Hws Hmax).
    unfold apply_spec in Hs. unfold apply_n_trans.
    destruct (apply_n clo_tag clo2_tag apply_fun_tag sel_fun_tag e c) as [e' c'] eqn:Heq.
    destruct Hs as (Hws' & Hfv & Hmax' & Hbv & Hle & Hsem). cbn [fst snd] in *.
    exists e', c'. split; [ reflexivity |]. split; [ exact Hws' |]. split; [ exact Hmax' |].
    split.
    { eapply above_fresh; [| exact Hle | exact Habove ].
      intros x Hx. destruct (Hbv x Hx) as [Hb | Hb]; [ now left | right ].
      unfold rng in Hb. unfold Ensembles.In. lia. }
    split; [ exact Hfv | exact Hsem ].
  Qed.

  Theorem anf_pipeline_correct_apply opts v :
    apply_on opts = true ->
    correct_ap any (above v) (anf_pipeline v opts).
  Proof.
    intros Hon. unfold anf_pipeline. unfold apply_on in Hon. rewrite Hon.
    front_steps correct_ap_compose_l.
    eapply correct_ap_cc; [ eapply correct_cc_time; now eapply closure_conversion_hoist_correct |].
    mid_steps correct_pa_compose_l.
    eapply correct_pa_link; [ eapply correct_rel_time; eapply apply_n_link |].
    eapply correct_compose; [ eapply correct_time; unfold inline_apply; now eapply inline_keep_cor |].
    eapply correct_compose; [ eapply correct_time; eapply shrink_err_correct; now eapply above_subset |].
    eapply correct_compose; [ eapply correct_time; unfold inline_apply; now eapply inline_keep_cor |].
    eapply correct_compose; [ eapply correct_time; eapply shrink_err_correct; now eapply above_subset |].
    eapply correct_compose; [ eapply correct_time; now eapply merge_dup_funs_correct |].
    now eapply correct_id_trans.
  Qed.

  (* Top-level correctness for whole programs. A source function is a closure record with two
     or three fields. The target satisfies the same conditions as without the apply pass. *)
  Corollary anf_pipeline_whole_program_correct_apply var opts e c :

    apply_on opts = true ->

    closed_exp e ->

    well_scoped e ->
    (max_var e 1 < state.next_var c)%positive ->

    exists (e' : exp) (c' : state.comp_data),
      anf_pipeline var opts e c = (Ret e', c') /\

      refines2 cenv cenv' value_ref_ap e e' /\

      closed_exp e' /\
      unique_bindings e' /\
      (forall x, x \in bound_var e' -> (var < x)%positive).
  Proof.
    intros Hon Hc Hws Hmax.
    destruct (anf_pipeline_correct_apply opts var Hon e c Hws Hmax I)
      as (e' & c' & Heq & [Hun _] & _ & [Habove _] & n & m & l & Hrel).
    exists e', c'. split; [ exact Heq |].
    split; [ eapply R_ap_in_refines; eassumption |].
    split; [ eapply closed_fv; [ exact Hc | eapply R_ap_fv; exact Hrel ] |].
    split; [ exact Hun | exact Habove ].
  Qed.

  (* Top-level correctness for linking, when both programs are compiled with the apply pass.
     The targets satisfy the same conditions as without it. *)
  Corollary anf_pipeline_linking_correct_apply lf x v1 v2 o1 o2 e1 e2 c1 c2 :

    apply_on o1 = true ->
    apply_on o2 = true ->

    closed_exp e1 ->
    well_scoped e1 ->
    (max_var e1 1 < state.next_var c1)%positive ->

    occurs_free e2 \subset [set x] ->
    well_scoped e2 ->
    (max_var e2 1 < state.next_var c2)%positive ->

    exists (e1' e2' : exp) (c1' c2' : state.comp_data),
      anf_pipeline v1 o1 e1 c1 = (Ret e1', c1') /\
      anf_pipeline v2 o2 e2 c2 = (Ret e2', c2') /\

      refines2 cenv cenv' value_ref_ap (link lf x e1 e2) (link lf x e1' e2') /\

      closed_exp e1' /\
      unique_bindings e1' /\
      (forall y, y \in bound_var e1' -> (v1 < y)%positive) /\

      occurs_free e2' \subset [set x] /\
      unique_bindings e2' /\
      (forall y, y \in bound_var e2' -> (v2 < y)%positive).
  Proof.
    intros Hon1 Hon2 Hc1 Hws1 Hmax1 Hfv2 Hws2 Hmax2.
    destruct (anf_pipeline_correct_apply o1 v1 Hon1 e1 c1 Hws1 Hmax1 I)
      as (e1' & c1' & Heq1 & [Hun1 _] & _ & [Habove1 _] & n1 & m1 & l1 & Hrel1).
    destruct (anf_pipeline_correct_apply o2 v2 Hon2 e2 c2 Hws2 Hmax2 I)
      as (e2' & c2' & Heq2 & [Hun2 _] & _ & [Habove2 _] & n2 & m2 & l2 & Hrel2).
    exists e1', e2', c1', c2'. split; [ exact Heq1 |]. split; [ exact Heq2 |].
    split.
    { eapply R_ap_in_refines; [ eapply link_closed; eassumption |].
      eapply R_ap_preserves_linking; eassumption. }
    split; [ eapply closed_fv; [ exact Hc1 | eapply R_ap_fv; exact Hrel1 ] |].
    split; [ exact Hun1 |]. split; [ exact Habove1 |].
    split; [ eapply Included_trans; [ eapply R_ap_fv; exact Hrel2 | exact Hfv2 ] |].
    split; [ exact Hun2 | exact Habove2 ].
  Qed.

End PipelineApply.


(** ** With or without the apply pass *)

(* The pipeline succeeds, and its target is closed, binds each variable once and has its
   bound variables above [var]. No constructor table is involved. *)
Corollary anf_pipeline_scoping var opts e c :

  closed_exp e ->

  well_scoped e ->
  (max_var e 1 < state.next_var c)%positive ->

  exists (e' : exp) (c' : state.comp_data),
    anf_pipeline var opts e c = (Ret e', c') /\

    closed_exp e' /\
    unique_bindings e' /\
    (forall x, x \in bound_var e' -> (var < x)%positive).
Proof.
  intros Hc Hws Hmax. destruct (apply_on opts) eqn:Hap.
  - (* any two tables that satisfy the hypotheses will do *)
    set (i := {| ctor_name := BasicAst.nAnon; ctor_ind_name := BasicAst.nAnon;
                 ctor_ind_tag := clo_ind_tag; ctor_arity := 0%N; ctor_ordinal := 0%N |}).
    set (tbl := M.set clo_tag i (M.set clo2_tag i (M.empty ctor_ty_info))).
    assert (Hext : forall t j, M.get t (M.empty ctor_ty_info) = Some j -> M.get t tbl = Some j)
      by (intros t j Hg; rewrite M.gempty in Hg; discriminate).
    assert (Hclo : M.get clo_tag (M.empty ctor_ty_info) = None) by apply M.gempty.
    assert (Hcc : exists i1 i2, M.get clo_tag tbl = Some i1 /\ M.get clo2_tag tbl = Some i2 /\
                           ctor_ind_tag i1 = ctor_ind_tag i2).
    { exists i, i. split; [ apply M.gss |]. split; [| reflexivity ].
      unfold tbl. rewrite M.gso; [ apply M.gss | unfold clo_tag, clo2_tag; discriminate ]. }
    destruct (anf_pipeline_whole_program_correct_apply _ _ Hext Hclo Hcc var opts e c Hap Hc Hws Hmax)
      as (e' & c' & Heq & _ & Hc' & Hun & Hab).
    exists e', c'. repeat (split; [ assumption |]). assumption.
  - destruct (anf_pipeline_whole_program_correct (M.empty _) var opts e c Hap Hc Hws Hmax)
      as (e' & c' & Heq & _ & Hc' & Hun & Hab).
    exists e', c'. repeat (split; [ assumption |]). assumption.
Qed.

(* Print Assumptions anf_pipeline_whole_program_correct. *)
(* Print Assumptions anf_pipeline_linking_correct. *)
(* Print Assumptions anf_pipeline_whole_program_correct_apply. *)
(* Print Assumptions anf_pipeline_linking_correct_apply. *)

(*

Each prints, besides the primitive types :

Axioms:
FunctionalExtensionality.functional_extensionality_dep : forall (A : Type) (B : A -> Type)
                                                           (f g : forall x : A, B x),
                                                         (forall x : A, f x = g x) -> f = g
Classical_Prop.classic : forall P : Prop, P \/ ~ P
*)
