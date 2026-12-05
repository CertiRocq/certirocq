(** Adequacy of the [R_n_exp] relation for open programs whose single free variable holds a string. *)
From Stdlib Require Import Lists.List micromega.Lia Ensembles Relations.Relations Classes.RelationClasses.
From CertiRocq.LambdaANF Require Import
  term eval ctx logical_relations logical_relations_cc List_util Ensembles_util tactics identifiers
  term_util algebra rel_comp.
Open Scope alg_scope.
From CertiRocq.Compiler Require Import string_value.
Import ListNotations.

Section OpenAdequacy.
  Context {fuel trace : Type} {Hf : @fuel_resource fuel} {Ht : @trace_resource trace}.
  Context (cenv : ctor_env) (ctag : ctor_tag).
  Context (wf_pres : exp -> exp -> Prop) (post_prop : @post_property fuel trace).
  Context (Hwf : forall e1 e2, wf_pres e1 e2 -> preserves_fv e1 e2) {Htr : Transitive wf_pres}.
  (* One environment, related to itself by both relations *)
  Context (rho : env)
          (Hpre : forall PG k, preord_env_P cenv PG (Full_set _) k rho rho)
          (Hcc : forall PG k, cc_approx_env_P cenv ctag (Full_set _) k PG rho rho).

  Lemma preord_exp_n_impl_open n e1 e2 :
    binding_in_map (occurs_free e1) rho ->
    preord_exp_n cenv wf_pres post_prop n e1 e2 ->
    forall (v1 : res) cin cout,
      bstep_fuel cenv rho e1 cin v1 cout ->
      exists (v2 : res) cin' cout',
        bstep_fuel cenv rho e2 cin' v2 cout' /\ preord_res_n cenv n v1 v2.
  Proof.
    intros Hbm Hrel. induction Hrel.
    - intros.
      edestruct (H (to_nat cin)); eauto.
      eapply preord_env_P_antimon; [eapply Hpre|]. now intros z _.
      destructAll.
      do 3 eexists. split; eauto. eapply One. intros k.
      edestruct (H (k + to_nat cin) rho rho); [| | | eassumption | ].
      eapply preord_env_P_antimon; [eapply Hpre|]. now intros z _.
      eassumption. lia. destructAll.
      destruct v1.
      * destruct x; eauto.
      * destruct x; eauto. destruct x2. contradiction.
        eapply bstep_fuel_deterministic in H6; [|exact H3]. destruct H6 as [-> _].
        eapply preord_res_monotonic. eassumption. lia.
      * clear. firstorder.
      * clear; now firstorder.
    - intros.
      edestruct IHHrel1. eassumption. eassumption. destructAll.
      edestruct IHHrel2.
      eapply binding_in_map_antimon; [|eassumption].
      eapply Hwf. eapply preord_exp_n_wf_pres; [exact Htr|exact Hrel1].
      eassumption. destructAll.
      do 3 eexists. split; eauto. eapply More. eassumption. eassumption.
      Unshelve. all: eauto.
  Qed.

  Lemma R_n_exp_val_open P PG n m e1 e2 w1 cin cout :
    binding_in_map (occurs_free e1) rho ->
    R_n_exp cenv ctag wf_pres post_prop P PG n m e1 e2 ->
    bstep_fuel cenv rho e1 cin (Res w1) cout ->
    exists w2 cin' cout', bstep_fuel cenv rho e2 cin' (Res w2) cout' /\ value_ref_cc w1 w2.
  Proof.
    intros Hbm (e3 & Hrel1 & e4 & [Hwf34 Hcc34] & Hrel2) Hstep.
    assert (Hbm3 : binding_in_map (occurs_free e3) rho).
    { eapply binding_in_map_antimon; [|exact Hbm].
      eapply Hwf. eapply preord_exp_n_wf_pres; [exact Htr|exact Hrel1]. }
    assert (Hbm4 : binding_in_map (occurs_free e4) rho).
    { eapply binding_in_map_antimon; [|exact Hbm3]. now eapply Hwf. }
    assert (Hcce : forall k, cc_approx_env_P cenv ctag (occurs_free e3) k PG rho rho).
    { intros k. eapply cc_approx_env_P_antimon; [eapply Hcc|]. now intros z _. }
    edestruct (preord_exp_n_impl_open _ _ _ Hbm Hrel1 _ _ _ Hstep) as (r3 & c3 & t3 & Hs3 & Hr13).
    destruct r3 as [|w3]; [now apply preord_res_n_OOT_r in Hr13|].
    edestruct (Hcc34 (to_nat c3) rho rho (Hcce _) Hbm3 _ c3 t3 (le_n _) Hs3)
      as (r4 & c4 & t4 & Hs4 & _ & Hr34).
    destruct r4 as [|w4]; [contradiction|].
    edestruct (preord_exp_n_impl_open _ _ _ Hbm4 Hrel2 _ _ _ Hs4) as (r2 & c2 & t2 & Hs2 & Hr42).
    destruct r2 as [|w2]; [now apply preord_res_n_OOT_r in Hr42|].
    exists w2, c2, t2. split; [exact Hs2|].
    eapply (R_n_res_in_value_ref cenv ctag PG n m).
    exists (Res w3). split; [exact Hr13|]. exists (Res w4). split; [|exact Hr42].
    intros k.
    edestruct (Hcc34 (k + to_nat c3) rho rho (Hcce _) Hbm3 _ c3 t3 ltac:(lia) Hs3)
      as (r4' & c4' & t4' & Hs4' & _ & Hr34').
    destruct r4' as [|w4']; [contradiction|].
    eapply bstep_fuel_deterministic in Hs4'; [|exact Hs4]. destruct Hs4' as [<- _].
    eapply cc_approx_res_monotonic; [exact Hr34'|lia].
  Qed.
End OpenAdequacy.

Lemma value_ref_cc_string tE tS tb s w :
  value_ref_cc (string_val tE tS tb s) w -> w = string_val tE tS tb s.
Proof.
  revert w. induction s as [|b s IH]; intros w Hw; destruct w; simpl in Hw; try contradiction;
    destruct Hw as [<- Hvs].
  - now inversion Hvs.
  - inversion Hvs as [|? w1 ? ws Hb Hrest]; subst. inversion Hrest as [|? w2 ? ws' Hs Hnil]; subst.
    inversion Hnil; subst.
    apply value_ref_cc_eq in Hb, Hs. apply IH in Hs as ->.
    destruct w1; simpl in Hb; try contradiction. destruct Hb as [<- Hb]. inversion Hb; subst.
    reflexivity.
Qed.

Lemma cc_approx_val_string {fuel trace} {Hf : @fuel_resource fuel} {Ht : @trace_resource trace}
      cenv ctag k PG tE tS tb s :
  cc_approx_val (fuel:=fuel) (trace:=trace) cenv ctag k PG (string_val tE tS tb s) (string_val tE tS tb s).
Proof.
  induction s as [|b s IH]; simpl; rewrite cc_approx_val_eq; simpl.
  - split; [reflexivity|constructor].
  - split; [reflexivity|]. constructor; [|constructor; [exact IH|constructor]].
    rewrite cc_approx_val_eq. simpl. split; [reflexivity|constructor].
Qed.


Lemma preord_val_string {fuel trace} {Hf : @fuel_resource fuel} {Ht : @trace_resource trace}
      cenv PG k tE tS tb s :
  preord_val (fuel:=fuel) (trace:=trace) cenv PG k (string_val tE tS tb s) (string_val tE tS tb s).
Proof.
  induction s as [|b s IH]; simpl; rewrite preord_val_eq; simpl.
  - split; [reflexivity|constructor].
  - split; [reflexivity|]. constructor; [|constructor; [exact IH|constructor]].
    rewrite preord_val_eq. simpl. split; [reflexivity|constructor].
Qed.

Lemma R_n_exp_string_open {fuel trace} {Hf : @fuel_resource fuel} {Ht : @trace_resource trace}
      cenv ctag wf_pres (post_prop : @post_property fuel trace)
      (Hwf : forall e1 e2, wf_pres e1 e2 -> preserves_fv e1 e2) {Htr : Transitive wf_pres}
      P PG n m e1 e2 x tE tS tb s s_out cin cout :
  occurs_free e1 \subset [set x] ->
  R_n_exp cenv ctag wf_pres post_prop P PG n m e1 e2 ->
  bstep_fuel cenv (M.set x (string_val tE tS tb s) (M.empty _)) e1 cin
    (Res (string_val tE tS tb s_out)) cout ->
  exists cin' cout',
    bstep_fuel cenv (M.set x (string_val tE tS tb s) (M.empty _)) e2 cin'
      (Res (string_val tE tS tb s_out)) cout'.
Proof.
  intros Hfv Hrel Hev.
  set (rho := M.set x (string_val tE tS tb s) (M.empty val)).
  assert (Hget : forall z v, M.get z rho = Some v -> v = string_val tE tS tb s).
  { intros z v. unfold rho. rewrite M.gsspec. destruct (Coqlib.peq z x).
    - now intros [=].
    - now rewrite M.gempty. }
  edestruct (R_n_exp_val_open cenv ctag wf_pres post_prop Hwf rho) as (w2 & cin' & cout' & Hev' & Hv).
  - intros PG' k z _ v Hz. apply Hget in Hz as Hv. subst v.
    exists (string_val tE tS tb s). split; [exact Hz|]. apply preord_val_string.
  - intros PG' k z _ v Hz. apply Hget in Hz as Hv. subst v.
    exists (string_val tE tS tb s). split; [exact Hz|]. apply cc_approx_val_string.
  - intros z Hz. apply Hfv in Hz. inv Hz. eexists. unfold rho. now rewrite M.gss.
  - exact Hrel.
  - exact Hev.
  - apply value_ref_cc_string in Hv. subst w2. eauto.
Qed.

(** ** With the apply pass of [-O 2]

    The relation [R_ap] of the pipeline with the apply pass ([anf_pipeline_correct_apply]) is
    adequate for the same open programs: before the apply pass the programs run with the table
    [cenv], after it with [cenv']. *)

From CertiRocq.LambdaANF Require apply_rel apply_link.
From CertiRocq.LambdaANF Require Import bounds.

Lemma value_ref_string tE tS tb s w :
  value_ref (string_val tE tS tb s) w -> w = string_val tE tS tb s.
Proof.
  revert w. induction s as [|b s IH]; intros w Hw; destruct w; simpl in Hw; try contradiction;
    destruct Hw as [<- Hvs].
  - now inversion Hvs.
  - inversion Hvs as [|? w1 ? ws Hb Hrest]; subst. inversion Hrest as [|? w2 ? ws' Hs Hnil]; subst.
    inversion Hnil; subst.
    apply value_ref_eq in Hb, Hs. apply IH in Hs as ->.
    destruct w1; simpl in Hb; try contradiction. destruct Hb as [<- Hb]. inversion Hb; subst.
    reflexivity.
Qed.

Section ApString.
  Context (cenv cenv' : ctor_env) (clo_tag c2 : ctor_tag) (t3 : fun_tag).

  Notation ap_val := (apply_rel.ap_val cenv cenv' clo_tag c2 t3).

  Lemma ap_val_string k tE tS tb s :
    ap_val k (string_val tE tS tb s) (string_val tE tS tb s).
  Proof.
    induction s as [|b s IH]; apply apply_rel.ap_val_eq; left; split; try reflexivity.
    - constructor.
    - constructor; [|constructor; [exact IH|constructor]].
      apply apply_rel.ap_val_eq. left. split; [reflexivity|constructor].
  Qed.

  (* A string is not a closure: its first field is a byte, not a function *)
  Lemma ap_val_string_inv k tE tS tb s w :
    ap_val k (string_val tE tS tb s) w -> w = string_val tE tS tb s.
  Proof.
    revert w. induction s as [|b s IH]; intros w Hw; apply apply_rel.ap_val_eq in Hw;
      destruct w as [c ws| | |]; cbn in Hw; try contradiction.
    - destruct Hw as [[<- Hws] | (_ & _ & f1 & e1 & f2 & e2 & g2 & Heq & _)]; [|discriminate].
      now inversion Hws.
    - destruct Hw as [[<- Hws] | (_ & _ & f1 & e1 & f2 & e2 & g2 & Heq & _ & Hfun & _)].
      + inversion Hws as [|? w1 ? ws1 Hb Hrest]; subst.
        inversion Hrest as [|? w2 ? ws2 Hs Hnil]; subst. inversion Hnil; subst.
        apply IH in Hs as ->.
        apply apply_rel.ap_val_eq in Hb. destruct w1 as [cb wb| | |]; cbn in Hb; try contradiction.
        destruct Hb as [[<- Hb] | (_ & _ & ? & ? & ? & ? & ? & Heq' & _)]; [|discriminate].
        inversion Hb; subst. reflexivity.
      + inversion Heq; subst. cbn in Hfun. contradiction.
  Qed.

  Lemma R_ap_string_open n m l e1 e4 x tE tS tb s s_out cin cout :
    occurs_free e1 \subset [set x] ->
    apply_link.R_ap cenv cenv' clo_tag c2 t3 n m l e1 e4 ->
    @bstep_fuel cenv nat fuel_res (nat * nat) trace_res
      (M.set x (string_val tE tS tb s) (M.empty _)) e1 cin (Res (string_val tE tS tb s_out)) cout ->
    exists cin' cout',
      @bstep_fuel cenv' nat fuel_res (nat * nat) trace_res
        (M.set x (string_val tE tS tb s) (M.empty _)) e4 cin' (Res (string_val tE tS tb s_out)) cout'.
  Proof.
    intros Hfv (e2 & e3 & H12 & [Hfv23 H23] & H34) Hev.
    set (rho := M.set x (string_val tE tS tb s) (M.empty val)).
    assert (Hget : forall z v, M.get z rho = Some v -> v = string_val tE tS tb s).
    { intros z v. unfold rho. rewrite M.gsspec. destruct (Coqlib.peq z x).
      - now intros [=].
      - now rewrite M.gempty. }
    assert (Htr : Transitive preserves_fv) by (clear; now firstorder).
    assert (Hbm : forall e, occurs_free e \subset [set x] -> binding_in_map (occurs_free e) rho).
    { intros e He z Hz. apply He in Hz. inv Hz. eexists. unfold rho. now rewrite M.gss. }
    assert (Hfv2 : occurs_free e2 \subset [set x]).
    { eapply Included_trans; [eapply apply_link.R_n_exp_pres_fv; exact H12|exact Hfv]. }
    assert (Hfv3 : occurs_free e3 \subset [set x]) by (eapply Included_trans; [exact Hfv23|exact Hfv2]).
    (* up to the apply pass *)
    destruct (R_n_exp_string_open cenv clo_tag preserves_fv (post_prop cenv) (fun _ _ h => h)
                _ _ _ _ _ _ x _ _ _ _ _ _ _ Hfv H12 Hev) as (cin2 & cout2 & Hev2).
    (* the apply pass *)
    destruct (H23 cin2 rho rho) with (r1 := Res (string_val tE tS tb s_out)) (cin := cin2) (cout := cout2)
      as (r3 & cin3 & cout3 & Hev3 & _ & Hr3).
    { intros z _ v Hz. apply Hget in Hz as Hv. subst v.
      exists (string_val tE tS tb s). split; [exact Hz|]. apply ap_val_string. }
    { exact (Hbm _ Hfv2). }
    { apply le_n. }
    { exact Hev2. }
    destruct r3 as [|w3]; cbn in Hr3; [contradiction|].
    apply ap_val_string_inv in Hr3. subst w3.
    (* after the apply pass *)
    destruct (@preord_exp_n_impl_open nat (nat * nat) fuel_res trace_res cenv' preserves_fv
                (post_prop cenv') (fun _ _ h => h) _ rho)
      with (n := l) (e1 := e3) (e2 := e4) (v1 := Res (string_val tE tS tb s_out)) (cin := cin3)
           (cout := cout3)
      as (r4 & cin4 & cout4 & Hev4 & Hr4).
    { intros PG k z _ v Hz. apply Hget in Hz as Hv. subst v.
      exists (string_val tE tS tb s). split; [exact Hz|]. apply preord_val_string. }
    { exact (Hbm _ Hfv3). }
    { exact H34. }
    { exact Hev3. }
    destruct r4 as [|w4]; [now apply preord_res_n_OOT_r in Hr4|].
    apply preord_res_n_in_value_ref, value_ref_string in Hr4. subst w4.
    now exists cin4, cout4.
  Qed.
End ApString.
