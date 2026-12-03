(* A bound for transformations that remove calls: the steps of the source that are inside
   a call that does not run forever are not counted *)

From Stdlib Require Import NArith.BinNat Relations.Relations Lists.List micromega.Lia
     Sets.Ensembles Logic.Classical_Prop Logic.Classical_Pred_Type Arith.Wf_nat.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.term_util LambdaANF.identifiers
        LambdaANF.ctx LambdaANF.map_util LambdaANF.Ensembles_util LambdaANF.List_util
        LambdaANF.tactics LambdaANF.set_util LambdaANF.algebra LambdaANF.logical_relations
        LambdaANF.bounds.

Import ListNotations.
Close Scope Z_scope.
Open Scope alg_scope.

Section DivBound.

  Context (cenv : ctor_env).

  Notation bsf := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation bs := (@bstep cenv nat fuel_res (nat * nat) trace_res).
  Notation div := (@diverge cenv nat fuel_res (nat * nat) trace_res).
  Notation PostT := (@PostT nat (nat * nat)).

  (* Evaluation with fuel, with the number of steps that count. A call whose body does
     not run forever counts for nothing, the other steps count for one. *)
  Inductive wstep : env -> exp -> nat -> @res val -> nat -> Prop :=
  | W_constr x t ys e rho vs r cin w :
      get_list ys rho = Some vs ->
      wstep_fuel (M.set x (Vconstr t vs) rho) e cin r w ->
      wstep rho (Econstr x t ys e) cin r (S w)
  | W_proj t vs rho x n y e v r cin w :
      M.get y rho = Some (Vconstr t vs) ->
      nthN vs n = Some v ->
      wstep_fuel (M.set x v rho) e cin r w ->
      wstep rho (Eproj x t n y e) cin r (S w)
  | W_case y r e t cl vl rho cin n w :
      M.get y rho = Some (Vconstr t vl) ->
      caseConsistent cenv cl t ->
      find_tag_nth cl t e n ->
      wstep_fuel rho e cin r w ->
      wstep rho (Ecase y cl) cin r (S w)
  | W_app rho' fl f' vs xs e rho'' rho f t ys r cin w :
      M.get f rho = Some (Vfun rho' fl f') ->
      get_list ys rho = Some vs ->
      find_def f' fl = Some (t, xs, e) ->
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
      div rho'' e ->
      wstep_fuel rho'' e cin r w ->
      wstep rho (Eapp f t ys) cin r (S w)
  | W_app_ret rho' fl f' vs xs e rho'' rho f t ys r cin tr :
      M.get f rho = Some (Vfun rho' fl f') ->
      get_list ys rho = Some vs ->
      find_def f' fl = Some (t, xs, e) ->
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
      ~ div rho'' e ->
      bsf rho'' e cin r tr ->
      wstep rho (Eapp f t ys) cin r 0
  | W_letapp rho' fl f' vs xs eb e rho'' rho x f t ys v r cin1 cin2 tr w :
      M.get f rho = Some (Vfun rho' fl f') ->
      get_list ys rho = Some vs ->
      find_def f' fl = Some (t, xs, eb) ->
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
      bsf rho'' eb cin1 (Res v) tr ->
      wstep_fuel (M.set x v rho) e cin2 r w ->
      wstep rho (Eletapp x f t ys e) (cin1 + cin2) r w
  | W_letapp_oot rho' fl f' vs xs eb e rho'' rho x f t ys cin w :
      M.get f rho = Some (Vfun rho' fl f') ->
      get_list ys rho = Some vs ->
      find_def f' fl = Some (t, xs, eb) ->
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
      div rho'' eb ->
      wstep_fuel rho'' eb cin OOT w ->
      wstep rho (Eletapp x f t ys e) cin OOT (S w)
  | W_letapp_oot_ret rho' fl f' vs xs eb e rho'' rho x f t ys cin tr :
      M.get f rho = Some (Vfun rho' fl f') ->
      get_list ys rho = Some vs ->
      find_def f' fl = Some (t, xs, eb) ->
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
      ~ div rho'' eb ->
      bsf rho'' eb cin OOT tr ->
      wstep rho (Eletapp x f t ys e) cin OOT 0
  | W_fun rho B e r cin w :
      wstep_fuel (def_funs B B rho rho) e cin r w ->
      wstep rho (Efun B e) cin r (S w)
  | W_prim_val rho x p e r cin w :
      wstep_fuel (M.set x (Vprim p) rho) e cin r w ->
      wstep rho (Eprim_val x p e) cin r (S w)
  | W_halt x v rho :
      M.get x rho = Some v ->
      wstep rho (Ehalt x) 0 (Res v) 1
  with wstep_fuel : env -> exp -> nat -> @res val -> nat -> Prop :=
  | Wf_OOT rho e c :
      c < 1 -> wstep_fuel rho e c OOT 0
  | Wf_run rho e r cin w :
      wstep rho e cin r w -> wstep_fuel rho e (cin + 1) r w.

  (* If the source runs forever, the target has at least as much fuel as the source has
     steps that count *)
  Definition div_bound : PostT :=
    fun '(e1, rho1, c1, _) '(e2, rho2, c2, _) =>
      div rho1 e1 -> forall r w, wstep_fuel rho1 e1 c1 r w -> w <= c2.

  (** * Inversions *)

  Lemma bsf_inv rho e c r tr :
    bsf rho e c r tr ->
    (c < 1 /\ r = OOT) \/ (exists cin cout, c = cin + 1 /\ bs rho e cin r cout).
  Proof.
    intros H. inv H.
    - left. split; [ assumption | reflexivity ].
    - right. do 2 eexists. split; [ reflexivity | eassumption ].
  Qed.

  Lemma bsf_run rho e r cin cout :
    bs rho e cin r cout -> exists tr, bsf rho e (cin + 1) r tr.
  Proof. intros H. eexists. exact (BStepf_run cenv rho e r cin cout H). Qed.

  Lemma wf_inv rho e c r w :
    wstep_fuel rho e c r w ->
    (c < 1 /\ r = OOT /\ w = 0) \/ (exists cin, c = cin + 1 /\ wstep rho e cin r w).
  Proof.
    intros H. inv H.
    - left. auto.
    - right. eexists. split; [ reflexivity | eassumption ].
  Qed.

  Lemma bs_letapp rho x f t ys e cin r tr :
    bs rho (Eletapp x f t ys e) cin r tr ->
    exists rho' fl f' vs xs eb rho'',
      M.get f rho = Some (Vfun rho' fl f') /\ get_list ys rho = Some vs /\
      find_def f' fl = Some (t, xs, eb) /\
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' /\
      ((exists v cin1 cin2 tr1 tr2,
           cin = cin1 + cin2 /\ bsf rho'' eb cin1 (Res v) tr1 /\ bsf (M.set x v rho) e cin2 r tr2) \/
       (r = OOT /\ bsf rho'' eb cin OOT tr)).
  Proof.
    intros H. inv H.
    - do 7 eexists. do 4 (split; [ eassumption | ]). left. do 5 eexists.
      split; [ reflexivity | split; eassumption ].
    - do 7 eexists. do 4 (split; [ eassumption | ]). right. split; [ reflexivity | eassumption ].
  Qed.

  Lemma bs_app rho f t ys cin r tr :
    bs rho (Eapp f t ys) cin r tr ->
    exists rho' fl f' vs xs e rho'',
      M.get f rho = Some (Vfun rho' fl f') /\ get_list ys rho = Some vs /\
      find_def f' fl = Some (t, xs, e) /\
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' /\
      bsf rho'' e cin r tr.
  Proof. intros H. inv H. do 7 eexists. repeat (split; [ eassumption | ]). eassumption. Qed.

  Lemma ws_letapp rho x f t ys e cin r w :
    wstep rho (Eletapp x f t ys e) cin r w ->
    exists rho' fl f' vs xs eb rho'',
      M.get f rho = Some (Vfun rho' fl f') /\ get_list ys rho = Some vs /\
      find_def f' fl = Some (t, xs, eb) /\
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' /\
      ((exists v cin1 cin2 tr,
           cin = cin1 + cin2 /\ bsf rho'' eb cin1 (Res v) tr /\
           wstep_fuel (M.set x v rho) e cin2 r w) \/
       (div rho'' eb /\ r = OOT /\ exists w0, w = S w0 /\ wstep_fuel rho'' eb cin OOT w0) \/
       (~ div rho'' eb /\ r = OOT /\ w = 0 /\ exists tr, bsf rho'' eb cin OOT tr)).
  Proof.
    intros H. inv H; do 7 eexists; do 4 (split; [ eassumption | ]).
    - left. do 4 eexists. split; [ reflexivity | split; eassumption ].
    - right; left. split; [ assumption | split; [ reflexivity | ] ].
      eexists. split; [ reflexivity | eassumption ].
    - right; right. split; [ assumption | ]. do 2 (split; [ reflexivity | ]). eexists. eassumption.
  Qed.

  Lemma ws_app rho f t ys cin r w :
    wstep rho (Eapp f t ys) cin r w ->
    exists rho' fl f' vs xs e rho'',
      M.get f rho = Some (Vfun rho' fl f') /\ get_list ys rho = Some vs /\
      find_def f' fl = Some (t, xs, e) /\
      set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' /\
      ((div rho'' e /\ exists w0, w = S w0 /\ wstep_fuel rho'' e cin r w0) \/
       (~ div rho'' e /\ w = 0 /\ exists tr, bsf rho'' e cin r tr)).
  Proof.
    intros H. inv H; do 7 eexists; do 4 (split; [ eassumption | ]).
    - left. split; [ assumption | ]. eexists. split; [ reflexivity | eassumption ].
    - right. split; [ assumption | split; [ reflexivity | ] ]. eexists. eassumption.
  Qed.

  (** * Facts about evaluation *)

  Lemma bsf_det rho e c r r' tr tr' :
    bsf rho e c r tr -> bsf rho e c r' tr' -> r = r'.
  Proof.
    intros H1 H2. eapply bstep_fuel_deterministic_res in H2; [| exact H1 ]. now destruct H2.
  Qed.

  Lemma bsf_res_det rho e c c' v v' tr tr' :
    bsf rho e c (Res v) tr -> bsf rho e c' (Res v') tr' -> v = v' /\ c = c'.
  Proof.
    intros H1 H2. eapply bstep_fuel_deterministic in H2; [| exact H1 ].
    destruct H2 as [? [? ?]]. auto.
  Qed.

  (* A run that returns has no run with more fuel *)
  Lemma bsf_res_oot rho e c v tr c' tr' :
    bsf rho e c (Res v) tr -> bsf rho e c' OOT tr' -> c' < c.
  Proof.
    intros H1 H2. destruct (Nat.lt_ge_cases c' c) as [Hlt | Hge]; [ assumption | ].
    exfalso. destruct (Nat.eq_dec c c') as [-> | Hneq].
    - eapply bsf_det in H2; [| exact H1 ]. discriminate.
    - eapply (bstep_fuel_gt cenv) in H2; [ exact H2 | exact H1 | ]. change (c < c'). lia.
  Qed.

  Lemma res_not_div rho e c v tr : bsf rho e c (Res v) tr -> ~ div rho e.
  Proof.
    intros Hr Hd. destruct (Hd c) as [tr' Ho]. pose proof (bsf_res_oot _ _ _ _ _ _ _ Hr Ho). lia.
  Qed.

  (** * Programs that run forever *)

  Lemma div_run rho e : div rho e -> forall cin, exists tr, bs rho e cin OOT tr.
  Proof.
    intros Hd cin. destruct (Hd (cin + 1)) as [tr Htr].
    destruct (bsf_inv _ _ _ _ _ Htr) as [[Hlt _] | (cin0 & cout & Heq & Hb)]; [ lia | ].
    assert (cin0 = cin) by lia. subst. eauto.
  Qed.

  Lemma div_constr rho x t ys e vs :
    div rho (Econstr x t ys e) -> get_list ys rho = Some vs -> div (M.set x (Vconstr t vs) rho) e.
  Proof.
    intros Hd Hg cin. destruct (div_run _ _ Hd cin) as [tr Hb]. inv Hb. repeat subst_exp. eauto.
  Qed.

  Lemma div_proj rho x t n y e vs v :
    div rho (Eproj x t n y e) -> M.get y rho = Some (Vconstr t vs) -> nthN vs n = Some v ->
    div (M.set x v rho) e.
  Proof.
    intros Hd Hg Hn cin. destruct (div_run _ _ Hd cin) as [tr Hb]. inv Hb. repeat subst_exp. eauto.
  Qed.

  Lemma div_case rho y cl t vl e n :
    div rho (Ecase y cl) -> M.get y rho = Some (Vconstr t vl) -> find_tag_nth cl t e n ->
    div rho e.
  Proof.
    intros Hd Hg Hf cin. destruct (div_run _ _ Hd cin) as [tr Hb]. inv Hb. repeat subst_exp.
    match goal with
    | Ha : find_tag_nth ?l ?t _ _, Hb : find_tag_nth ?l ?t _ _ |- _ =>
      destruct (find_tag_nth_deterministic _ _ _ _ _ _ Ha Hb); subst
    end. eauto.
  Qed.

  (* A case whose first branch is not taken behaves as the case without this branch *)
  Lemma div_case_tl rho y t e cl t0 vl :
    div rho (Ecase y ((t, e) :: cl)) -> M.get y rho = Some (Vconstr t0 vl) -> t0 <> t ->
    div rho (Ecase y cl).
  Proof.
    intros Hd Hg Hneq cin. destruct (div_run _ _ Hd (cin - 1)) as [tr Hb].
    destruct (Nat.lt_ge_cases cin 1) as [Hlt | Hge].
    - eexists. constructor. exact Hlt.
    - inv Hb. repeat subst_exp.
      match goal with Hf : find_tag_nth _ _ _ _ |- _ => inv Hf; [ contradiction | ] end.
      match goal with Hc : caseConsistent _ _ _ |- _ => inv Hc end.
      assert (Heq : cin = (cin - 1) + 1) by lia. rewrite Heq.
      eapply bsf_run. econstructor; eassumption.
  Qed.

  Lemma div_fun rho B e : div rho (Efun B e) -> div (def_funs B B rho rho) e.
  Proof. intros Hd cin. destruct (div_run _ _ Hd cin) as [tr Hb]. inv Hb. eauto. Qed.

  Lemma div_prim_val rho x p e : div rho (Eprim_val x p e) -> div (M.set x (Vprim p) rho) e.
  Proof. intros Hd cin. destruct (div_run _ _ Hd cin) as [tr Hb]. inv Hb. eauto. Qed.

  Lemma div_app rho f t ys rho' fl f' vs xs e rho'' :
    div rho (Eapp f t ys) ->
    M.get f rho = Some (Vfun rho' fl f') -> get_list ys rho = Some vs ->
    find_def f' fl = Some (t, xs, e) ->
    set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
    div rho'' e.
  Proof.
    intros Hd Hg Hl Hfd Hs cin. destruct (div_run _ _ Hd cin) as [tr Hb].
    inv Hb. repeat subst_exp. eauto.
  Qed.

  (* If the call returns, the rest runs forever *)
  Lemma div_letapp_k rho x f t ys e rho' fl f' vs xs eb rho'' v c1 tr1 :
    div rho (Eletapp x f t ys e) ->
    M.get f rho = Some (Vfun rho' fl f') -> get_list ys rho = Some vs ->
    find_def f' fl = Some (t, xs, eb) ->
    set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
    bsf rho'' eb c1 (Res v) tr1 ->
    div (M.set x v rho) e.
  Proof.
    intros Hd Hg Hl Hfd Hs Hb1 cin. destruct (div_run _ _ Hd (c1 + cin)) as [tr Hb].
    destruct (bs_letapp _ _ _ _ _ _ _ _ _ Hb)
      as (rho0 & fl0 & f0 & vs0 & xs0 & eb0 & rho0'' & Hg0 & Hl0 & Hd0 & Hs0 & Hc).
    rewrite Hg in Hg0. inv Hg0. rewrite Hl in Hl0. inv Hl0.
    rewrite Hfd in Hd0. inv Hd0. rewrite Hs in Hs0. inv Hs0.
    destruct Hc as [(v' & c1' & c2' & tr1' & tr2' & Heq & Hb1' & Hb2') | [_ HbO]].
    - destruct (bsf_res_det _ _ _ _ _ _ _ _ Hb1 Hb1') as [-> ->].
      assert (c2' = cin) by lia. subst. eauto.
    - pose proof (bsf_res_oot _ _ _ _ _ _ _ Hb1 HbO). lia.
  Qed.

  (* A call that does not run forever returns *)
  Lemma letapp_callee_returns rho x f t ys e rho' fl f' vs xs eb rho'' :
    div rho (Eletapp x f t ys e) ->
    M.get f rho = Some (Vfun rho' fl f') -> get_list ys rho = Some vs ->
    find_def f' fl = Some (t, xs, eb) ->
    set_lists xs vs (def_funs fl fl rho' rho') = Some rho'' ->
    ~ div rho'' eb ->
    exists c1 v tr, bsf rho'' eb c1 (Res v) tr.
  Proof.
    intros Hd Hg Hl Hfd Hs Hnd.
    apply not_all_ex_not in Hnd. destruct Hnd as [c0 Hc0].
    destruct (div_run _ _ Hd c0) as [tr Hb].
    destruct (bs_letapp _ _ _ _ _ _ _ _ _ Hb)
      as (rho0 & fl0 & f0 & vs0 & xs0 & eb0 & rho0'' & Hg0 & Hl0 & Hd0 & Hs0 & Hc).
    rewrite Hg in Hg0. inv Hg0. rewrite Hl in Hl0. inv Hl0.
    rewrite Hfd in Hd0. inv Hd0. rewrite Hs in Hs0. inv Hs0.
    destruct Hc as [(v' & c1' & c2' & tr1' & tr2' & Heq & Hb1' & Hb2') | [_ HbO]].
    - eauto.
    - exfalso. apply Hc0. eauto.
  Qed.

  (** * A program that runs forever makes more and more steps that count *)

  Lemma work_progress e :
    forall rho, div rho e -> exists c w, wstep_fuel rho e c OOT w /\ 1 <= w.
  Proof.
    induction e as [x t ys e IHe | y cl | x t n y e IHe | x f t ys e IHe | B e IHe | f t ys
                    | x p e IHe | x p ys e IHe | x ];
      intros rho Hd; destruct (div_run _ _ Hd 0) as [tr Hb].
    - inv Hb. exists 1, 1. split; [| lia ]. apply (Wf_run _ _ _ 0).
      econstructor; [ eassumption | ]. constructor. lia.
    - inv Hb. exists 1, 1. split; [| lia ]. apply (Wf_run _ _ _ 0).
      econstructor; try eassumption. constructor. lia.
    - inv Hb. exists 1, 1. split; [| lia ]. apply (Wf_run _ _ _ 0).
      econstructor; try eassumption. constructor. lia.
    - destruct (bs_letapp _ _ _ _ _ _ _ _ _ Hb)
        as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd & Hs & Hc).
      destruct (classic (div rho'' eb)) as [Hdb | Hdb].
      + exists 1, 1. split; [| lia ]. apply (Wf_run _ _ _ 0).
        eapply W_letapp_oot; try eassumption. constructor. lia.
      + destruct (letapp_callee_returns _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hg Hl Hfd Hs Hdb)
          as (c1 & v & tr1 & Hb1).
        assert (Hdk := div_letapp_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hg Hl Hfd Hs Hb1).
        destruct (IHe _ Hdk) as (c & w & Hw & Hle).
        exists (c1 + c + 1), w. split; [| assumption ].
        apply Wf_run. eapply W_letapp; eassumption.
    - inv Hb. exists 1, 1. split; [| lia ]. apply (Wf_run _ _ _ 0).
      econstructor. constructor. lia.
    - destruct (bs_app _ _ _ _ _ _ _ Hb)
        as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd & Hs & Hb0).
      exists 1, 1. split; [| lia ]. apply (Wf_run _ _ _ 0).
      eapply W_app; try eassumption.
      + eapply div_app; eassumption.
      + constructor. lia.
    - inv Hb. exists 1, 1. split; [| lia ]. apply (Wf_run _ _ _ 0).
      econstructor. constructor. lia.
    - inv Hb.
    - inv Hb.
  Qed.

  Lemma work_step c :
    forall rho e w,
      wstep_fuel rho e c OOT w -> div rho e ->
      exists c' w', wstep_fuel rho e c' OOT w' /\ w < w'.
  Proof.
    induction c as [c IH] using lt_wf_ind. intros rho e w H Hd.
    destruct (wf_inv _ _ _ _ _ H) as [[Hlt [_ ->]] | [cin [-> Hw]]].
    { destruct (work_progress _ _ Hd) as (c' & w' & Hw' & Hle). exists c', w'. split; [ assumption | lia ]. }
    destruct e.
    - inv Hw.
      match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
        edestruct (IH cin) as (c' & w' & Hw' & Hlt); [ lia | exact Hk | eapply div_constr; eassumption | ] end.
      exists (c' + 1), (S w'). split; [| lia ]. apply Wf_run. econstructor; eassumption.
    - inv Hw.
      match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
        edestruct (IH cin) as (c' & w' & Hw' & Hlt); [ lia | exact Hk | eapply div_case; eassumption | ] end.
      exists (c' + 1), (S w'). split; [| lia ]. apply Wf_run. econstructor; eassumption.
    - inv Hw.
      match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
        edestruct (IH cin) as (c' & w' & Hw' & Hlt); [ lia | exact Hk | eapply div_proj; eassumption | ] end.
      exists (c' + 1), (S w'). split; [| lia ]. apply Wf_run. econstructor; eassumption.
    - destruct (ws_letapp _ _ _ _ _ _ _ _ _ Hw)
        as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd & Hs & Hc).
      destruct Hc as [(vr & a1 & b1 & tr1 & -> & Hb1 & Hk1)
                     | [[Hdb [_ (w0 & -> & Hb1)]]
                     | [Hdb [_ [-> [tr1 Hb1]]]]]].
      + assert (Hdk := div_letapp_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hg Hl Hfd Hs Hb1).
        edestruct (IH b1) as (c' & w' & Hw' & Hlt); [ lia | exact Hk1 | exact Hdk | ].
        exists (a1 + c' + 1), w'. split; [| lia ].
        apply Wf_run. eapply W_letapp; eassumption.
      + edestruct (IH cin) as (c' & w' & Hw' & Hlt); [ lia | exact Hb1 | exact Hdb | ].
        exists (c' + 1), (S w'). split; [| lia ].
        apply Wf_run. eapply W_letapp_oot; eassumption.
      + destruct (letapp_callee_returns _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hg Hl Hfd Hs Hdb)
          as (c1 & vr & tr2 & Ht1).
        assert (Hdk := div_letapp_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hg Hl Hfd Hs Ht1).
        destruct (work_progress _ _ Hdk) as (c2 & w2 & Hw2 & Hle2).
        exists (c1 + c2 + 1), w2. split; [| lia ].
        apply Wf_run. eapply W_letapp; eassumption.
    - inv Hw.
      match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
        edestruct (IH cin) as (c' & w' & Hw' & Hlt); [ lia | exact Hk | eapply div_fun; eassumption | ] end.
      exists (c' + 1), (S w'). split; [| lia ]. apply Wf_run. econstructor; eassumption.
    - destruct (ws_app _ _ _ _ _ _ _ Hw)
        as (rho' & fl & f' & vs & xs & eb & rho'' & Hg & Hl & Hfd & Hs & Hc).
      destruct Hc as [[Hdb (w0 & -> & Hb1)] | [Hdb _]].
      + edestruct (IH cin) as (c' & w' & Hw' & Hlt); [ lia | exact Hb1 | exact Hdb | ].
        exists (c' + 1), (S w'). split; [| lia ]. apply Wf_run. eapply W_app; eassumption.
      + exfalso. apply Hdb. eapply div_app; eassumption.
    - inv Hw.
      match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
        edestruct (IH cin) as (c' & w' & Hw' & Hlt); [ lia | exact Hk | eapply div_prim_val; eassumption | ] end.
      exists (c' + 1), (S w'). split; [| lia ]. apply Wf_run. econstructor; eassumption.
    - inv Hw.
    - inv Hw.
  Qed.

  Theorem work_unbounded rho e :
    div rho e -> forall n, exists c w, wstep_fuel rho e c OOT w /\ n <= w.
  Proof.
    intros Hd n. induction n as [| n IHn].
    - exists 0, 0. split; [ constructor; lia | lia ].
    - destruct IHn as (c & w & Hw & Hle).
      destruct (work_step _ _ _ _ Hw Hd) as (c' & w' & Hw' & Hlt).
      exists c', w'. split; [ assumption | lia ].
  Qed.

  (* The bound gives divergence preservation *)
  Lemma div_bound_post_div : post_div_bound cenv div_bound.
  Proof.
    intros e1 rho1 e2 rho2 Hd n. destruct (work_unbounded _ _ Hd n) as (c & w & Hw & Hle).
    exists c. intros c2 t1 t2 HP. unfold div_bound in HP. specialize (HP Hd _ _ Hw).
    exists (c2 - n). change (c2 = (c2 - n) + n). lia.
  Qed.

  (** * Properties of the bound *)

  Ltac fuel_nat :=
    repeat match goal with
           | H : context [ @algebra.plus _ nat _ ?a ?b ] |- _ =>
             change (@algebra.plus _ nat _ a b) with (a + b) in H
           | |- context [ @algebra.plus _ nat _ ?a ?b ] =>
             change (@algebra.plus _ nat _ a b) with (a + b)
           | H : context [ @algebra.one nat _ ?e ] |- _ =>
             change (@algebra.one nat _ e) with 1 in H
           | |- context [ @algebra.one nat _ ?e ] =>
             change (@algebra.one nat _ e) with 1
           end.

  (* The bound does not look at the target *)
  Lemma div_bound_tgt e1 rho1 c1 t1 t1' e2 rho2 c2 t2 e2' rho2' c2' t2' :
    div_bound (e1, rho1, c1, t1) (e2, rho2, c2, t2) ->
    c2 <= c2' ->
    div_bound (e1, rho1, c1, t1') (e2', rho2', c2', t2').
  Proof.
    intros HP Hle Hd r w Hw. specialize (HP Hd _ _ Hw). lia.
  Qed.

  (* A source that does not run forever satisfies it *)
  Lemma div_bound_not_div e1 rho1 c1 t1 e2 rho2 c2 t2 :
    ~ div rho1 e1 -> div_bound (e1, rho1, c1, t1) (e2, rho2, c2, t2).
  Proof. intros Hnd Hd. contradiction. Qed.

  (* The source makes a call that returns, the target does not *)
  Lemma div_bound_letapp_l x f t ys e1 rho1 e2 rho2 rhoc fl h vs xs e_b rhoc' v c1 c1' c2 tr tr1 tr1' tr2 :
    M.get f rho1 = Some (Vfun rhoc fl h) ->
    get_list ys rho1 = Some vs ->
    find_def h fl = Some (t, xs, e_b) ->
    set_lists xs vs (def_funs fl fl rhoc rhoc) = Some rhoc' ->
    bsf rhoc' e_b c1 (Res v) tr ->
    div_bound (e1, M.set x v rho1, c1', tr1) (e2, rho2, c2, tr2) ->
    div_bound (Eletapp x f t ys e1, rho1, c1 + c1' + 1, tr1') (e2, rho2, c2, tr2).
  Proof.
    intros Hg Hl Hfd Hs Hrun HP Hd r w Hw.
    destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1 + c1') by lia. subst.
    destruct (ws_letapp _ _ _ _ _ _ _ _ _ Hws)
      as (rho' & fl' & f0 & vs' & xs' & eb & rho'' & Hg' & Hl' & Hfd' & Hs' & Hc).
    rewrite Hg in Hg'. inv Hg'. rewrite Hl in Hl'. inv Hl'.
    rewrite Hfd in Hfd'. inv Hfd'. rewrite Hs in Hs'. inv Hs'.
    destruct Hc as [(v' & a & b & tr0 & Hab & Hb & Hk)
                   | [[Hdb _] | [_ [_ [_ [tr0 Hb]]]]]].
    - destruct (bsf_res_det _ _ _ _ _ _ _ _ Hrun Hb) as [-> ->].
      assert (b = c1') by lia. subst.
      eapply HP; [| exact Hk ]. eapply div_letapp_k; eassumption.
    - exfalso. eapply res_not_div; eassumption.
    - pose proof (bsf_res_oot _ _ _ _ _ _ _ Hrun Hb). lia.
  Qed.

  (* The source runs out of fuel in a call that does not run forever *)
  Lemma div_bound_letapp_oot_l x f t ys e1 rho1 e2 rho2 rhoc fl h vs xs e_b rhoc' c1 c2 tr1 tr2 :
    M.get f rho1 = Some (Vfun rhoc fl h) ->
    get_list ys rho1 = Some vs ->
    find_def h fl = Some (t, xs, e_b) ->
    set_lists xs vs (def_funs fl fl rhoc rhoc) = Some rhoc' ->
    ~ div rhoc' e_b ->
    (exists tr, bsf rhoc' e_b c1 OOT tr) ->
    div_bound (Eletapp x f t ys e1, rho1, c1 + 1, tr1) (e2, rho2, c2, tr2).
  Proof.
    intros Hg Hl Hfd Hs Hnd [tr Hrun] Hd r w Hw.
    destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst.
    destruct (ws_letapp _ _ _ _ _ _ _ _ _ Hws)
      as (rho' & fl' & f0 & vs' & xs' & eb & rho'' & Hg' & Hl' & Hfd' & Hs' & Hc).
    rewrite Hg in Hg'. inv Hg'. rewrite Hl in Hl'. inv Hl'.
    rewrite Hfd in Hfd'. inv Hfd'. rewrite Hs in Hs'. inv Hs'.
    destruct Hc as [(v' & a & b & tr0 & Hab & Hb & Hk)
                   | [[Hdb _] | [_ [_ [-> _]]]]].
    - pose proof (bsf_res_oot _ _ _ _ _ _ _ Hb Hrun). lia.
    - contradiction.
    - lia.
  Qed.

  Lemma div_bound_constr : post_constr_compat div_bound div_bound.
  Proof.
    intros x t ys e1 rho1 x' t' ys' e2 rho2 vs vs' c1 c2 cout1 cout2 Hg1 Hg2 HP Hd r w Hw.
    fuel_nat. destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst. inv Hws. repeat subst_exp.
    match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
      apply HP in Hk; [| eapply div_constr; eassumption ] end. lia.
  Qed.

  Lemma div_bound_proj : post_proj_compat div_bound div_bound.
  Proof.
    intros x t n y e1 rho1 x' t' n' y' e2 rho2 vs v1 v2 c1 c2 cout1 cout2 Hg1 Hn1 HP Hd r w Hw.
    fuel_nat. destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst. inv Hws. repeat subst_exp.
    match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
      apply HP in Hk; [| eapply div_proj; eassumption ] end. lia.
  Qed.

  Lemma div_bound_fun : post_fun_compat div_bound div_bound.
  Proof.
    intros B1 e1 rho1 B2 e2 rho2 c1 c2 cout1 cout2 HP Hd r w Hw.
    fuel_nat. destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst. inv Hws.
    match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
      apply HP in Hk; [| eapply div_fun; eassumption ] end. lia.
  Qed.

  Lemma div_bound_primval : post_primval_compat div_bound div_bound.
  Proof.
    intros x p e1 rho1 x' p' e2 rho2 c1 c2 cout1 cout2 HP Hd r w Hw.
    fuel_nat. destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst. inv Hws.
    match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
      apply HP in Hk; [| eapply div_prim_val; eassumption ] end. lia.
  Qed.

  Lemma div_bound_OOT : post_OOT div_bound.
  Proof.
    intros e1 rho1 e2 rho2 c Hlt Hd r w Hw. change (c < 1) in Hlt.
    destruct (wf_inv _ _ _ _ _ Hw) as [[_ [_ ->]] | [cin [Heq _]]]; lia.
  Qed.

  Lemma div_bound_base : post_base div_bound.
  Proof.
    intros x rho1 y rho2 Hd r w Hw. fuel_nat.
    destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    inv Hws. lia.
  Qed.

  Lemma div_bound_case_hd : post_case_compat_hd div_bound div_bound.
  Proof.
    intros x t e1 B1 rho1 x' t' e2 B2 rho2 vl c1 c2 cout1 cout2 Hg HP Hd r w Hw.
    fuel_nat. destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst. inv Hws. repeat subst_exp.
    match goal with Hf : find_tag_nth _ _ _ _ |- _ => inv Hf; [| contradiction ] end.
    match goal with Hk : wstep_fuel _ _ _ _ _ |- _ =>
      apply HP in Hk; [| eapply div_case; [ eassumption | eassumption | constructor ] ] end. lia.
  Qed.

  Lemma div_bound_case_tl : post_case_compat_tl div_bound div_bound.
  Proof.
    intros x t e1 B1 rho1 x' t' e2 B2 rho2 t0 vl c1 c2 cout1 cout2 Hg Hneq HP Hd r w Hw.
    destruct (wf_inv _ _ _ _ _ Hw) as [[_ [_ ->]] | [cin [-> Hws]]]; [ lia | ].
    inv Hws. repeat subst_exp.
    match goal with Hf : find_tag_nth _ _ _ _ |- _ => inv Hf; [ contradiction | ] end.
    match goal with Hc : caseConsistent _ _ _ |- _ => inv Hc end.
    eapply HP.
    - eapply div_case_tl; eassumption.
    - apply Wf_run. econstructor; eassumption.
  Qed.

  Lemma div_bound_app : post_app_compat div_bound div_bound.
  Proof.
    intros x t ys rho1 x' t' ys' rho2 xs e1 e2 rhoc1 rhoc2 fl f vs rhoc1' c1 c2 cout1 cout2
           Hg Hl Hfd Hs HP Hd r w Hw.
    fuel_nat. destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst.
    destruct (ws_app _ _ _ _ _ _ _ Hws)
      as (rho' & fl' & f' & vs' & xs' & eb & rho'' & Hg' & Hl' & Hfd' & Hs' & Hc).
    rewrite Hg in Hg'. inv Hg'. rewrite Hl in Hl'. inv Hl'.
    rewrite Hfd in Hfd'. inv Hfd'. rewrite Hs in Hs'. inv Hs'.
    destruct Hc as [[Hdb (w0 & -> & Hb)] | [_ [-> _]]]; [| lia ].
    apply HP in Hb; [| exact Hdb ]. lia.
  Qed.

  Lemma div_bound_letapp : post_letapp_compat cenv div_bound div_bound div_bound.
  Proof.
    intros x f t ys e1 rho1 x' f' t' ys' e2 rho2 xs e_b1 v1 e_b2 v2 rhoc1 rhoc2 fl h vs rhoc1'
           c1 c1' c2 c2' cout1 cout2 cout1' cout2' Hg Hl Hfd Hs Hrun HPG HP.
    fuel_nat. intros Hd r w Hw.
    assert (Hb : div_bound (Eletapp x f t ys e1, rho1, c1 + c1' + 1, cout1)
                           (e2, M.set x' v2 rho2, c2', cout2')).
    { eapply div_bound_letapp_l; eassumption. }
    specialize (Hb Hd _ _ Hw). lia.
  Qed.

  Lemma div_bound_letapp_OOT : post_letapp_compat_OOT cenv div_bound div_bound.
  Proof.
    intros x f t ys e1 rho1 x' f' t' ys' e2 rho2 xs e_b1 e_b2 rhoc1 rhoc2 fl h vs rhoc1'
           c1 c2 cout1 cout2 Hg Hl Hfd Hs Hrun HPG Hd r w Hw.
    fuel_nat. destruct (wf_inv _ _ _ _ _ Hw) as [[Hlt _] | [cin [Heq Hws]]]; [ lia | ].
    assert (cin = c1) by lia. subst.
    destruct (ws_letapp _ _ _ _ _ _ _ _ _ Hws)
      as (rho' & fl' & f0 & vs' & xs' & eb & rho'' & Hg' & Hl' & Hfd' & Hs' & Hc).
    rewrite Hg in Hg'. inv Hg'. rewrite Hl in Hl'. inv Hl'.
    rewrite Hfd in Hfd'. inv Hfd'. rewrite Hs in Hs'. inv Hs'.
    destruct Hc as [(v' & a & b & tr0 & Hab & Hb & Hk)
                   | [[Hdb [_ (w0 & -> & Hb)]] | [_ [_ [-> _]]]]].
    - pose proof (bsf_res_oot _ _ _ _ _ _ _ Hb Hrun). lia.
    - apply HPG in Hb; [| exact Hdb ]. lia.
    - lia.
  Qed.

  Global Instance div_bound_compat :
    @Post_properties cenv nat fuel_res (nat * nat) trace_res div_bound div_bound div_bound.
  Proof.
    constructor.
    - apply div_bound_constr.
    - apply div_bound_proj.
    - apply div_bound_fun.
    - apply div_bound_case_hd.
    - apply div_bound_case_tl.
    - apply div_bound_app.
    - apply div_bound_letapp.
    - apply div_bound_letapp_OOT.
    - apply div_bound_primval.
    - apply div_bound_OOT.
    - apply div_bound_base.
    - intros x y H. exact H.
  Qed.

  (** * Steps that only the target makes *)

  Lemma bsf_oot0 rho e : exists tr, bsf rho e 0 OOT tr.
  Proof. eexists. apply BStepf_OOT. change (0 < 1). lia. Qed.

  Lemma bsf_halt rho v v2 : M.get v rho = Some v2 -> exists tr, bsf rho (Ehalt v) 1 (Res v2) tr.
  Proof.
    intros Hg. destruct (bsf_run _ _ _ _ _ (BStept_halt cenv v v2 rho Hg)) as [tr Htr].
    exists tr. exact Htr.
  Qed.

  (* No fuel, no steps that count *)
  Lemma div_bound_oot0 e1 rho1 c t1 e2 rho2 c2 t2 :
    c < 1 -> div_bound (e1, rho1, c, t1) (e2, rho2, c2, t2).
  Proof.
    intros Hlt Hd r w Hw. destruct (wf_inv _ _ _ _ _ Hw) as [[_ [_ ->]] | [cin [Heq _]]]; lia.
  Qed.

  (* The target makes a call that returns, the source does not *)
  Lemma preord_exp_letapp_r k e1 rho1 x f t ys e2 rho2 rhoc B f' vs xs eb rhoc' c v tr :
    M.get f rho2 = Some (Vfun rhoc B f') -> get_list ys rho2 = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    bsf rhoc' eb c (Res v) tr ->
    preord_exp cenv div_bound div_bound k (e1, rho1) (e2, M.set x v rho2) ->
    preord_exp cenv div_bound div_bound k (e1, rho1) (Eletapp x f t ys e2, rho2).
  Proof.
    intros Hg Hl Hfd Hs Hrun Hrel r cin cout Hle Hb.
    destruct (Hrel r cin cout Hle Hb) as (r2 & cin2 & cout2 & Hb2 & HP & Hr).
    destruct (bsf_run _ _ _ _ _
                (BStept_letapp cenv rhoc B f' vs xs eb e2 rhoc' rho2 x f t ys v r2 c cin2 tr cout2
                               Hg Hl Hfd Hs Hrun Hb2)) as [tr' Htr'].
    exists r2, (c + cin2 + 1), tr'. split; [ exact Htr' | split; [| exact Hr ] ].
    eapply div_bound_tgt; [ exact HP | lia ].
  Qed.

  (* A variable that the change of environments does not touch *)
  Lemma preord_var_env_get_eq k rho1 rho2 rho1' rho2' z z' :
    preord_var_env cenv div_bound k rho1 rho2 z z' ->
    M.get z rho1' = M.get z rho1 -> M.get z' rho2' = M.get z' rho2 ->
    preord_var_env cenv div_bound k rho1' rho2' z z'.
  Proof. intros H E1 E2 v1 Hg. rewrite E1 in Hg. rewrite E2. exact (H v1 Hg). Qed.

End DivBound.
