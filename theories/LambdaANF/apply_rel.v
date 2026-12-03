(* The value relation of the apply pass: [preord_val], plus one case that relates a closure
   record of the source to a record with a second entry *)

From Stdlib Require Import NArith.BinNat Relations.Relations Lists.List micromega.Lia
     Sets.Ensembles Arith.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.term_util LambdaANF.identifiers
        LambdaANF.map_util LambdaANF.Ensembles_util LambdaANF.List_util LambdaANF.tactics
        LambdaANF.set_util LambdaANF.algebra LambdaANF.logical_relations LambdaANF.bounds
        LambdaANF.div_bound.

Import ListNotations.

Close Scope Z_scope.

(** * Runs with natural numbers as fuel *)

Section Runs.

  Context (ce : ctor_env).

  Notation bsf := (@bstep_fuel ce nat fuel_res (nat * nat) trace_res).
  Notation bs := (@bstep ce nat fuel_res (nat * nat) trace_res).

  Lemma run_constr rho x t ys e vs c r tr :
    get_list ys rho = Some vs -> bsf (M.set x (Vconstr t vs) rho) e c r tr ->
    exists tr', bsf rho (Econstr x t ys e) (c + 1) r tr'.
  Proof. intros Hg Hb. eapply bsf_run. econstructor; eauto. Qed.

  Lemma run_proj rho x t n y e vs v c r tr :
    M.get y rho = Some (Vconstr t vs) -> nthN vs n = Some v -> bsf (M.set x v rho) e c r tr ->
    exists tr', bsf rho (Eproj x t n y e) (c + 1) r tr'.
  Proof. intros Hg Hn Hb. eapply bsf_run. econstructor; eauto. Qed.

  Lemma run_case rho y bs t vs e n c r tr :
    M.get y rho = Some (Vconstr t vs) -> caseConsistent ce bs t -> find_tag_nth bs t e n ->
    bsf rho e c r tr ->
    exists tr', bsf rho (Ecase y bs) (c + 1) r tr'.
  Proof. intros Hg Hc Hf Hb. eapply bsf_run. econstructor; eauto. Qed.

  Lemma run_fun rho B e c r tr :
    bsf (def_funs B B rho rho) e c r tr -> exists tr', bsf rho (Efun B e) (c + 1) r tr'.
  Proof. intros Hb. eapply bsf_run. econstructor; eauto. Qed.

  Lemma run_prim_val rho x p e c r tr :
    bsf (M.set x (Vprim p) rho) e c r tr -> exists tr', bsf rho (Eprim_val x p e) (c + 1) r tr'.
  Proof. intros Hb. eapply bsf_run. econstructor; eauto. Qed.

  Lemma run_app rho f t ys rhoc B f' vs xs eb rhoc' c r tr :
    M.get f rho = Some (Vfun rhoc B f') -> get_list ys rho = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    bsf rhoc' eb c r tr ->
    exists tr', bsf rho (Eapp f t ys) (c + 1) r tr'.
  Proof. intros Hg Hl Hfd Hs Hb. eapply bsf_run. econstructor; eauto. Qed.

  Lemma run_letapp rho x f t ys e rhoc B f' vs xs eb rhoc' v c1 c2 r tr1 tr2 :
    M.get f rho = Some (Vfun rhoc B f') -> get_list ys rho = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    bsf rhoc' eb c1 (Res v) tr1 -> bsf (M.set x v rho) e c2 r tr2 ->
    exists tr', bsf rho (Eletapp x f t ys e) (c1 + c2 + 1) r tr'.
  Proof.
    intros Hg Hl Hfd Hs Hb1 Hb2.
    exact (bsf_run ce _ _ _ _ _
             (BStept_letapp ce rhoc B f' vs xs eb e rhoc' rho x f t ys v r c1 c2 tr1 tr2
                            Hg Hl Hfd Hs Hb1 Hb2)).
  Qed.

  Lemma run_letapp_oot rho x f t ys e rhoc B f' vs xs eb rhoc' c tr :
    M.get f rho = Some (Vfun rhoc B f') -> get_list ys rho = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    bsf rhoc' eb c OOT tr ->
    exists tr', bsf rho (Eletapp x f t ys e) (c + 1) OOT tr'.
  Proof.
    intros Hg Hl Hfd Hs Hb. eapply bsf_run. eapply BStept_letapp_oot; eauto.
  Qed.

  (* A table with more constructors accepts the same case *)
  Lemma caseConsistent_ext (ce' : ctor_env) bs t :
    (forall c i, M.get c ce = Some i -> M.get c ce' = Some i) ->
    caseConsistent ce bs t -> caseConsistent ce' bs t.
  Proof.
    intros Hext H. induction H; [ constructor |]. econstructor; eauto.
  Qed.

  Lemma caseConsistent_tag bs t e n :
    caseConsistent ce bs t -> find_tag_nth bs t e n -> exists i, M.get t ce = Some i.
  Proof. intros H Hf. inv Hf; inv H; eauto. Qed.

End Runs.

Section ApRel.

  (* The source runs with the table [cenv], the target with [cenv'] *)
  Context (cenv cenv' : ctor_env).

  (* The two closure constructors and the tag of the second entries *)
  Context (clo_tag c2 : ctor_tag) (t3 : fun_tag).

  Notation bsf1 := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation bsf2 := (@bstep_fuel cenv' nat fuel_res (nat * nat) trace_res).

  Definition ap_res (val_rel : nat -> val -> val -> Prop) (k : nat) (r1 r2 : @res val) : Prop :=
    match r1, r2 with
    | OOT, OOT => True
    | Res v1, Res v2 => val_rel k v1 v2
    | _, _ => False
    end.

  Definition ap_exp' (val_rel : nat -> val -> val -> Prop) (k : nat) (p1 p2 : exp * env) : Prop :=
    let '(e1, rho1) := p1 in
    let '(e2, rho2) := p2 in
    forall r1 cin cout,
      cin <= k -> bsf1 rho1 e1 cin r1 cout ->
      exists r2 cin' cout',
        bsf2 rho2 e2 cin' r2 cout' /\ cin <= cin' /\ ap_res val_rel (k - cin) r1 r2.

  (* Names for the two calls below *)
  Definition vF : var := 1%positive.
  Definition vE : var := 2%positive.
  Definition vA : var := 3%positive.
  Definition vB : var := 4%positive.
  Definition vY : var := 5%positive.
  Definition vC : var := 6%positive.
  Definition vN : var := 7%positive.

  (* Source: y := f(env, a); code := y.0; env' := y.1; code(env', b) *)
  Definition two_calls (ta tb : fun_tag) : exp :=
    Eletapp vY vF ta [vE; vA]
            (Eproj vC clo_tag 0%N vY (Eproj vN clo_tag 1%N vY (Eapp vC tb [vN; vB]))).

  (* Target: g2(env, a, b) *)
  Definition one_call : exp := Eapp vF t3 [vE; vA; vB].

  Definition call_env (f e a b : val) : env :=
    M.set vF f (M.set vE e (M.set vA a (M.set vB b (M.empty val)))).

  Definition is_fun (v : val) : Prop :=
    match v with
    | Vfun _ _ _ => True
    | _ => False
    end.

  Fixpoint ap_val (k : nat) (v1 v2 : val) {struct k} : Prop :=
    let fix ap_val_aux (v1 v2 : val) {struct v1} : Prop :=
        let fix Forall2_aux vs1 vs2 :=
            match vs1, vs2 with
            | [], [] => True
            | v1 :: vs1, v2 :: vs2 => ap_val_aux v1 v2 /\ Forall2_aux vs1 vs2
            | _, _ => False
            end
        in
        match v1, v2 with
        | Vfun rho1 defs1 f1, Vfun rho2 defs2 f2 =>
          forall (vs1 vs2 : list val) (j : nat) (t : fun_tag)
                 (xs1 : list var) (e1 : exp) (rho1' : env),
            List.length vs1 = List.length vs2 ->
            find_def f1 defs1 = Some (t, xs1, e1) ->
            Some rho1' = set_lists xs1 vs1 (def_funs defs1 defs1 rho1 rho1) ->
            exists (xs2 : list var) (e2 : exp) (rho2' : env),
              find_def f2 defs2 = Some (t, xs2, e2) /\
              Some rho2' = set_lists xs2 vs2 (def_funs defs2 defs2 rho2 rho2) /\
              match k with
              | 0 => True
              | S k =>
                let R := ap_val (k - (k - j)) in
                j < S k ->
                Forall2 R vs1 vs2 ->
                ap_exp' ap_val (k - (k - j)) (e1, rho1') (e2, rho2')
              end
        | Vconstr t1 vs1, Vconstr t2 vs2 =>
          (t1 = t2 /\ Forall2_aux vs1 vs2) \/
          (t1 = clo_tag /\ t2 = c2 /\
           match vs1, vs2 with
           | [f1; e1], [f2; e2; g2] =>
             is_fun f1 /\ ap_val_aux f1 f2 /\ ap_val_aux e1 e2 /\
             match k with
             | 0 => True
             | S k =>
               forall (j : nat) (ta tb : fun_tag) (a1 a2 b1 b2 : val),
                 j < S k ->
                 ap_val (k - (k - j)) a1 a2 ->
                 ap_val (k - (k - j)) b1 b2 ->
                 ap_exp' ap_val (k - (k - j))
                         (two_calls ta tb, call_env f1 e1 a1 b1)
                         (one_call, call_env g2 e2 a2 b2)
             end
           | _, _ => False
           end)
        | Vint n1, Vint n2 => n1 = n2
        | Vprim p, Vprim p' => p = p'
        | _, _ => False
        end
    in ap_val_aux v1 v2.

  Notation ap_exp := (ap_exp' ap_val).

  (* The second entry [g2] does the work of the two calls of the source closure *)
  Definition second_entry (k : nat) (f1 e1 g2 e2 : val) : Prop :=
    forall (j : nat) (ta tb : fun_tag) (a1 a2 b1 b2 : val),
      j < k ->
      ap_val j a1 a2 ->
      ap_val j b1 b2 ->
      ap_exp j (two_calls ta tb, call_env f1 e1 a1 b1) (one_call, call_env g2 e2 a2 b2).

  Definition ap_val' (k : nat) (v1 v2 : val) : Prop :=
    match v1, v2 with
    | Vfun rho1 defs1 f1, Vfun rho2 defs2 f2 =>
      forall (vs1 vs2 : list val) j (t : fun_tag) (xs1 : list var) (e1 : exp) (rho1' : env),
        List.length vs1 = List.length vs2 ->
        find_def f1 defs1 = Some (t, xs1, e1) ->
        Some rho1' = set_lists xs1 vs1 (def_funs defs1 defs1 rho1 rho1) ->
        exists (xs2 : list var) (e2 : exp) (rho2' : env),
          find_def f2 defs2 = Some (t, xs2, e2) /\
          Some rho2' = set_lists xs2 vs2 (def_funs defs2 defs2 rho2 rho2) /\
          (j < k -> Forall2 (ap_val j) vs1 vs2 -> ap_exp j (e1, rho1') (e2, rho2'))
    | Vconstr t1 vs1, Vconstr t2 vs2 =>
      (t1 = t2 /\ Forall2 (ap_val k) vs1 vs2) \/
      (t1 = clo_tag /\ t2 = c2 /\
       exists f1 e1 f2 e2 g2,
         vs1 = [f1; e1] /\ vs2 = [f2; e2; g2] /\
         is_fun f1 /\ ap_val k f1 f2 /\ ap_val k e1 e2 /\
         second_entry k f1 e1 g2 e2)
    | Vint n1, Vint n2 => n1 = n2
    | Vprim p, Vprim p' => p = p'
    | _, _ => False
    end.

  Lemma Forall2_aux_eq k vs1 vs2 :
    (fix Forall2_aux (vs1 vs2 : list val) {struct vs1} : Prop :=
       match vs1, vs2 with
       | [], [] => True
       | v1 :: vs1, v2 :: vs2 => ap_val k v1 v2 /\ Forall2_aux vs1 vs2
       | _, _ => False
       end) vs1 vs2 <-> Forall2 (ap_val k) vs1 vs2.
  Proof.
    revert vs2. induction vs1 as [| v1 vs1 IH]; intros [| v2 vs2]; split; intros H;
      try (now inv H); try now constructor.
    - destruct H as [H1 H2]. constructor; [ assumption | now apply IH ].
    - inv H. split; [ assumption | now apply IH ].
  Qed.

  Lemma ap_val_eq (k : nat) (v1 v2 : val) : ap_val k v1 v2 <-> ap_val' k v1 v2.
  Proof.
    destruct k as [| k]; destruct v1; destruct v2;
      try (split; intros H; (now simpl in H; inv H)); try reflexivity.
    - (* constructors, k = 0 *)
      split; intros [[Heq Hall] | [Heq1 [Heq2 Hc]]].
      + left. split; [ assumption | ]. now apply (Forall2_aux_eq 0).
      + right. split; [ assumption | split; [ assumption | ] ].
        destruct l as [| f1 [| e1 [| ? ?]]]; try contradiction.
        destruct l0 as [| f2 [| e2 [| g2 [| ? ?]]]]; try contradiction.
        destruct Hc as [Hfn [Hvf [He _]]].
        do 5 eexists. split; [ reflexivity | split; [ reflexivity | ] ].
        split; [ exact Hfn | split; [ exact Hvf | split; [ exact He | ] ] ].
        intros j ta tb a1 a2 b1 b2 Hlt. lia.
      + left. split; [ assumption | ]. now apply (Forall2_aux_eq 0).
      + right. destruct Hc as [f1 [e1 [f2 [e2 [g2 [-> [-> [Hfn [Hvf [He _]]]]]]]]]].
        split; [ assumption | split; [ assumption | ] ].
        split; [ exact Hfn | split; [ exact Hvf | split; [ exact He | exact I ] ] ].
    - (* functions, k = 0 *)
      split; intros Hpre; simpl; intros;
        edestruct (Hpre vs1 vs2 0) as [xs2 [e2 [rho' [H1' [H2' H3']]]]];
        eauto; do 3 eexists; repeat split; eauto; intros Hc; exfalso; lia.
    - (* constructors, S k *)
      split; intros [[Heq Hall] | [Heq1 [Heq2 Hc]]].
      + left. split; [ assumption | ]. now apply (Forall2_aux_eq (S k)).
      + right. split; [ assumption | split; [ assumption | ] ].
        destruct l as [| f1 [| e1 [| ? ?]]]; try contradiction.
        destruct l0 as [| f2 [| e2 [| g2 [| ? ?]]]]; try contradiction.
        destruct Hc as [Hfn [Hvf [He Hs]]].
        do 5 eexists. split; [ reflexivity | split; [ reflexivity | ] ].
        split; [ exact Hfn | split; [ exact Hvf | split; [ exact He | ] ] ].
        intros j ta tb a1 a2 b1 b2 Hlt Ha Hb.
        assert (Heq : k - (k - j) = j) by lia.
        specialize (Hs j ta tb a1 a2 b1 b2 Hlt). rewrite Heq in Hs. now apply Hs.
      + left. split; [ assumption | ]. now apply (Forall2_aux_eq (S k)).
      + right. destruct Hc as [f1 [e1 [f2 [e2 [g2 [-> [-> [Hfn [Hvf [He Hs]]]]]]]]]].
        split; [ assumption | split; [ assumption | ] ].
        split; [ exact Hfn | split; [ exact Hvf | split; [ exact He | ] ] ].
        intros j ta tb a1 a2 b1 b2 Hlt Ha Hb.
        assert (Heq : k - (k - j) = j) by lia. rewrite Heq in *.
        now apply Hs.
    - (* functions, S k *)
      split; intros Hpre; simpl; intros;
        (edestruct Hpre as [xs2 [e2 [rho' [H1' [H2' H3']]]]]; eauto;
         do 3 eexists; do 2 (split; eauto); intros Hleq Hvf2 v1 cin cout Hleq' Hstep;
         (assert (Heq : k - (k - j) = j) by lia); rewrite Heq in *;
         eapply H3'; eauto).
  Qed.

  Global Opaque ap_val.

  (* The relation holds at smaller indices *)
  Lemma ap_val_monotonic (k : nat) :
    forall v1 v2 j, ap_val k v1 v2 -> j <= k -> ap_val j v1 v2.
  Proof.
    intros v1. induction v1 using val_ind'; intros v2 j Hpre Hleq;
      rewrite ap_val_eq in *; destruct v2; try (simpl in *; contradiction); eauto.
    - (* a constructor without fields *)
      destruct Hpre as [[Heq Hall] | [Heq1 [Heq2 Hc]]].
      + left. split; [ assumption | ]. inv Hall. constructor.
      + destruct Hc as (f1 & e1 & f2 & e2 & g2 & Hnil & _). discriminate.
    - (* a constructor with fields *)
      destruct Hpre as [[Heq Hall] | [Heq1 [Heq2 Hc]]].
      + subst. left. split; [ reflexivity | ].
        destruct l0 as [| v2 l2]; [ now inv Hall | ].
        assert (Hhd : ap_val k v1 v2) by (now inv Hall).
        assert (Htl : Forall2 (ap_val k) l l2) by (now inv Hall).
        constructor.
        * eapply IHv1; eassumption.
        * assert (Hl : ap_val j (Vconstr c l) (Vconstr c l2)).
          { eapply IHv0; [| eassumption ]. rewrite ap_val_eq. left. split; [ reflexivity | assumption ]. }
          rewrite ap_val_eq in Hl. destruct Hl as [[_ Hl] | [Hc1 [Hc2 Hl]]]; [ assumption | ].
          destruct Hl as (f1 & e1 & f2 & e2 & g2 & -> & -> & _).
          apply Forall2_length in Htl. simpl in Htl. discriminate.
      + subst. right. destruct Hc as (f1 & e1 & f2 & e2 & g2 & Hl1 & Hl2 & Hfn & Hvf & Hve & Hs).
        inv Hl1. split; [ reflexivity | split; [ reflexivity | ] ].
        do 5 eexists. split; [ reflexivity | split; [ reflexivity | ] ].
        split; [ exact Hfn | ]. split; [ eapply IHv1; eassumption | ].
        split.
        * assert (Hl : ap_val j (Vconstr clo_tag [e1]) (Vconstr clo_tag [e2])).
          { eapply IHv0; [| eassumption ]. rewrite ap_val_eq. left. split; [ reflexivity | ].
            constructor; [ assumption | constructor ]. }
          rewrite ap_val_eq in Hl. destruct Hl as [[_ Hl] | [_ [_ Hl]]].
          -- now inv Hl.
          -- destruct Hl as (? & ? & ? & ? & ? & Hl & _). discriminate.
        * intros i ta tb a1 a2 b1 b2 Hlt Ha Hb. eapply Hs; [ lia | eassumption | eassumption ].
    - (* functions *)
      intros vs1 vs2 i t1 xs e1 rho1' Hlen Hvf Heq.
      edestruct Hpre as [xs2 [e2 [rho2' [H1 [H2 H3]]]]]; eauto.
      do 3 eexists; split; eauto. split; eauto. intros Hleq' Hall.
      eapply H3; eauto. lia.
  Qed.

  Notation bs1 := (@bstep cenv nat fuel_res (nat * nat) trace_res).

  Lemma ap_res_monotonic k j r1 r2 : ap_res ap_val k r1 r2 -> j <= k -> ap_res ap_val j r1 r2.
  Proof.
    destruct r1; destruct r2; simpl; try easy. intros H Hle. eapply ap_val_monotonic; eassumption.
  Qed.

  (** * The target is ahead by [n] steps *)

  Definition ap_exp_a (n k : nat) (p1 p2 : exp * env) : Prop :=
    let '(e1, rho1) := p1 in
    let '(e2, rho2) := p2 in
    forall r1 cin cout,
      cin <= k -> bsf1 rho1 e1 cin r1 cout ->
      exists r2 cin' cout',
        bsf2 rho2 e2 cin' r2 cout' /\ cin + n <= cin' /\ ap_res ap_val (k - cin) r1 r2.

  Lemma ap_exp_a_0 k p1 p2 : ap_exp_a 0 k p1 p2 <-> ap_exp k p1 p2.
  Proof.
    destruct p1 as [e1 rho1]; destruct p2 as [e2 rho2]. split; intros H r1 cin cout Hle Hb;
      destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr);
      exists r2, c2', tr2; (split; [ exact Hb2 | split; [ lia | exact Hr ] ]).
  Qed.

  Lemma ap_exp_a_weaken n m k p1 p2 : ap_exp_a n k p1 p2 -> m <= n -> ap_exp_a m k p1 p2.
  Proof.
    destruct p1 as [e1 rho1]; destruct p2 as [e2 rho2]. intros H Hle r1 cin cout Hc Hb.
    destruct (H r1 cin cout Hc Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia | exact Hr ] ].
  Qed.

  Lemma ap_exp_a_mono n k j p1 p2 : ap_exp_a n k p1 p2 -> j <= k -> ap_exp_a n j p1 p2.
  Proof.
    destruct p1 as [e1 rho1]; destruct p2 as [e2 rho2]. intros H Hle r1 cin cout Hc Hb.
    destruct (H r1 cin cout ltac:(lia) Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia |] ].
    eapply ap_res_monotonic; [ exact Hr | lia ].
  Qed.

  Lemma ap_exp_mono k j p1 p2 : ap_exp k p1 p2 -> j <= k -> ap_exp j p1 p2.
  Proof. intros H Hle. apply ap_exp_a_0. eapply ap_exp_a_mono; [ apply ap_exp_a_0; exact H | exact Hle ]. Qed.

  (* The target can run for [n] steps *)
  Definition tgt_oot (n : nat) (rho2 : env) (e2 : exp) : Prop :=
    exists c tr, n <= c /\ bsf2 rho2 e2 c OOT tr.

  Lemma tgt_oot_0 rho2 e2 : tgt_oot 0 rho2 e2.
  Proof. destruct (bsf_oot0 cenv' rho2 e2) as [tr Htr]. exists 0, tr. split; [ lia | exact Htr ]. Qed.

  Lemma tgt_oot_weaken n m rho2 e2 : tgt_oot n rho2 e2 -> m <= n -> tgt_oot m rho2 e2.
  Proof. intros (c & tr & Hc & Hb) Hle. exists c, tr. split; [ lia | exact Hb ]. Qed.

  Lemma oot_constr n rho2 x t ys e2 vs :
    get_list ys rho2 = Some vs -> tgt_oot n (M.set x (Vconstr t vs) rho2) e2 ->
    tgt_oot (n + 1) rho2 (Econstr x t ys e2).
  Proof.
    intros Hg (c & tr & Hc & Hb). edestruct (run_constr cenv') as [tr' Htr']; [ exact Hg | exact Hb |].
    exists (c + 1), tr'. split; [ lia | exact Htr' ].
  Qed.

  Lemma oot_proj n rho2 x t N y e2 vs v :
    M.get y rho2 = Some (Vconstr t vs) -> nthN vs N = Some v -> tgt_oot n (M.set x v rho2) e2 ->
    tgt_oot (n + 1) rho2 (Eproj x t N y e2).
  Proof.
    intros Hg Hn (c & tr & Hc & Hb). edestruct (run_proj cenv') as [tr' Htr']; [ exact Hg | exact Hn | exact Hb |].
    exists (c + 1), tr'. split; [ lia | exact Htr' ].
  Qed.

  Lemma oot_case n rho2 y bs t vs e2 m :
    M.get y rho2 = Some (Vconstr t vs) -> caseConsistent cenv' bs t -> find_tag_nth bs t e2 m ->
    tgt_oot n rho2 e2 -> tgt_oot (n + 1) rho2 (Ecase y bs).
  Proof.
    intros Hg Hcc Hf (c & tr & Hc & Hb).
    edestruct (run_case cenv') as [tr' Htr']; [ exact Hg | exact Hcc | exact Hf | exact Hb |].
    exists (c + 1), tr'. split; [ lia | exact Htr' ].
  Qed.

  Lemma oot_app n rho2 f t ys rhoc B f' vs xs eb rhoc' :
    M.get f rho2 = Some (Vfun rhoc B f') -> get_list ys rho2 = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    tgt_oot n rhoc' eb -> tgt_oot (n + 1) rho2 (Eapp f t ys).
  Proof.
    intros Hg Hl Hfd Hs (c & tr & Hc & Hb).
    edestruct (run_app cenv') as [tr' Htr']; [ exact Hg | exact Hl | exact Hfd | exact Hs | exact Hb |].
    exists (c + 1), tr'. split; [ lia | exact Htr' ].
  Qed.

  Lemma oot_letapp n rho2 x f t ys e2 rhoc B f' vs xs eb rhoc' :
    M.get f rho2 = Some (Vfun rhoc B f') -> get_list ys rho2 = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    tgt_oot n rhoc' eb -> tgt_oot (n + 1) rho2 (Eletapp x f t ys e2).
  Proof.
    intros Hg Hl Hfd Hs (c & tr & Hc & Hb).
    edestruct (run_letapp_oot cenv') as [tr' Htr']; [ exact Hg | exact Hl | exact Hfd | exact Hs | exact Hb |].
    exists (c + 1), tr'. split; [ lia | exact Htr' ].
  Qed.

  (* The call returns and the rest can run *)
  Lemma oot_letapp_k n rho2 x f t ys e2 rhoc B f' vs xs eb rhoc' c v tr :
    M.get f rho2 = Some (Vfun rhoc B f') -> get_list ys rho2 = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    bsf2 rhoc' eb c (Res v) tr ->
    tgt_oot n (M.set x v rho2) e2 -> tgt_oot (n + c + 1) rho2 (Eletapp x f t ys e2).
  Proof.
    intros Hg Hl Hfd Hs Hrun (c0 & tr0 & Hc & Hb).
    edestruct (run_letapp cenv') as [tr' Htr']; [ exact Hg | exact Hl | exact Hfd | exact Hs | exact Hrun | exact Hb |].
    exists (c + c0 + 1), tr'. split; [ lia | exact Htr' ].
  Qed.

  (** ** Steps that only the target makes *)

  Lemma a_tgt_constr n k e1 rho1 x t ys e2 rho2 vs :
    get_list ys rho2 = Some vs ->
    ap_exp_a n k (e1, rho1) (e2, M.set x (Vconstr t vs) rho2) ->
    ap_exp_a (n + 1) k (e1, rho1) (Econstr x t ys e2, rho2).
  Proof.
    intros Hg H r1 cin cout Hle Hb.
    destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    edestruct (run_constr cenv') as [tr' Htr']; [ exact Hg | exact Hb2 |].
    exists r2, (c2' + 1), tr'. split; [ exact Htr' | split; [ lia | exact Hr ] ].
  Qed.

  Lemma a_tgt_proj n k e1 rho1 x t N y e2 rho2 vs v :
    M.get y rho2 = Some (Vconstr t vs) -> nthN vs N = Some v ->
    ap_exp_a n k (e1, rho1) (e2, M.set x v rho2) ->
    ap_exp_a (n + 1) k (e1, rho1) (Eproj x t N y e2, rho2).
  Proof.
    intros Hg Hn H r1 cin cout Hle Hb.
    destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    edestruct (run_proj cenv') as [tr' Htr']; [ exact Hg | exact Hn | exact Hb2 |].
    exists r2, (c2' + 1), tr'. split; [ exact Htr' | split; [ lia | exact Hr ] ].
  Qed.

  Lemma a_tgt_case n k e1 rho1 y bs t vs e2 m rho2 :
    M.get y rho2 = Some (Vconstr t vs) -> caseConsistent cenv' bs t -> find_tag_nth bs t e2 m ->
    ap_exp_a n k (e1, rho1) (e2, rho2) ->
    ap_exp_a (n + 1) k (e1, rho1) (Ecase y bs, rho2).
  Proof.
    intros Hg Hcc Hfd H r1 cin cout Hle Hb.
    destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    edestruct (run_case cenv') as [tr' Htr']; [ exact Hg | exact Hcc | exact Hfd | exact Hb2 |].
    exists r2, (c2' + 1), tr'. split; [ exact Htr' | split; [ lia | exact Hr ] ].
  Qed.

  Lemma a_tgt_fun n k e1 rho1 B e2 rho2 :
    ap_exp_a n k (e1, rho1) (e2, def_funs B B rho2 rho2) ->
    ap_exp_a (n + 1) k (e1, rho1) (Efun B e2, rho2).
  Proof.
    intros H r1 cin cout Hle Hb.
    destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    edestruct (run_fun cenv') as [tr' Htr']; [ exact Hb2 |].
    exists r2, (c2' + 1), tr'. split; [ exact Htr' | split; [ lia | exact Hr ] ].
  Qed.

  Lemma a_tgt_prim_val n k e1 rho1 x p e2 rho2 :
    ap_exp_a n k (e1, rho1) (e2, M.set x (Vprim p) rho2) ->
    ap_exp_a (n + 1) k (e1, rho1) (Eprim_val x p e2, rho2).
  Proof.
    intros H r1 cin cout Hle Hb.
    destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    edestruct (run_prim_val cenv') as [tr' Htr']; [ exact Hb2 |].
    exists r2, (c2' + 1), tr'. split; [ exact Htr' | split; [ lia | exact Hr ] ].
  Qed.

  (* The target calls a function, the source runs the body of a related one *)
  Lemma a_tgt_app n k e1 rho1 f t ys rho2 rhoc B f' vs xs eb rhoc' :
    M.get f rho2 = Some (Vfun rhoc B f') -> get_list ys rho2 = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    ap_exp_a n k (e1, rho1) (eb, rhoc') ->
    ap_exp_a (n + 1) k (e1, rho1) (Eapp f t ys, rho2).
  Proof.
    intros Hg Hl Hfd Hs H r1 cin cout Hle Hb.
    destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    edestruct (run_app cenv') as [tr' Htr']; [ exact Hg | exact Hl | exact Hfd | exact Hs | exact Hb2 |].
    exists r2, (c2' + 1), tr'. split; [ exact Htr' | split; [ lia | exact Hr ] ].
  Qed.

  (* The target makes a call that returns *)
  Lemma a_tgt_letapp n k e1 rho1 x f t ys e2 rho2 rhoc B f' vs xs eb rhoc' c v tr :
    M.get f rho2 = Some (Vfun rhoc B f') -> get_list ys rho2 = Some vs ->
    find_def f' B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
    bsf2 rhoc' eb c (Res v) tr ->
    ap_exp_a n k (e1, rho1) (e2, M.set x v rho2) ->
    ap_exp_a (n + c + 1) k (e1, rho1) (Eletapp x f t ys e2, rho2).
  Proof.
    intros Hg Hl Hfd Hs Hrun H r1 cin cout Hle Hb.
    destruct (H r1 cin cout Hle Hb) as (r2 & c2' & tr2 & Hb2 & Hf & Hr).
    edestruct (run_letapp cenv') as [tr' Htr']; [ exact Hg | exact Hl | exact Hfd | exact Hs | exact Hrun | exact Hb2 |].
    exists r2, (c + c2' + 1), tr'. split; [ exact Htr' | split; [ lia | exact Hr ] ].
  Qed.

  (** ** Steps that only the source makes *)

  Lemma a_src_constr n k x t ys e1 rho1 e2 rho2 :
    tgt_oot n rho2 e2 ->
    (forall vs, get_list ys rho1 = Some vs -> 0 < k ->
           ap_exp_a (n + 1) (k - 1) (e1, M.set x (Vconstr t vs) rho1) (e2, rho2)) ->
    ap_exp_a n k (Econstr x t ys e1, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) H r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - inv Hbs.
      match goal with Hg : get_list ys rho1 = Some _, Hr : bstep_fuel _ _ e1 _ _ _ |- _ =>
        destruct (H _ Hg ltac:(lia) r1 cin0 cout0 ltac:(lia) Hr) as (r2 & c2' & tr2 & Hb2 & Hf & Hres) end.
      exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia |] ].
      replace (k - (cin0 + 1)) with (k - 1 - cin0) by lia. exact Hres.
  Qed.

  Lemma a_src_proj n k x t N y e1 rho1 e2 rho2 :
    tgt_oot n rho2 e2 ->
    (forall vs v, M.get y rho1 = Some (Vconstr t vs) -> nthN vs N = Some v -> 0 < k ->
             ap_exp_a (n + 1) (k - 1) (e1, M.set x v rho1) (e2, rho2)) ->
    ap_exp_a n k (Eproj x t N y e1, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) H r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - inv Hbs.
      match goal with Hg : M.get y rho1 = Some _, Hn : nthN _ N = Some _, Hr : bstep_fuel _ _ e1 _ _ _ |- _ =>
        destruct (H _ _ Hg Hn ltac:(lia) r1 cin0 cout0 ltac:(lia) Hr) as (r2 & c2' & tr2 & Hb2 & Hf & Hres) end.
      exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia |] ].
      replace (k - (cin0 + 1)) with (k - 1 - cin0) by lia. exact Hres.
  Qed.

  Lemma a_src_case n k y bs rho1 e2 rho2 :
    tgt_oot n rho2 e2 ->
    (forall t vs e1 m, M.get y rho1 = Some (Vconstr t vs) -> caseConsistent cenv bs t ->
                  find_tag_nth bs t e1 m -> 0 < k ->
                  ap_exp_a (n + 1) (k - 1) (e1, rho1) (e2, rho2)) ->
    ap_exp_a n k (Ecase y bs, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) H r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - inv Hbs.
      match goal with Hg : M.get y rho1 = Some _, Hcc : caseConsistent _ bs _,
                           Hft : find_tag_nth bs _ _ _, Hr : bstep_fuel _ rho1 _ _ _ _ |- _ =>
        destruct (H _ _ _ _ Hg Hcc Hft ltac:(lia) r1 cin0 cout0 ltac:(lia) Hr) as (r2 & c2' & tr2 & Hb2 & Hf & Hres) end.
      exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia |] ].
      replace (k - (cin0 + 1)) with (k - 1 - cin0) by lia. exact Hres.
  Qed.

  Lemma a_src_fun n k B e1 rho1 e2 rho2 :
    tgt_oot n rho2 e2 ->
    (0 < k -> ap_exp_a (n + 1) (k - 1) (e1, def_funs B B rho1 rho1) (e2, rho2)) ->
    ap_exp_a n k (Efun B e1, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) H r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - inv Hbs.
      match goal with Hr : bstep_fuel _ _ e1 _ _ _ |- _ =>
        destruct (H ltac:(lia) r1 cin0 cout0 ltac:(lia) Hr) as (r2 & c2' & tr2 & Hb2 & Hf & Hres) end.
      exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia |] ].
      replace (k - (cin0 + 1)) with (k - 1 - cin0) by lia. exact Hres.
  Qed.

  Lemma a_src_prim_val n k x p e1 rho1 e2 rho2 :
    tgt_oot n rho2 e2 ->
    (0 < k -> ap_exp_a (n + 1) (k - 1) (e1, M.set x (Vprim p) rho1) (e2, rho2)) ->
    ap_exp_a n k (Eprim_val x p e1, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) H r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - inv Hbs.
      match goal with Hr : bstep_fuel _ _ e1 _ _ _ |- _ =>
        destruct (H ltac:(lia) r1 cin0 cout0 ltac:(lia) Hr) as (r2 & c2' & tr2 & Hb2 & Hf & Hres) end.
      exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia |] ].
      replace (k - (cin0 + 1)) with (k - 1 - cin0) by lia. exact Hres.
  Qed.

  (* A primitive operation has no evaluation rule *)
  Lemma a_src_prim n k x p ys e1 rho1 e2 rho2 :
    tgt_oot n rho2 e2 -> ap_exp_a n k (Eprim x p ys e1, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - inv Hbs.
  Qed.

  (* The source makes a call that returns *)
  Lemma a_src_letapp n k x f t ys e1 rho1 e2 rho2 :
    tgt_oot n rho2 e2 ->
    (forall rhoc B g vs xs eb rhoc',
        M.get f rho1 = Some (Vfun rhoc B g) -> get_list ys rho1 = Some vs ->
        find_def g B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
        (forall c tr, bsf1 rhoc' eb c OOT tr -> c + 1 <= k -> tgt_oot (n + c + 1) rho2 e2) /\
        (forall c v tr, bsf1 rhoc' eb c (Res v) tr -> c + 1 <= k ->
                   ap_exp_a (n + c + 1) (k - c - 1) (e1, M.set x v rho1) (e2, rho2))) ->
    ap_exp_a n k (Eletapp x f t ys e1, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) H r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - destruct (bs_letapp cenv _ _ _ _ _ _ _ _ _ Hbs)
        as (rhoc & B & g & vs & xs & eb & rhoc' & Hg & Hl & Hfd & Hs & Hcase).
      destruct (H _ _ _ _ _ _ _ Hg Hl Hfd Hs) as [Ho Hk].
      destruct Hcase as [(v & c1 & c2' & tr1 & tr2 & Heq & Hb1 & Hb2) | [-> Hb1]].
      + subst cin0.
        destruct (Hk c1 v tr1 Hb1 ltac:(lia) r1 c2' tr2 ltac:(lia) Hb2) as (r2 & c3 & tr3 & Hb3 & Hf & Hres).
        exists r2, c3, tr3. split; [ exact Hb3 | split; [ lia |] ].
        replace (k - (c1 + c2' + 1)) with (k - c1 - 1 - c2') by lia. exact Hres.
      + destruct (Ho cin0 cout0 Hb1 Hle) as (c3 & tr3 & Hc3 & Hb3).
        exists OOT, c3, tr3. split; [ exact Hb3 | split; [ lia | exact I ] ].
  Qed.

  (* The source calls a function *)
  Lemma a_src_app n k f t ys rho1 e2 rho2 :
    tgt_oot n rho2 e2 ->
    (forall rhoc B g vs xs eb rhoc',
        M.get f rho1 = Some (Vfun rhoc B g) -> get_list ys rho1 = Some vs ->
        find_def g B = Some (t, xs, eb) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' ->
        0 < k ->
        ap_exp_a (n + 1) (k - 1) (eb, rhoc') (e2, rho2)) ->
    ap_exp_a n k (Eapp f t ys, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) H r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - destruct (bs_app cenv _ _ _ _ _ _ _ Hbs)
        as (rhoc & B & g & vs & xs & eb & rhoc' & Hg & Hl & Hfd & Hs & Hrun).
      destruct (H _ _ _ _ _ _ _ Hg Hl Hfd Hs ltac:(lia) r1 cin0 cout0 ltac:(lia) Hrun)
        as (r2 & c2' & tr2 & Hb2 & Hf & Hres).
      exists r2, c2', tr2. split; [ exact Hb2 | split; [ lia |] ].
      replace (k - (cin0 + 1)) with (k - 1 - cin0) by lia. exact Hres.
  Qed.

  (** ** Variables *)

  Definition ap_var_env (k : nat) (rho1 rho2 : env) (x y : var) : Prop :=
    forall v1, M.get x rho1 = Some v1 -> exists v2, M.get y rho2 = Some v2 /\ ap_val k v1 v2.

  Lemma ap_var_env_mono k j rho1 rho2 x y : ap_var_env k rho1 rho2 x y -> j <= k -> ap_var_env j rho1 rho2 x y.
  Proof.
    intros H Hle v1 Hg. destruct (H v1 Hg) as (v2 & Hg2 & Hv). exists v2. split; [ exact Hg2 |].
    eapply ap_val_monotonic; eassumption.
  Qed.

  Lemma ap_var_env_extend_eq k rho1 rho2 x y v1 v2 :
    ap_val k v1 v2 -> ap_var_env k (M.set x v1 rho1) (M.set y v2 rho2) x y.
  Proof. intros Hv w Hg. rewrite M.gss in Hg. inv Hg. exists v2. split; [ now rewrite M.gss | exact Hv ]. Qed.

  Lemma ap_var_env_get_eq k rho1 rho2 rho1' rho2' x y :
    ap_var_env k rho1 rho2 x y -> M.get x rho1' = M.get x rho1 -> M.get y rho2' = M.get y rho2 ->
    ap_var_env k rho1' rho2' x y.
  Proof. intros H E1 E2 v1 Hg. rewrite E1 in Hg. rewrite E2. exact (H v1 Hg). Qed.

  Lemma ap_var_env_get_list k rho1 rho2 xs ys vs1 :
    Forall2 (ap_var_env k rho1 rho2) xs ys -> get_list xs rho1 = Some vs1 ->
    exists vs2, get_list ys rho2 = Some vs2 /\ Forall2 (ap_val k) vs1 vs2.
  Proof.
    intros Hall. revert vs1. induction Hall as [| x y xs ys Hxy Hall IH]; intros vs1 Hg.
    - inv Hg. exists []. split; [ reflexivity | constructor ].
    - simpl in Hg. destruct (M.get x rho1) as [v1 |] eqn:Hx; [| discriminate ].
      destruct (get_list xs rho1) as [vs1' |] eqn:Hxs; [| discriminate ]. inv Hg.
      destruct (Hxy v1 Hx) as (v2 & Hy & Hv). destruct (IH _ eq_refl) as (vs2 & Hys & Hvs).
      exists (v2 :: vs2). split; [ simpl; now rewrite Hy, Hys | now constructor ].
  Qed.

  Lemma ap_val_Forall2_mono k j vs1 vs2 :
    Forall2 (ap_val k) vs1 vs2 -> j <= k -> Forall2 (ap_val j) vs1 vs2.
  Proof.
    intros H Hle. eapply Forall2_monotonic; [| exact H ]. intros a b Hab.
    eapply ap_val_monotonic; eassumption.
  Qed.

  (* Calling related functions *)
  Lemma ap_val_fun k rhoc1 B1 g1 v2 vs1 vs2 t xs1 eb1 rhoc1' j :
    ap_val k (Vfun rhoc1 B1 g1) v2 ->
    find_def g1 B1 = Some (t, xs1, eb1) ->
    set_lists xs1 vs1 (def_funs B1 B1 rhoc1 rhoc1) = Some rhoc1' ->
    Forall2 (ap_val j) vs1 vs2 -> j < k ->
    exists rhoc2 B2 g2 xs2 eb2 rhoc2',
      v2 = Vfun rhoc2 B2 g2 /\ find_def g2 B2 = Some (t, xs2, eb2) /\
      set_lists xs2 vs2 (def_funs B2 B2 rhoc2 rhoc2) = Some rhoc2' /\
      ap_exp j (eb1, rhoc1') (eb2, rhoc2').
  Proof.
    intros Hv Hfd Hs Hall Hlt. rewrite ap_val_eq in Hv. destruct v2 as [? ? | rhoc2 B2 g2 | ? | ?]; try contradiction.
    edestruct (Hv vs1 vs2 j t xs1 eb1 rhoc1') as (xs2 & eb2 & rhoc2' & Hfd2 & Hs2 & Hbody);
      [ eapply Forall2_length; exact Hall | exact Hfd | symmetry; exact Hs |].
    exists rhoc2, B2, g2, xs2, eb2, rhoc2'. split; [ reflexivity |]. split; [ exact Hfd2 |].
    split; [ symmetry; exact Hs2 |]. now apply Hbody.
  Qed.

  (** ** Both sides make the step *)

  Lemma ap_exp_a_zero n e1 rho1 e2 rho2 : tgt_oot n rho2 e2 -> ap_exp_a n 0 (e1, rho1) (e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)]; [| lia ].
    exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
  Qed.

  Lemma a_halt k rho1 rho2 x1 x2 :
    ap_var_env k rho1 rho2 x1 x2 -> ap_exp k (Ehalt x1, rho1) (Ehalt x2, rho2).
  Proof.
    intros Hv r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - destruct (bsf_oot0 cenv' rho2 (Ehalt x2)) as [tr Htr].
      exists OOT, 0, tr. split; [ exact Htr | split; [ lia | exact I ] ].
    - inv Hbs. match goal with Hg : M.get x1 rho1 = Some _ |- _ => destruct (Hv _ Hg) as (v2 & Hg2 & Hval) end.
      destruct (bsf_halt cenv' _ _ _ Hg2) as [tr Htr].
      exists (Res v2), 1, tr. split; [ exact Htr | split; [ change (0 + 1 <= 1); lia |] ].
      simpl. eapply ap_val_monotonic; [ exact Hval | lia ].
  Qed.

  (* Both sides make a call. The target callee is ahead by [n] steps. *)
  Lemma a_letapp n k x1 f1 t1 ys1 e1 rho1 x2 f2 t2 ys2 e2 rho2 :
    tgt_oot n rho2 (Eletapp x2 f2 t2 ys2 e2) ->
    (forall rhoc1 B1 g1 vs1 xs1 eb1 rhoc1',
        M.get f1 rho1 = Some (Vfun rhoc1 B1 g1) -> get_list ys1 rho1 = Some vs1 ->
        find_def g1 B1 = Some (t1, xs1, eb1) ->
        set_lists xs1 vs1 (def_funs B1 B1 rhoc1 rhoc1) = Some rhoc1' -> 0 < k ->
        exists rhoc2 B2 g2 vs2 xs2 eb2 rhoc2',
          M.get f2 rho2 = Some (Vfun rhoc2 B2 g2) /\ get_list ys2 rho2 = Some vs2 /\
          find_def g2 B2 = Some (t2, xs2, eb2) /\
          set_lists xs2 vs2 (def_funs B2 B2 rhoc2 rhoc2) = Some rhoc2' /\
          ap_exp_a n (k - 1) (eb1, rhoc1') (eb2, rhoc2')) ->
    (forall m v1 v2, m < k -> ap_val m v1 v2 ->
                ap_exp m (e1, M.set x1 v1 rho1) (e2, M.set x2 v2 rho2)) ->
    ap_exp_a n k (Eletapp x1 f1 t1 ys1 e1, rho1) (Eletapp x2 f2 t2 ys2 e2, rho2).
  Proof.
    intros (c0 & tr0 & Hc0 & Hoot) Hcallee Hk r1 cin cout Hle Hb.
    destruct (bsf_inv cenv _ _ _ _ _ Hb) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
    - exists OOT, c0, tr0. split; [ exact Hoot | split; [ lia | exact I ] ].
    - destruct (bs_letapp cenv _ _ _ _ _ _ _ _ _ Hbs)
        as (rhoc1 & B1 & g1 & vs1 & xs1 & eb1 & rhoc1' & Hg & Hl & Hfd & Hs & Hcase).
      destruct (Hcallee _ _ _ _ _ _ _ Hg Hl Hfd Hs ltac:(lia))
        as (rhoc2 & B2 & g2 & vs2 & xs2 & eb2 & rhoc2' & Hg2 & Hl2 & Hfd2 & Hs2 & Hbody).
      destruct Hcase as [(v & c1 & c2' & tr1 & tr2 & Heq & Hb1 & Hb2) | [-> Hb1]].
      + subst cin0.
        destruct (Hbody (Res v) c1 tr1 ltac:(lia) Hb1) as (r2 & c1' & tr1' & Hrun2 & Hf1 & Hres1).
        destruct r2 as [| v2]; [ destruct Hres1 |]. simpl in Hres1.
        destruct (Hk (k - 1 - c1) v v2 ltac:(lia) Hres1 r1 c2' tr2 ltac:(lia) Hb2)
          as (r2 & c3 & tr3 & Hb3 & Hf3 & Hres3).
        edestruct (run_letapp cenv') as [tr' Htr'];
          [ exact Hg2 | exact Hl2 | exact Hfd2 | exact Hs2 | exact Hrun2 | exact Hb3 |].
        exists r2, (c1' + c3 + 1), tr'. split; [ exact Htr' | split; [ lia |] ].
        replace (k - (c1 + c2' + 1)) with (k - 1 - c1 - c2') by lia. exact Hres3.
      + destruct (Hbody OOT cin0 cout0 ltac:(lia) Hb1) as (r2 & c1' & tr1' & Hrun2 & Hf1 & Hres1).
        destruct r2 as [| v2]; [| destruct Hres1 ].
        edestruct (run_letapp_oot cenv') as [tr' Htr'];
          [ exact Hg2 | exact Hl2 | exact Hfd2 | exact Hs2 | exact Hrun2 |].
        exists OOT, (c1' + 1), tr'. split; [ exact Htr' | split; [ lia | exact I ] ].
  Qed.

  (** * The usual rules *)

  (* The table of the target has the constructors of the source. The closure constructor is
     not a constructor of the source. *)
  Context (Hext : forall c i, M.get c cenv = Some i -> M.get c cenv' = Some i)
          (Hclo : M.get clo_tag cenv = None).

  Lemma nthN_two {A} (a b v : A) n : nthN [a; b] n = Some v -> n = 0%N \/ n = 1%N.
  Proof. intros H. apply nthN_is_Some_length in H. simpl in H. lia. Qed.

  Lemma ap_exp_constr_gen k rho1 rho2 x t1 ys1 t2 ys2 e1 e2 :
    (forall vs1, get_list ys1 rho1 = Some vs1 -> 0 < k ->
            exists vs2, get_list ys2 rho2 = Some vs2 /\
                   ap_exp (k - 1) (e1, M.set x (Vconstr t1 vs1) rho1)
                          (e2, M.set x (Vconstr t2 vs2) rho2)) ->
    ap_exp k (Econstr x t1 ys1 e1, rho1) (Econstr x t2 ys2 e2, rho2).
  Proof.
    intros H. apply ap_exp_a_0. apply a_src_constr; [ apply tgt_oot_0 |]. intros vs1 Hg1 Hlt.
    destruct (H vs1 Hg1 Hlt) as (vs2 & Hg2 & Hk).
    eapply a_tgt_constr; [ exact Hg2 |]. apply ap_exp_a_0. exact Hk.
  Qed.

  Lemma ap_exp_constr_compat k rho1 rho2 x t ys1 ys2 e1 e2 :
    Forall2 (ap_var_env k rho1 rho2) ys1 ys2 ->
    (forall m vs1 vs2, m < k -> Forall2 (ap_val m) vs1 vs2 ->
                  ap_exp m (e1, M.set x (Vconstr t vs1) rho1) (e2, M.set x (Vconstr t vs2) rho2)) ->
    ap_exp k (Econstr x t ys1 e1, rho1) (Econstr x t ys2 e2, rho2).
  Proof.
    intros Hall Hk. apply ap_exp_constr_gen. intros vs1 Hg1 Hlt.
    destruct (ap_var_env_get_list _ _ _ _ _ _ Hall Hg1) as (vs2 & Hg2 & Hvs).
    exists vs2. split; [ exact Hg2 |]. apply Hk; [ lia |].
    eapply ap_val_Forall2_mono; [ exact Hvs | lia ].
  Qed.

  (* A field that is not the code or the environment of a closure *)
  Lemma ap_exp_proj_compat k rho1 rho2 x t n y1 y2 e1 e2 :
    (t = clo_tag -> n <> 0%N /\ n <> 1%N) ->
    ap_var_env k rho1 rho2 y1 y2 ->
    (forall m v1 v2, m < k -> ap_val m v1 v2 -> ap_exp m (e1, M.set x v1 rho1) (e2, M.set x v2 rho2)) ->
    ap_exp k (Eproj x t n y1 e1, rho1) (Eproj x t n y2 e2, rho2).
  Proof.
    intros Ht Hy Hk. apply ap_exp_a_0. apply a_src_proj; [ apply tgt_oot_0 |]. intros vs v Hg Hn Hlt.
    destruct (Hy _ Hg) as (v2 & Hg2 & Hv). rewrite ap_val_eq in Hv.
    destruct v2 as [t2 vs2 | | |]; try contradiction.
    destruct Hv as [[<- Hall] | (-> & -> & f1 & e1' & f2 & e2' & g2 & -> & -> & _)].
    - destruct (Forall2_nthN _ _ _ _ _ Hall Hn) as (w & Hn2 & Hw).
      eapply a_tgt_proj; [ exact Hg2 | exact Hn2 |]. apply ap_exp_a_0. apply Hk; [ lia |].
      eapply ap_val_monotonic; [ exact Hw | lia ].
    - exfalso. destruct (Ht eq_refl) as [H0 H1]. destruct (nthN_two _ _ _ _ Hn); contradiction.
  Qed.

  Lemma caseConsistent_tags (ce : ctor_env) (bs1 bs2 : list (ctor_tag * exp)) t :
    Forall2 (fun p1 p2 => fst p1 = fst p2) bs1 bs2 -> caseConsistent ce bs1 t -> caseConsistent ce bs2 t.
  Proof.
    intros Hall. induction Hall as [| [c1 e1] [c2' e2] bs1 bs2 Heq Hall IH]; intros H; [ constructor |].
    simpl in Heq. subst. inv H. econstructor; eauto.
  Qed.

  Lemma ap_exp_case_compat k rho1 rho2 x1 x2 bs1 bs2 :
    ap_var_env k rho1 rho2 x1 x2 ->
    Forall2 (fun p1 p2 => fst p1 = fst p2 /\
                      forall m, m < k -> ap_exp m (snd p1, rho1) (snd p2, rho2)) bs1 bs2 ->
    ap_exp k (Ecase x1 bs1, rho1) (Ecase x2 bs2, rho2).
  Proof.
    intros Hx Hall. apply ap_exp_a_0. apply a_src_case; [ apply tgt_oot_0 |].
    intros t vs e1 m Hg Hcc Hf Hlt.
    destruct (Hx _ Hg) as (v2 & Hg2 & Hv). rewrite ap_val_eq in Hv.
    destruct v2 as [t2 vs2 | | |]; try contradiction.
    destruct (caseConsistent_tag cenv _ _ _ _ Hcc Hf) as [i Hi].
    destruct Hv as [[<- Hvs] | (-> & _)]; [| congruence ].
    assert (Hbr : exists e2 m', find_tag_nth bs2 t e2 m' /\
                           forall j, j < k -> ap_exp j (e1, rho1) (e2, rho2)).
    { clear - Hall Hf. revert bs2 Hall. induction Hf; intros bs2 Hall.
      - inv Hall. match goal with H : fst _ = fst ?p /\ _ |- _ => destruct p as [c' e']; destruct H as [Heq He] end.
        simpl in *. subst. do 2 eexists. split; [ constructor | exact He ].
      - inv Hall. match goal with H : fst _ = fst ?p /\ _ |- _ => destruct p as [c'' e'']; destruct H as [Heq He] end.
        simpl in *. subst.
        match goal with H : Forall2 _ l _ |- _ => destruct (IHHf _ H) as (e2 & m' & Hf2 & He2) end.
        do 2 eexists. split; [ constructor; eassumption | exact He2 ]. }
    destruct Hbr as (e2 & m' & Hf2 & He).
    eapply a_tgt_case; [ exact Hg2 | | exact Hf2 |].
    - eapply caseConsistent_tags; [| eapply caseConsistent_ext; [ exact Hext | exact Hcc ] ].
      eapply Forall2_monotonic; [| exact Hall ]. intros p1 p2 [Heq _]. exact Heq.
    - apply ap_exp_a_0. apply He. lia.
  Qed.

  Lemma ap_exp_letapp_compat k rho1 rho2 x f1 f2 t ys1 ys2 e1 e2 :
    ap_var_env k rho1 rho2 f1 f2 ->
    Forall2 (ap_var_env k rho1 rho2) ys1 ys2 ->
    (forall m v1 v2, m < k -> ap_val m v1 v2 -> ap_exp m (e1, M.set x v1 rho1) (e2, M.set x v2 rho2)) ->
    ap_exp k (Eletapp x f1 t ys1 e1, rho1) (Eletapp x f2 t ys2 e2, rho2).
  Proof.
    intros Hf Hys Hk. apply ap_exp_a_0. apply a_letapp; [ apply tgt_oot_0 | | exact Hk ].
    intros rhoc1 B1 g1 vs1 xs1 eb1 rhoc1' Hg Hl Hfd Hs Hlt.
    destruct (Hf _ Hg) as (v2 & Hg2 & Hv).
    destruct (ap_var_env_get_list _ _ _ _ _ _ Hys Hl) as (vs2 & Hl2 & Hvs).
    edestruct (ap_val_fun k) with (j := k - 1)
      as (rhoc2 & B2 & g2 & xs2 & eb2 & rhoc2' & Heq & Hfd2 & Hs2 & Hbody);
      [ exact Hv | exact Hfd | exact Hs | eapply ap_val_Forall2_mono; [ exact Hvs | lia ] | lia |].
    subst v2. do 7 eexists. split; [ exact Hg2 |]. split; [ exact Hl2 |]. split; [ exact Hfd2 |].
    split; [ exact Hs2 |]. apply ap_exp_a_0. exact Hbody.
  Qed.

  Lemma ap_exp_app_compat k rho1 rho2 f1 f2 t ys1 ys2 :
    ap_var_env k rho1 rho2 f1 f2 ->
    Forall2 (ap_var_env k rho1 rho2) ys1 ys2 ->
    ap_exp k (Eapp f1 t ys1, rho1) (Eapp f2 t ys2, rho2).
  Proof.
    intros Hf Hys. apply ap_exp_a_0. apply a_src_app; [ apply tgt_oot_0 |].
    intros rhoc1 B1 g1 vs1 xs1 eb1 rhoc1' Hg Hl Hfd Hs Hlt.
    destruct (Hf _ Hg) as (v2 & Hg2 & Hv).
    destruct (ap_var_env_get_list _ _ _ _ _ _ Hys Hl) as (vs2 & Hl2 & Hvs).
    edestruct (ap_val_fun k) with (j := k - 1)
      as (rhoc2 & B2 & g2 & xs2 & eb2 & rhoc2' & Heq & Hfd2 & Hs2 & Hbody);
      [ exact Hv | exact Hfd | exact Hs | eapply ap_val_Forall2_mono; [ exact Hvs | lia ] | lia |].
    subst v2. eapply a_tgt_app; [ exact Hg2 | exact Hl2 | exact Hfd2 | exact Hs2 |].
    apply ap_exp_a_0. exact Hbody.
  Qed.

  Lemma ap_exp_fun_compat k rho1 rho2 B1 B2 e1 e2 :
    (0 < k -> ap_exp (k - 1) (e1, def_funs B1 B1 rho1 rho1) (e2, def_funs B2 B2 rho2 rho2)) ->
    ap_exp k (Efun B1 e1, rho1) (Efun B2 e2, rho2).
  Proof.
    intros H. apply ap_exp_a_0. apply a_src_fun; [ apply tgt_oot_0 |]. intros Hlt.
    eapply a_tgt_fun. apply ap_exp_a_0. now apply H.
  Qed.

  Lemma ap_exp_prim_val_compat k rho1 rho2 x p e1 e2 :
    (forall m, m < k -> ap_exp m (e1, M.set x (Vprim p) rho1) (e2, M.set x (Vprim p) rho2)) ->
    ap_exp k (Eprim_val x p e1, rho1) (Eprim_val x p e2, rho2).
  Proof.
    intros H. apply ap_exp_a_0. apply a_src_prim_val; [ apply tgt_oot_0 |]. intros Hlt.
    eapply a_tgt_prim_val. apply ap_exp_a_0. apply H. lia.
  Qed.

  Lemma ap_exp_prim_compat k rho1 rho2 x p ys e1 e2 :
    ap_exp k (Eprim x p ys e1, rho1) (e2, rho2).
  Proof. apply ap_exp_a_0. apply a_src_prim. apply tgt_oot_0. Qed.

End ApRel.
