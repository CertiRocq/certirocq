(* The relation of the apply pass between whole programs: what it says about their runs, how
   it composes with the relations of the other passes, and linking. *)

From Stdlib Require Import NArith.BinNat Relations.Relations Lists.List micromega.Lia
     Sets.Ensembles Arith Classes.RelationClasses.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.term_util LambdaANF.identifiers
        LambdaANF.map_util LambdaANF.Ensembles_util LambdaANF.List_util LambdaANF.tactics
        LambdaANF.set_util LambdaANF.algebra LambdaANF.rel_comp LambdaANF.bounds
        LambdaANF.div_bound LambdaANF.apply_rel.

Import ListNotations.

Close Scope Z_scope.

(** * The values of the two programs *)

(* Like [value_ref_cc]: a function of the source is a closure record of the target. The
   record may have a second entry. *)
Inductive value_ref_ap : val -> val -> Prop :=
| Ref_constr :
    forall c vs1 vs2, Forall2 value_ref_ap vs1 vs2 -> value_ref_ap (Vconstr c vs1) (Vconstr c vs2)
| Ref_clo :
    forall rho B f c rho' B' f' env,
      value_ref_ap (Vfun rho B f) (Vconstr c [Vfun rho' B' f'; env])
| Ref_clo2 :
    forall rho B f c rho' B' f' env g,
      value_ref_ap (Vfun rho B f) (Vconstr c [Vfun rho' B' f'; env; g])
| Ref_int : forall i, value_ref_ap (Vint i) (Vint i)
| Ref_prim : forall p, value_ref_ap (Vprim p) (Vprim p).

Lemma value_ref_ap_r v1 :
  forall v2 v3, value_ref_ap v1 v2 -> value_ref v2 v3 -> value_ref_ap v1 v3.
Proof.
  induction v1 using val_ind'; intros v2 v3 H12 H23.
  - inv H12. match goal with H : Forall2 _ [] _ |- _ => inv H end.
    destruct v3; simpl in H23; try contradiction. destruct H23 as [<- H]. inv H.
    constructor. constructor.
  - inv H12. match goal with H : Forall2 _ (_ :: _) _ |- _ => inv H end.
    destruct v3 as [c3 vs3 | | |]; simpl in H23; try contradiction. destruct H23 as [<- H]. inv H.
    constructor. constructor.
    + eapply IHv1; [ eassumption | apply value_ref_eq; eassumption ].
    + assert (Hx : value_ref_ap (Vconstr t l) (Vconstr t l'0)).
      { eapply IHv0; [ constructor; eassumption | simpl; split; [ reflexivity | eassumption ] ]. }
      inv Hx. assumption.
  - inv H12.
    + destruct v3 as [c3 vs3 | | |]; simpl in H23; try contradiction. destruct H23 as [<- H]. inv H.
      match goal with H : Forall2 _ [_] _ |- _ => inv H end.
      match goal with H : Forall2 _ [] _ |- _ => inv H end.
      match goal with H : value_ref' (Vfun _ _ _) ?y |- _ => destruct y; simpl in H; try contradiction end.
      constructor.
    + destruct v3 as [c3 vs3 | | |]; simpl in H23; try contradiction. destruct H23 as [<- H]. inv H.
      match goal with H : Forall2 _ [_; _] _ |- _ => inv H end.
      match goal with H : Forall2 _ [_] _ |- _ => inv H end.
      match goal with H : Forall2 _ [] _ |- _ => inv H end.
      match goal with H : value_ref' (Vfun _ _ _) ?y |- _ => destruct y; simpl in H; try contradiction end.
      constructor.
  - inv H12. destruct v3; simpl in H23; try contradiction. subst. constructor.
  - inv H12. destruct v3; simpl in H23; try contradiction. subst. constructor.
Qed.

Section ApLink.

  (* The source runs with the table [cenv], the target with [cenv'] *)
  Context (cenv cenv' : ctor_env) (clo_tag c2 : ctor_tag) (t3 : fun_tag).

  Notation ap_val := (apply_rel.ap_val cenv cenv' clo_tag c2 t3).
  Notation ap_exp := (ap_exp' cenv cenv' ap_val).
  Notation ap_var_env := (apply_rel.ap_var_env cenv cenv' clo_tag c2 t3).
  Notation bsf1 := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation bsf2 := (@bstep_fuel cenv' nat fuel_res (nat * nat) trace_res).
  Notation div1 := (@diverge cenv nat fuel_res (nat * nat) trace_res).
  Notation div2 := (@diverge cenv' nat fuel_res (nat * nat) trace_res).

  Lemma ap_val_fun_inv k rho B f v :
    ap_val k (Vfun rho B f) v -> exists rho' B' f', v = Vfun rho' B' f'.
  Proof. intros H. apply ap_val_eq in H. destruct v; simpl in H; try contradiction. eauto. Qed.

  (* The value after closure conversion, then after the apply pass *)
  Lemma value_ref_cc_ap v1 :
    forall v2 v3, value_ref_cc v1 v2 -> ap_val 0 v2 v3 -> value_ref_ap v1 v3.
  Proof.
    induction v1 using val_ind'; intros v2 v3 H12 H23.
    - destruct v2 as [c vs2 | | |]; simpl in H12; try contradiction. destruct H12 as [<- H]. inv H.
      apply ap_val_eq in H23. destruct v3 as [c3 vs3 | | |]; simpl in H23; try contradiction.
      destruct H23 as [[<- H] | (_ & _ & f1 & e1 & f2 & e2 & g2 & Heq & _)]; [| discriminate ].
      inv H. constructor. constructor.
    - destruct v2 as [c vs2 | | |]; simpl in H12; try contradiction. destruct H12 as [<- H]. inv H.
      apply ap_val_eq in H23. destruct v3 as [c3 vs3 | | |]; simpl in H23; try contradiction.
      destruct H23 as [[<- H] | (_ & _ & f1 & e1 & f2 & e2 & g2 & Heq & _ & Hfun & _)].
      + inv H. constructor. constructor.
        * eapply IHv1; [ apply value_ref_cc_eq; eassumption | eassumption ].
        * assert (Hx : value_ref_ap (Vconstr t l) (Vconstr t l'0)).
          { eapply IHv0 with (v2 := Vconstr t l'); [ simpl; split; [ reflexivity | eassumption ] |].
            apply ap_val_eq. left. split; [ reflexivity | eassumption ]. }
          inv Hx. assumption.
      + (* the first field of a closure is a function: it is not the image of a source value *)
        inv Heq. exfalso. destruct f1; simpl in Hfun; try contradiction.
        match goal with H : value_ref_cc' v1 (Vfun _ _ _) |- _ => destruct v1; simpl in H; contradiction end.
    - destruct v2 as [c vs2 | | |]; simpl in H12; try contradiction.
      destruct vs2 as [| f2 vs2]; [ contradiction |]. destruct f2; try contradiction.
      destruct vs2 as [| env2 [| ? ?]]; try contradiction.
      apply ap_val_eq in H23. destruct v3 as [c3 vs3 | | |]; simpl in H23; try contradiction.
      destruct H23 as [[<- H] | (_ & -> & f1 & e1 & f2' & e2 & g2 & Heq & -> & Hfun & Hf & _)].
      + inv H. match goal with H : Forall2 _ [_] _ |- _ => inv H end.
        match goal with H : Forall2 _ [] _ |- _ => inv H end.
        match goal with H : ap_val 0 (Vfun _ _ _) _ |- _ =>
                        destruct (ap_val_fun_inv _ _ _ _ _ H) as (? & ? & ? & ->) end.
        constructor.
      + inv Heq. destruct (ap_val_fun_inv _ _ _ _ _ Hf) as (? & ? & ? & ->). constructor.
    - destruct v2; simpl in H12; try contradiction. subst.
      apply ap_val_eq in H23. destruct v3; simpl in H23; try contradiction. subst. constructor.
    - destruct v2; simpl in H12; try contradiction. subst.
      apply ap_val_eq in H23. destruct v3; simpl in H23; try contradiction. subst. constructor.
  Qed.

  (** * The relation between two programs *)

  Definition ap_link (e1 e2 : exp) : Prop :=
    preserves_fv e1 e2 /\
    forall k rho1 rho2,
      (forall z, occurs_free e1 z -> ap_var_env k rho1 rho2 z z) ->
      binding_in_map (occurs_free e1) rho1 ->
      ap_exp k (e1, rho1) (e2, rho2).

  Lemma closed_no_fv e z : closed_exp e -> ~ occurs_free e z.
  Proof. intros Hc Hz. apply (proj1 Hc) in Hz. inv Hz. Qed.

  Lemma closed_fv e1 e2 : closed_exp e1 -> preserves_fv e1 e2 -> closed_exp e2.
  Proof.
    intros Hc Hfv. split; [| intros z Hz; inv Hz ].
    intros z Hz. apply Hfv in Hz. now apply (proj1 Hc) in Hz.
  Qed.

  (* If the source returns a value, so does the target *)
  Lemma ap_link_term e1 e2 rho1 rho2 v1 cin cout :
    closed_exp e1 -> ap_link e1 e2 -> bsf1 rho1 e1 cin (Res v1) cout ->
    exists v2 cin' cout', bsf2 rho2 e2 cin' (Res v2) cout' /\ ap_val 0 v1 v2.
  Proof.
    intros Hc [_ Hl] Hrun.
    edestruct (Hl cin rho1 rho2) as (r2 & cin' & cout' & Hrun2 & Hle & Hres);
      [ intros z Hz; exfalso; eapply closed_no_fv; eassumption
      | intros z Hz; exfalso; eapply closed_no_fv; eassumption
      | apply Nat.le_refl | exact Hrun |].
    destruct r2 as [| v2]; [ destruct Hres |]. simpl in Hres. rewrite Nat.sub_diag in Hres.
    exists v2, cin', cout'. split; [ exact Hrun2 | exact Hres ].
  Qed.

  Lemma bsf_oot_le rho e c c' tr :
    c <= c' -> bsf2 rho e c' OOT tr -> exists tr', bsf2 rho e c OOT tr'.
  Proof.
    intros Hle Hrun. replace c' with ((c' - c) + c) in Hrun by lia.
    destruct (@bstep_fuel_OOT_monotonic cenv' nat fuel_res (nat * nat) trace_res rho e (c' - c) c tr Hrun)
      as (tr' & c0 & Hrun' & _).
    exists tr'. exact Hrun'.
  Qed.

  (* If the source runs forever, so does the target *)
  Lemma ap_link_div e1 e2 rho1 rho2 :
    closed_exp e1 -> ap_link e1 e2 -> div1 rho1 e1 -> div2 rho2 e2.
  Proof.
    intros Hc [_ Hl] Hdiv c. destruct (Hdiv c) as [t Hrun].
    edestruct (Hl c rho1 rho2) as (r2 & cin' & cout' & Hrun2 & Hle & Hres);
      [ intros z Hz; exfalso; eapply closed_no_fv; eassumption
      | intros z Hz; exfalso; eapply closed_no_fv; eassumption
      | apply Nat.le_refl | exact Hrun |].
    destruct r2 as [| v2]; [| destruct Hres ].
    eapply bsf_oot_le; eassumption.
  Qed.

  (** * Linking *)

  Lemma ap_link_preserves_linking lf x e1 e2 e1' e2' :
    ap_link e1 e2 -> ap_link e1' e2' ->
    closed_exp e1 -> occurs_free e1' \subset [set x] ->
    ap_link (link lf x e1 e1') (link lf x e2 e2').
  Proof.
    intros [Hfv1 Hl1] [Hfv2 Hl2] Hc Hx.
    assert (Hc2 : closed_exp e2) by (eapply closed_fv; eassumption).
    assert (Hx2 : occurs_free e2' \subset [set x]) by (eapply Included_trans; [ exact Hfv2 | exact Hx ]).
    split.
    - intros z Hz. exfalso. eapply closed_no_fv; [ eapply (link_closed lf x e2 e2'); eassumption | exact Hz ].
    - intros k rho1 rho2 _ _. unfold link.
      apply ap_exp_fun_compat. intros Hlt. simpl def_funs.
      eapply ap_exp_letapp_compat.
      + intros v1 Hg. rewrite M.gss in Hg. inv Hg. eexists. split; [ apply M.gss |].
        apply ap_val_eq. intros vs1 vs2 j t xs1 eb rho1' Hlen Hfd Hset.
        simpl in Hfd. rewrite peq_true in Hfd. inv Hfd.
        destruct vs1; [| discriminate ]. simpl in Hset. inv Hset.
        destruct vs2; [| discriminate ].
        do 3 eexists. split; [ simpl; rewrite peq_true; reflexivity |]. split; [ reflexivity |].
        intros Hj _. apply Hl1; intros z Hz; exfalso; (eapply closed_no_fv; [ exact Hc | exact Hz ]).
      + constructor.
      + intros m v1 v2 Hm Hv. apply Hl2.
        * intros z Hz. apply Hx in Hz. inv Hz. now apply ap_var_env_extend_eq.
        * intros z Hz. apply Hx in Hz. inv Hz. rewrite M.gss. eauto.
  Qed.

  (** * The whole pipeline *)

  (* The target refines the source: they run with different tables *)
  Definition refines2 (vref : val -> val -> Prop) (e1 e2 : exp) : Prop :=
    (forall v1 c1 t1,
        bsf1 emp e1 c1 (Res v1) t1 ->
        exists v2 c2 t2, bsf2 emp e2 c2 (Res v2) t2 /\ vref v1 v2) /\
    (div1 emp e1 -> div2 emp e2).

  Instance preserves_fv_trans : Transitive preserves_fv.
  Proof. intros a b c H1 H2. unfold preserves_fv in *. eapply Included_trans; eassumption. Qed.

  (* The passes up to closure conversion and after it, the apply pass, the passes after it *)
  Definition R_ap (n m l : nat) (e1 e4 : exp) : Prop :=
    exists e2 e3,
      R_n_exp cenv clo_tag preserves_fv (post_prop cenv) (simple_bound 0) (simple_bound 0) n m e1 e2 /\
      ap_link e2 e3 /\
      preord_exp_n cenv' preserves_fv (post_prop cenv') l e3 e4.

  Lemma R_n_exp_pres_fv ce P PG n m e1 e2 :
    R_n_exp ce clo_tag preserves_fv (post_prop ce) P PG n m e1 e2 -> preserves_fv e1 e2.
  Proof.
    intros (a & Ha & b & [Hab _] & Hb).
    apply preord_exp_n_wf_pres in Ha; [| exact preserves_fv_trans ].
    apply preord_exp_n_wf_pres in Hb; [| exact preserves_fv_trans ].
    eapply preserves_fv_trans; [ exact Ha |]. eapply preserves_fv_trans; [ exact Hab | exact Hb ].
  Qed.

  (* The whole relation adds no free variables *)
  Lemma R_ap_fv n m l e1 e4 : R_ap n m l e1 e4 -> preserves_fv e1 e4.
  Proof.
    intros (e2 & e3 & H12 & [H23 _] & H34).
    apply R_n_exp_pres_fv in H12. apply preord_exp_n_wf_pres in H34; [| exact preserves_fv_trans ].
    eapply preserves_fv_trans; [ exact H12 |]. eapply preserves_fv_trans; [ exact H23 | exact H34 ].
  Qed.

  Lemma preord_exp_n_in_refines ce n e1 e2 :
    closed_exp e1 ->
    preord_exp_n ce preserves_fv (post_prop ce) n e1 e2 ->
    refines ce value_ref e1 e2.
  Proof.
    intros Hc Hrel. split.
    - intros v1 c1 t1 Hrun.
      edestruct (preord_exp_n_impl ce preserves_fv (post_prop ce)) with (rho2 := emp)
        as (r2 & c2' & t2 & Hrun2 & Hres);
        [ intros a b H; exact H | exact preserves_fv_trans | exact Hc | exact Hrel | exact Hrun |].
      destruct r2 as [| v2]; [ exfalso; eapply preord_res_n_OOT_r; exact Hres |].
      exists v2, c2', t2. split; [ exact Hrun2 | eapply preord_res_n_in_value_ref; exact Hres ].
    - intros Hdiv.
      eapply preord_exp_n_preserves_divergence with (wf_pres := preserves_fv) (post_prop := post_prop ce);
        [ exact preserves_fv_trans | intros a b H Hca; eapply closed_fv; eassumption
          | intros P PG Hp; exact (proj2 Hp) | exact Hc | exact Hrel | exact Hdiv ].
  Qed.

  Lemma R_ap_in_refines n m l e1 e4 :
    closed_exp e1 -> R_ap n m l e1 e4 -> refines2 value_ref_ap e1 e4.
  Proof.
    intros Hc (e2 & e3 & H12 & H23 & H34).
    assert (Hc2 : closed_exp e2) by (eapply closed_fv; [ exact Hc | eapply R_n_exp_pres_fv; exact H12 ]).
    assert (Hc3 : closed_exp e3) by (eapply closed_fv; [ exact Hc2 | exact (proj1 H23) ]).
    assert (Hr12 : refines cenv value_ref_cc e1 e2).
    { eapply R_n_exp_in_refines with (wf_pres := preserves_fv) (PostProp := post_prop cenv);
        [ intros a b H; exact H | exact preserves_fv_trans | intros P PG Hp; exact (proj2 Hp)
          | eapply simple_bound_post_upper_bound | exact Hc | exact H12 ]. }
    assert (Hr34 := preord_exp_n_in_refines _ _ _ _ Hc3 H34).
    split.
    - intros v1 c1 t1 Hrun.
      destruct (proj1 Hr12 _ _ _ Hrun) as (v2 & c2' & t2 & Hrun2 & Hv12).
      destruct (ap_link_term _ _ emp emp _ _ _ Hc2 H23 Hrun2) as (v3 & c3 & t3' & Hrun3 & Hv23).
      destruct (proj1 Hr34 _ _ _ Hrun3) as (v4 & c4 & t4 & Hrun4 & Hv34).
      exists v4, c4, t4. split; [ exact Hrun4 |].
      eapply value_ref_ap_r; [ eapply value_ref_cc_ap; eassumption | exact Hv34 ].
    - intros Hdiv. apply (proj2 Hr34). eapply ap_link_div; [ exact Hc2 | exact H23 |].
      apply (proj2 Hr12). exact Hdiv.
  Qed.

  Lemma R_ap_preserves_linking lf x n1 m1 l1 n2 m2 l2 e1 e2 e1' e2' :
    R_ap n1 m1 l1 e1 e2 -> R_ap n2 m2 l2 e1' e2' ->
    closed_exp e1 -> occurs_free e1' \subset [set x] ->
    R_ap (n1 + n2) (m1 + m2) (l1 + l2) (link lf x e1 e1') (link lf x e2 e2').
  Proof.
    intros (a & b & Ha & Hab & Hb) (a' & b' & Ha' & Hab' & Hb') Hc Hfv.
    assert (Hca : closed_exp a) by (eapply closed_fv; [ exact Hc | eapply R_n_exp_pres_fv; exact Ha ]).
    assert (Hcb : closed_exp b) by (eapply closed_fv; [ exact Hca | exact (proj1 Hab) ]).
    assert (Hfa : occurs_free a' \subset [set x]).
    { eapply Included_trans; [ eapply R_n_exp_pres_fv; exact Ha' | exact Hfv ]. }
    assert (Hfb : occurs_free b' \subset [set x]).
    { eapply Included_trans; [ exact (proj1 Hab') | exact Hfa ]. }
    exists (link lf x a a'), (link lf x b b'). split; [| split ].
    - eapply Rel_exp_n_preserves_linking with (Pr := post_prop cenv);
        [ intros P PG Hp; exact (proj1 Hp) | eapply simple_bound_compat | exact Ha | exact Ha' | exact Hc | exact Hfv ].
    - apply ap_link_preserves_linking; assumption.
    - eapply preord_exp_n_preserves_linking with (Pr := post_prop cenv');
        [ intros P PG Hp; exact (proj1 Hp) | exact Hb | exact Hb' | exact Hcb | exact Hfb ].
  Qed.

End ApLink.
