(* Clight with parameters as temporaries is determinate up to the results of external
   calls. CompCert proves this only for Asm. *)

From compcert Require Import Coqlib Maps Integers Values Memory Events Globalenvs
  Smallstep Behaviors Ctypes Cop Clight.

Section Determinism.

  Context (ge : genv).

  Lemma deref_loc_determ ty m b ofs bf v1 v2 :
    deref_loc ty m b ofs bf v1 -> deref_loc ty m b ofs bf v2 -> v1 = v2.
  Proof.
    intros H1 H2. inv H1; inv H2; try congruence.
    match goal with H : load_bitfield _ _ _ _ _ _ _ _, H' : load_bitfield _ _ _ _ _ _ _ _ |- _ =>
      inv H; inv H' end. congruence.
  Qed.

  Lemma assign_loc_determ ce ty m b ofs bf v m1 m2 :
    assign_loc ce ty m b ofs bf v m1 -> assign_loc ce ty m b ofs bf v m2 -> m1 = m2.
  Proof.
    intros H1 H2. inv H1; inv H2; try congruence.
    match goal with H : store_bitfield _ _ _ _ _ _ _ _ _ _, H' : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ =>
      inv H; inv H' end. congruence.
  Qed.

  Lemma eval_expr_lvalue_determ e le m :
    (forall a v1, eval_expr ge e le m a v1 -> forall v2, eval_expr ge e le m a v2 -> v1 = v2) /\
    (forall a b1 o1 bf1, eval_lvalue ge e le m a b1 o1 bf1 ->
       forall b2 o2 bf2, eval_lvalue ge e le m a b2 o2 bf2 -> b1 = b2 /\ o1 = o2 /\ bf1 = bf2).
  Proof.
    apply eval_expr_lvalue_ind; intros;
      match goal with H : _ |- _ => inv H end;
      try match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [inv H] end;
      repeat match goal with
      | IH : forall v2, eval_expr _ _ _ _ ?a v2 -> _ = v2, H : eval_expr _ _ _ _ ?a _ |- _ =>
          let E := fresh in pose proof (IH _ H) as E; clear H; subst
      | IH : forall b2 o2 bf2, eval_lvalue _ _ _ _ ?a b2 o2 bf2 -> _,
        H : eval_lvalue _ _ _ _ ?a _ _ _ |- _ =>
          let E1 := fresh in let E2 := fresh in let E3 := fresh in
          destruct (IH _ _ _ H) as (E1 & E2 & E3); clear H; subst
      end;
      try (repeat split; congruence);
      try match goal with
      | H1 : deref_loc _ _ _ _ _ ?v1, H2 : deref_loc _ _ _ _ _ ?v2 |- ?v1 = ?v2 =>
          eapply deref_loc_determ; eauto
      end.
  Qed.

  Lemma eval_expr_determ e le m a v1 v2 :
    eval_expr ge e le m a v1 -> eval_expr ge e le m a v2 -> v1 = v2.
  Proof. intros. eapply eval_expr_lvalue_determ; eauto. Qed.

  Lemma eval_lvalue_determ e le m a b1 o1 bf1 b2 o2 bf2 :
    eval_lvalue ge e le m a b1 o1 bf1 -> eval_lvalue ge e le m a b2 o2 bf2 ->
    b1 = b2 /\ o1 = o2 /\ bf1 = bf2.
  Proof. intros. eapply eval_expr_lvalue_determ; eauto. Qed.

  Lemma eval_exprlist_determ e le m al tyl vl1 vl2 :
    eval_exprlist ge e le m al tyl vl1 -> eval_exprlist ge e le m al tyl vl2 -> vl1 = vl2.
  Proof.
    intros H1. revert vl2. induction H1; intros vl2 H2; inv H2; auto.
    assert (v1 = v0) by (eapply eval_expr_determ; eauto). subst.
    f_equal; [congruence | auto].
  Qed.

  Lemma alloc_variables_determ e m vars e1 m1 e2 m2 :
    alloc_variables ge e m vars e1 m1 -> alloc_variables ge e m vars e2 m2 ->
    e1 = e2 /\ m1 = m2.
  Proof.
    intros H1. revert e2 m2. induction H1; intros e' m' H2; inv H2; auto.
    rewrite H in H9. inv H9. auto.
  Qed.

  Lemma function_entry2_determ f vargs m e1 le1 m1 e2 le2 m2 :
    function_entry2 ge f vargs m e1 le1 m1 -> function_entry2 ge f vargs m e2 le2 m2 ->
    e1 = e2 /\ le1 = le2 /\ m1 = m2.
  Proof.
    intros H1 H2. inv H1; inv H2.
    match goal with
    | A1 : alloc_variables _ _ _ _ e1 m1, A2 : alloc_variables _ _ _ _ e2 m2 |- _ =>
        destruct (alloc_variables_determ _ _ _ _ _ _ _ A1 A2) as [-> ->]
    end.
    split; [|split]; congruence.
  Qed.

  Ltac det :=
    repeat match goal with
    | H1 : eval_expr ge ?e ?le ?m ?a ?v1, H2 : eval_expr ge ?e ?le ?m ?a ?v2 |- _ =>
        assert (v1 = v2) by (eapply eval_expr_determ; eauto); subst v2; clear H2
    | H1 : eval_lvalue ge ?e ?le ?m ?a _ _ _, H2 : eval_lvalue ge ?e ?le ?m ?a _ _ _ |- _ =>
        destruct (eval_lvalue_determ _ _ _ _ _ _ _ _ _ _ H1 H2) as (? & ? & ?); subst; clear H2
    | H1 : eval_exprlist ge ?e ?le ?m ?al ?tl ?v1, H2 : eval_exprlist ge ?e ?le ?m ?al ?tl ?v2 |- _ =>
        assert (v1 = v2) by (eapply eval_exprlist_determ; eauto); subst v2; clear H2
    | H1 : assign_loc _ ?ty ?m ?b ?o ?bf ?v ?m1, H2 : assign_loc _ ?ty ?m ?b ?o ?bf ?v ?m2 |- _ =>
        assert (m1 = m2) by (eapply assign_loc_determ; eauto); subst m2; clear H2
    | H1 : function_entry2 ge ?f ?a ?m _ _ _, H2 : function_entry2 ge ?f ?a ?m _ _ _ |- _ =>
        destruct (function_entry2_determ _ _ _ _ _ _ _ _ _ H1 H2) as (? & ? & ?); subst; clear H2
    | H1 : ?x = Some _, H2 : ?x = Some _ |- _ => rewrite H1 in H2; inv H2
    | H1 : ?x = fun_case_f _ _ _, H2 : ?x = fun_case_f _ _ _ |- _ => rewrite H1 in H2; inv H2
    end.

  (* The [sd_determ] condition of [determinate] *)
  Lemma step2_determ s t1 s1 t2 s2 :
    step2 ge s t1 s1 -> step2 ge s t2 s2 -> match_traces ge t1 t2 /\ (t1 = t2 -> s1 = s2).
  Proof.
    intros H1 H2. inv H1; inv H2; det;
      try (split; [constructor | auto]; fail);
      try match goal with
      | E1 : external_call ?ef _ ?vs ?m ?t1 _ _, E2 : external_call ?ef _ ?vs ?m ?t2 _ _ |- _ =>
          destruct (external_call_determ _ _ _ _ _ _ _ _ _ _ E1 E2) as [A B];
          split; [exact A | intros; destruct B as [-> ->]; auto]
      end;
      try discriminate;
      try match goal with H : _ \/ _ |- _ => solve [destruct H; discriminate] end;
      try match goal with H : is_call_cont _ |- _ => solve [inv H] end.
  Qed.

  Lemma step2_final_nostep s r : final_state s r -> forall t s', ~ step2 ge s t s'.
  Proof. intros H t s' H'. inv H. inv H'. Qed.

End Determinism.

Lemma semantics2_determinate p : determinate (semantics2 p).
Proof.
  constructor; simpl.
  - intros. exact (step2_determ (globalenv p) _ _ _ _ _ H H0).
  - red; simpl; intros s t s' H. inv H; simpl; try lia;
      eapply external_call_trace_length; eauto.
  - intros s1 s2 H1 H2. inv H1; inv H2.
    match goal with H : Genv.init_mem _ = _, H' : Genv.init_mem _ = _ |- _ => rewrite H in H'; inv H' end.
    subst ge ge0. match goal with A : Genv.find_symbol _ _ = _, B : Genv.find_symbol _ _ = _ |- _ => rewrite A in B; inv B end. congruence.
  - intros s r H t s' H'. eapply step2_final_nostep; eauto.
  - intros s r1 r2 H1 H2. inv H1; inv H2. auto.
Qed.
