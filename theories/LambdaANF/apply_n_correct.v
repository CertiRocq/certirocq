(* Correctness of [apply_n] *)

From Stdlib Require Import Lists.List NArith.BinNat PArith.BinPos micromega.Lia
     Sets.Ensembles Relations.Relations Arith Bool.Bool.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.Ensembles_util
        LambdaANF.List_util LambdaANF.tactics LambdaANF.map_util LambdaANF.set_util
        LambdaANF.functions LambdaANF.term_util LambdaANF.algebra
        LambdaANF.logical_relations LambdaANF.bounds LambdaANF.div_bound
        LambdaANF.merge_dup_funs LambdaANF.case_inline LambdaANF.case_inline_correct
        LambdaANF.apply_rel.
Require Import LambdaANF.apply_n.

Import ListNotations.

Close Scope Z_scope.


(** * What the rewriting does *)

Section Rw.

  Context (clo_tag c2 : ctor_tag) (t3 ts : fun_tag).
  Context (w : M.t var) (ap1 : helpers) (ap2 : list (fun_tag * fun_tag * var)) (sel0 sel1 : var).

  Notation R := (rw clo_tag c2 t3 ts w ap1 ap2 sel0 sel1).
  Notation Rf := (rw_fds clo_tag c2 t3 ts w ap1 ap2 sel0 sel1).
  Notation Mg := (merge t3 ap1 ap2).

  Lemma mem_false x l : apply_n.mem x l = false -> ~ List.In x l.
  Proof.
    unfold apply_n.mem. intros H Hin.
    assert (Ht : existsb (Pos.eqb x) l = true).
    { apply existsb_exists. exists x. split; [ exact Hin | apply Pos.eqb_refl ]. }
    congruence.
  Qed.

  Lemma is_call_spec cd c n f en c' n' f' g e1 args :
    is_call clo_tag cd c n f en c' n' f' g e1 args = true ->
    c = clo_tag /\ c' = clo_tag /\ n = 0%N /\ n' = 1%N /\ f = f' /\ g = cd /\ e1 = en /\
    ~ List.In cd args /\ ~ List.In en args /\ args <> [].
  Proof.
    unfold is_call. rewrite !andb_true_iff.
    intros [[[[[[[[[H1 H2] H3] H4] H5] H6] H7] H8] H9] H10].
    apply Pos.eqb_eq in H1. apply Pos.eqb_eq in H2. apply N.eqb_eq in H3. apply N.eqb_eq in H4.
    apply Pos.eqb_eq in H5. apply Pos.eqb_eq in H6. apply Pos.eqb_eq in H7.
    apply negb_true_iff in H8. apply negb_true_iff in H9. apply negb_true_iff in H10.
    apply Nat.eqb_neq in H10.
    repeat (split; [ assumption |]). split; [ now apply mem_false |]. split; [ now apply mem_false |].
    intros ->. now apply H10.
  Qed.

  (* A field read that is not part of a call *)
  Definition rw_other (cd : var) (c : ctor_tag) (n : N) (f : var) (k' : exp) : exp :=
    if Pos.eqb c clo_tag then
      match n with
      | 0%N => Eletapp cd sel0 ts [f] k'
      | 1%N => Eletapp cd sel1 ts [f] k'
      | _ => Eproj cd c n f k'
      end
    else Eproj cd c n f k'.

  Lemma rw_other_cases cd c n f k' :
    (c = clo_tag /\ n = 0%N /\ rw_other cd c n f k' = Eletapp cd sel0 ts [f] k') \/
    (c = clo_tag /\ n = 1%N /\ rw_other cd c n f k' = Eletapp cd sel1 ts [f] k') \/
    ((c = clo_tag -> n <> 0%N /\ n <> 1%N) /\ rw_other cd c n f k' = Eproj cd c n f k').
  Proof.
    unfold rw_other. destruct (Pos.eqb_spec c clo_tag) as [-> | Hn].
    - destruct n as [| [p | p |]].
      + left. auto.
      + right. right. split; [ intros _; split; discriminate | reflexivity ].
      + right. right. split; [ intros _; split; discriminate | reflexivity ].
      + right. left. auto.
    - right. right. split; [ intros Heq; contradiction | reflexivity ].
  Qed.

  Lemma rw_Eproj cd c n f k1 :
    (exists en y t' args k m h,
        k1 = Eproj en clo_tag 1%N f (Eletapp y cd t' (en :: args) k) /\ c = clo_tag /\ n = 0%N /\
        assoc Pos.eqb t' ap1 = Some (m, h) /\ length args = m /\ args <> [] /\
        ~ List.In cd args /\ ~ List.In en args /\ occ cd k = 0 /\ occ en k = 0 /\
        ((exists a e', args = [a] /\ occ y k = 2 /\ Mg t' y f a (R k) = Some e' /\
                  R (Eproj cd c n f k1) = e') \/
         R (Eproj cd c n f k1) = Eletapp y h t' (f :: args) (R k))) \/
    (exists en t' args m h,
        k1 = Eproj en clo_tag 1%N f (Eapp cd t' (en :: args)) /\ c = clo_tag /\ n = 0%N /\
        assoc Pos.eqb t' ap1 = Some (m, h) /\ length args = m /\ args <> [] /\
        ~ List.In cd args /\ ~ List.In en args /\
        R (Eproj cd c n f k1) = Eapp h t' (f :: args)) \/
    R (Eproj cd c n f k1) = rw_other cd c n f (R k1).
  Proof.
    destruct k1 as [ | | en c' n' f' k2 | | | | | | ]; try (right; right; reflexivity).
    destruct k2 as [ | | | y g t' ys k | | g t' ys | | | ]; try (right; right; reflexivity).
    - (* a call whose result is bound *)
      destruct ys as [| e1 args]; [ right; right; reflexivity |].
      cbn [rw]. destruct (assoc Pos.eqb t' ap1) as [[m h] |] eqn:Has; [| right; right; reflexivity ].
      destruct (is_call clo_tag cd c n f en c' n' f' g e1 args && Nat.eqb (length args) m &&
                Nat.eqb (occ cd k) 0 && Nat.eqb (occ en k) 0) eqn:Hc; [| right; right; reflexivity ].
      left.
      apply andb_prop in Hc. destruct Hc as [Hc Hoen]. apply andb_prop in Hc. destruct Hc as [Hc Hocd].
      apply andb_prop in Hc. destruct Hc as [Hc Hlen].
      apply is_call_spec in Hc. destruct Hc as (-> & -> & -> & -> & <- & -> & -> & Hcd & Hen & Hne).
      apply Nat.eqb_eq in Hlen. apply Nat.eqb_eq in Hocd. apply Nat.eqb_eq in Hoen.
      exists en, y, t', args, k, m, h.
      repeat (split; [ first [ reflexivity | assumption ] |]).
      destruct args as [| a [| a' args']].
      + contradiction.
      + destruct (Nat.eqb (occ y k) 2) eqn:Hoy; [| right; reflexivity ]. apply Nat.eqb_eq in Hoy.
        destruct (Mg t' y f a (R k)) as [e' |] eqn:Hm.
        * left. exists a, e'. split; [ reflexivity |]. split; [ exact Hoy |]. split; [ exact Hm | reflexivity ].
        * right. reflexivity.
      + right. reflexivity.
    - (* a tail call *)
      destruct ys as [| e1 args]; [ right; right; reflexivity |].
      cbn [rw]. destruct (assoc Pos.eqb t' ap1) as [[m h] |] eqn:Has; [| right; right; reflexivity ].
      destruct (is_call clo_tag cd c n f en c' n' f' g e1 args && Nat.eqb (length args) m) eqn:Hc;
        [| right; right; reflexivity ].
      right. left.
      apply andb_prop in Hc. destruct Hc as [Hc Hlen].
      apply is_call_spec in Hc. destruct Hc as (-> & -> & -> & -> & <- & -> & -> & Hcd & Hen & Hne).
      apply Nat.eqb_eq in Hlen.
      exists en, t', args, m, h.
      repeat (split; [ first [ reflexivity | assumption ] |]). reflexivity.
  Qed.

  Lemma merge_Some ta y f a k e' :
    Mg ta y f a k = Some e' ->
    (exists z g t' b k'' tb n1 h2,
        k = Eletapp z g t' [y; b] k'' /\ tag_of g ap1 = Some (tb, n1) /\ b <> y /\ occ y k'' = 0 /\
        assoc eq_tag2 (ta, tb) ap2 = Some h2 /\ e' = Eletapp z h2 t3 [f; a; b] k'') \/
    (exists g t' b tb n1 h2,
        k = Eapp g t' [y; b] /\ tag_of g ap1 = Some (tb, n1) /\ b <> y /\
        assoc eq_tag2 (ta, tb) ap2 = Some h2 /\ e' = Eapp h2 t3 [f; a; b]).
  Proof.
    unfold merge. destruct k; try discriminate.
    - destruct l as [| y' [| b [| ? ?]]]; destruct (tag_of v0 ap1) as [[tb n1] |] eqn:Ht; try discriminate.
      destruct (Pos.eqb y' y && negb (Pos.eqb b y) && Nat.eqb (occ y k) 0) eqn:Hc; try discriminate.
      destruct (assoc eq_tag2 (ta, tb) ap2) as [h2 |] eqn:Ha; try discriminate.
      intros H. inv H. left.
      apply andb_prop in Hc. destruct Hc as [Hc Ho]. apply andb_prop in Hc. destruct Hc as [Hy Hb].
      apply Pos.eqb_eq in Hy. apply negb_true_iff in Hb. apply Pos.eqb_neq in Hb. apply Nat.eqb_eq in Ho.
      subst. do 8 eexists. repeat (split; [ first [ reflexivity | eassumption ] |]). reflexivity.
    - destruct l as [| y' [| b [| ? ?]]]; destruct (tag_of v ap1) as [[tb n1] |] eqn:Ht; try discriminate.
      destruct (Pos.eqb y' y && negb (Pos.eqb b y)) eqn:Hc; try discriminate.
      destruct (assoc eq_tag2 (ta, tb) ap2) as [h2 |] eqn:Ha; try discriminate.
      intros H. inv H. right.
      apply andb_prop in Hc. destruct Hc as [Hy Hb].
      apply Pos.eqb_eq in Hy. apply negb_true_iff in Hb. apply Pos.eqb_neq in Hb.
      subst. do 6 eexists. repeat (split; [ first [ reflexivity | eassumption ] |]). reflexivity.
  Qed.

  Lemma tag_of_In g l t n : tag_of g l = Some (t, n) -> List.In (t, (n, g)) l.
  Proof.
    induction l as [| [t0 [n0 h0]] l IH]; simpl; [ discriminate |].
    destruct (Pos.eqb_spec g h0) as [-> | Hneq]; intros H; [ inv H; now left | right; now apply IH ].
  Qed.

  Lemma assoc_In t m h (l : helpers) : assoc Pos.eqb t l = Some (m, h) -> List.In (t, (m, h)) l.
  Proof.
    induction l as [| [t0 [n0 h0]] l IH]; simpl; [ discriminate |].
    destruct (Pos.eqb_spec t t0) as [-> | Hneq]; intros H; [ inv H; now left | right; now apply IH ].
  Qed.

  (* The helpers have different names *)
  Definition names1 (l : helpers) : list var := List.map (fun p => snd (snd p)) l.

  Lemma assoc_tag_of t m h (l : helpers) :
    NoDup (names1 l) -> assoc Pos.eqb t l = Some (m, h) -> tag_of h l = Some (t, m).
  Proof.
    induction l as [| [t0 [n0 h0]] l IH]; simpl; [ discriminate |]. intros Hnd Ha. inv Hnd.
    destruct (Pos.eqb_spec t t0) as [-> | Hneq].
    - inv Ha. now rewrite Pos.eqb_refl.
    - destruct (Pos.eqb_spec h h0) as [-> | Hneq'].
      + exfalso. match goal with H : ~ List.In h0 _ |- _ => apply H end.
        apply assoc_In in Ha. apply in_map_iff. exists (t, (m, h0)). split; [ reflexivity | exact Ha ].
      + now apply IH.
  Qed.

  Lemma rw_Econstr x c ys k : exists c' ys', R (Econstr x c ys k) = Econstr x c' ys' (R k).
  Proof.
    cbn [rw]. destruct (Pos.eqb c clo_tag); [| now eauto ].
    destruct ys as [| g [| en [| ? ?]]]; try now eauto.
    destruct (M.get g w); now eauto.
  Qed.

  Lemma rw_Econstr_cases x c ys k :
    (exists g en g2, c = clo_tag /\ ys = [g; en] /\ M.get g w = Some g2 /\
                R (Econstr x c ys k) = Econstr x c2 [g; en; g2] (R k)) \/
    R (Econstr x c ys k) = Econstr x c ys (R k).
  Proof.
    cbn [rw]. destruct (Pos.eqb_spec c clo_tag) as [-> | Hn]; [| now right ].
    destruct ys as [| g [| en [| ? ?]]]; try now right.
    destruct (M.get g w) as [g2 |] eqn:Hg; [| now right ].
    left. exists g, en, g2. auto.
  Qed.

  (* A call of a helper in the result comes from a call of a closure *)
  Lemma rw_letapp_helper k z g t'' y b k'' tb n1 :
    NoDup (names1 ap1) ->
    R k = Eletapp z g t'' [y; b] k'' -> tag_of g ap1 = Some (tb, n1) -> ~ occurs_free k g ->
    exists cd' en' k0,
      k = Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y (Eletapp z cd' tb [en'; b] k0)) /\
      k'' = R k0 /\ t'' = tb /\ assoc Pos.eqb tb ap1 = Some (1, g) /\
      cd' <> b /\ en' <> b /\ occ cd' k0 = 0 /\ occ en' k0 = 0.
  Proof.
    intros Hnd H Ht Hfree. destruct k.
    - destruct (rw_Econstr v c l k) as (c' & ys' & Heq). rewrite Heq in H. discriminate.
    - cbn [rw] in H. discriminate.
    - destruct (rw_Eproj v c n v0 k)
        as [(en & y0 & t' & args & k0 & m & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Hocd & Hoen
             & [(a & e' & -> & Hoy & Hm & Heq) | Heq])
           | [(en & t' & args & m & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Heq) | Heq]];
        rewrite Heq in H; clear Heq.
      + subst e'. destruct (merge_Some _ _ _ _ _ _ Hm)
          as [(z0 & g0 & t0 & b0 & k1 & tb0 & n0 & h2 & _ & _ & _ & _ & _ & He)
             | (g0 & t0 & b0 & tb0 & n0 & h2 & _ & _ & _ & _ & He)]; discriminate.
      + inv H. assert (Ht' := assoc_tag_of _ _ _ _ Hnd Has). rewrite Ht in Ht'. inv Ht'.
        simpl. exists v, en, k0. repeat (split; [ reflexivity |]). split; [ assumption |].
        split; [ intros ->; apply Hcd; now left |]. split; [ intros ->; apply Hen; now left |].
        split; assumption.
      + discriminate.
      + unfold rw_other in H. destruct (Pos.eqb c clo_tag); [| discriminate ].
        destruct n as [| [p | p |]]; discriminate.
    - cbn [rw] in H. inv H. exfalso. apply Hfree. constructor. now left.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. discriminate.
  Qed.

  Lemma rw_app_helper k g t'' y b tb n1 :
    NoDup (names1 ap1) ->
    R k = Eapp g t'' [y; b] -> tag_of g ap1 = Some (tb, n1) -> ~ occurs_free k g ->
    exists cd' en',
      k = Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y (Eapp cd' tb [en'; b])) /\
      t'' = tb /\ assoc Pos.eqb tb ap1 = Some (1, g) /\ cd' <> b /\ en' <> b.
  Proof.
    intros Hnd H Ht Hfree. destruct k.
    - destruct (rw_Econstr v c l k) as (c' & ys' & Heq). rewrite Heq in H. discriminate.
    - cbn [rw] in H. discriminate.
    - destruct (rw_Eproj v c n v0 k)
        as [(en & y0 & t' & args & k0 & m & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Hocd & Hoen
             & [(a & e' & -> & Hoy & Hm & Heq) | Heq])
           | [(en & t' & args & m & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Heq) | Heq]];
        rewrite Heq in H; clear Heq.
      + subst e'. destruct (merge_Some _ _ _ _ _ _ Hm)
          as [(z0 & g0 & t0 & b0 & k1 & tb0 & n0 & h2 & _ & _ & _ & _ & _ & He)
             | (g0 & t0 & b0 & tb0 & n0 & h2 & _ & _ & _ & _ & He)]; discriminate.
      + discriminate.
      + inv H. assert (Ht' := assoc_tag_of _ _ _ _ Hnd Has). rewrite Ht in Ht'. inv Ht'.
        simpl. exists v, en. repeat (split; [ reflexivity |]). split; [ assumption |].
        split; [ intros ->; apply Hcd; now left | intros ->; apply Hen; now left ].
      + unfold rw_other in H. destruct (Pos.eqb c clo_tag); [| discriminate ].
        destruct n as [| [p | p |]]; discriminate.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. inv H. exfalso. apply Hfree. now constructor.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. discriminate.
    - cbn [rw] in H. discriminate.
  Qed.

End Rw.


(** * Semantics *)

Section Sem.

  Context (cenv cenv' : ctor_env).
  Context (clo_tag c2 : ctor_tag) (t3 ts : fun_tag).
  Context (w : M.t var) (ap1 : helpers) (ap2 : list (fun_tag * fun_tag * var)) (sel0 sel1 : var).

  Notation R := (rw clo_tag c2 t3 ts w ap1 ap2 sel0 sel1).
  Notation Rf := (rw_fds clo_tag c2 t3 ts w ap1 ap2 sel0 sel1).
  Notation Mg := (merge t3 ap1 ap2).
  Notation ap_val := (apply_rel.ap_val cenv cenv' clo_tag c2 t3).
  Notation ap_exp := (ap_exp' cenv cenv' ap_val).
  Notation ap_exp_a := (apply_rel.ap_exp_a cenv cenv' clo_tag c2 t3).
  Notation ap_var_env := (apply_rel.ap_var_env cenv cenv' clo_tag c2 t3).
  Notation tgt_oot := (apply_rel.tgt_oot cenv').
  Notation bsf1 := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation bsf2 := (@bstep_fuel cenv' nat fuel_res (nat * nat) trace_res).

  (* The table of the target has the constructors of the source, and the two closure
     constructors in one type. The source has no closure constructor. *)
  Context (Hext : forall c i, M.get c cenv = Some i -> M.get c cenv' = Some i)
          (Hclo : M.get clo_tag cenv = None)
          (Hneq : clo_tag <> c2)
          (Hcc : exists i1 i2, M.get clo_tag cenv' = Some i1 /\ M.get c2 cenv' = Some i2 /\
                          ctor_ind_tag i1 = ctor_ind_tag i2).

  Lemma case_clo (e1 e2 : exp) t :
    t = clo_tag \/ t = c2 -> caseConsistent cenv' [(clo_tag, e1); (c2, e2)] t.
  Proof.
    destruct Hcc as (i1 & i2 & H1 & H2 & Heq). intros [-> | ->].
    - econstructor; [ exact H1 | exact H1 | reflexivity |].
      econstructor; [ exact H1 | exact H2 | exact Heq | constructor ].
    - econstructor; [ exact H2 | exact H1 | now symmetry |].
      econstructor; [ exact H2 | exact H2 | reflexivity | constructor ].
  Qed.

  (** ** The helpers *)

  (* [cd = f.0; en = f.1; cd(en, args)] *)
  Definition callk_shape (c : ctor_tag) (t : fun_tag) (f cd en : var) (args : list var) : exp :=
    Eproj cd c 0%N f (Eproj en c 1%N f (Eapp cd t (en :: args))).

  Definition apply1_body (t : fun_tag) (f : var) (args : list var) (cd en cd' en' : var) : exp :=
    Ecase f [(clo_tag, callk_shape clo_tag t f cd en args); (c2, callk_shape c2 t f cd' en' args)].

  (* The body of the helper of an unknown call is four steps ahead of the code of the closure *)
  Lemma apply1_callee j t f0 args0 cd en cd' en' (rhoh : env) vs1 vf2 env1 avs1 avs2
        rhoc1 Bc g1 xs1 eb1 rhoc1' :
    ~ List.In cd (f0 :: args0) -> ~ List.In en (f0 :: args0) -> cd <> en ->
    ~ List.In cd' (f0 :: args0) -> ~ List.In en' (f0 :: args0) -> cd' <> en' ->
    M.get f0 rhoh = Some vf2 -> get_list args0 rhoh = Some avs2 ->
    ap_val (S j) (Vconstr clo_tag vs1) vf2 ->
    nthN vs1 0%N = Some (Vfun rhoc1 Bc g1) -> nthN vs1 1%N = Some env1 ->
    find_def g1 Bc = Some (t, xs1, eb1) ->
    set_lists xs1 (env1 :: avs1) (def_funs Bc Bc rhoc1 rhoc1) = Some rhoc1' ->
    Forall2 (ap_val j) avs1 avs2 ->
    ap_exp_a 4 j (eb1, rhoc1') (apply1_body t f0 args0 cd en cd' en', rhoh).
  Proof.
    intros Hcd Hen Hce Hcd' Hen' Hce' Hf0 Hargs Hv Hn0 Hn1 Hfd Hs Hall.
    rewrite ap_val_eq in Hv. destruct vf2 as [t2 vs2 | | |]; try contradiction.
    (* the code and the environment of the target closure, and the constructor *)
    assert (Hfields : exists cdv2 env2 cc x y,
               nthN vs2 0%N = Some cdv2 /\ nthN vs2 1%N = Some env2 /\
               ap_val (S j) (Vfun rhoc1 Bc g1) cdv2 /\ ap_val (S j) env1 env2 /\
               ((t2 = clo_tag /\ cc = clo_tag /\ x = cd /\ y = en) \/
                (t2 = c2 /\ cc = c2 /\ x = cd' /\ y = en'))).
    { destruct Hv as [[<- Hvs] | (_ & -> & f1 & e1 & f2 & e2 & g2 & -> & -> & _ & Hvf & Hve & _)].
      - destruct (Forall2_nthN _ _ _ _ _ Hvs Hn0) as (cdv2 & Hn0' & Hcdv).
        destruct (Forall2_nthN _ _ _ _ _ Hvs Hn1) as (env2 & Hn1' & Henv).
        exists cdv2, env2, clo_tag, cd, en. repeat (split; [ assumption |]). left. auto.
      - simpl in Hn0, Hn1. inv Hn0. inv Hn1.
        exists f2, e2, c2, cd', en'. repeat (split; [ first [ reflexivity | assumption ] |]). right. auto. }
    destruct Hfields as (cdv2 & env2 & cc & x & y & Hn0' & Hn1' & Hcdv & Henv & Hcase).
    edestruct (ap_val_fun cenv cenv' clo_tag c2 t3 (S j)) with (j := j) (vs1 := env1 :: avs1) (vs2 := env2 :: avs2)
      as (rhoc2 & B2c & g2c & xs2 & eb2 & rhoc2' & Heq & Hfd2 & Hs2 & Hbody);
      [ exact Hcdv | exact Hfd | exact Hs
        | constructor; [ eapply ap_val_monotonic; [ exact Henv | lia ] | exact Hall ] | lia |].
    subst cdv2.
    assert (Hx : ~ List.In x (f0 :: args0) /\ ~ List.In y (f0 :: args0) /\ x <> y).
    { destruct Hcase as [(_ & _ & -> & ->) | (_ & _ & -> & ->)]; auto. }
    destruct Hx as (Hxa & Hya & Hxy).
    assert (Hbranch : exists m, find_tag_nth [(clo_tag, callk_shape clo_tag t f0 cd en args0);
                                         (c2, callk_shape c2 t f0 cd' en' args0)]
                                        t2 (callk_shape cc t f0 x y args0) m).
    { destruct Hcase as [(-> & -> & -> & ->) | (-> & -> & -> & ->)].
      - eexists. constructor.
      - eexists. apply find_tag_lt; [ constructor | exact Hneq ]. }
    destruct Hbranch as [m Hbranch].
    assert (Hcc2 : cc = t2) by (destruct Hcase as [(-> & -> & _) | (-> & -> & _)]; reflexivity).
    subst cc.
    change 4 with (0 + 1 + 1 + 1 + 1). unfold apply1_body.
    eapply a_tgt_case; [ exact Hf0 | | exact Hbranch |].
    { apply case_clo. destruct Hcase as [(-> & _) | (-> & _)]; auto. }
    unfold callk_shape.
    eapply a_tgt_proj; [ exact Hf0 | exact Hn0' |].
    eapply a_tgt_proj; [ | exact Hn1' |].
    { rewrite M.gso; [ exact Hf0 |]. intros ->. apply Hxa. now left. }
    eapply a_tgt_app; [ | | exact Hfd2 | exact Hs2 |].
    - rewrite M.gso by exact Hxy. now rewrite M.gss.
    - simpl. rewrite M.gss.
      rewrite get_list_set_neq by (intros Hc; apply Hya; now right).
      rewrite get_list_set_neq by (intros Hc; apply Hxa; now right).
      now rewrite Hargs.
    - apply ap_exp_a_0. exact Hbody.
  Qed.

  (* The helper [h] for calls with tag [t] and [n] arguments *)
  Definition helper1 (rho2 : env) (h : var) (t : fun_tag) (n : nat) : Prop :=
    exists rho0 B f0 args0 cd en cd' en',
      M.get h rho2 = Some (Vfun rho0 B h) /\
      find_def h B = Some (t, f0 :: args0, apply1_body t f0 args0 cd en cd' en') /\
      length args0 = n /\ NoDup (f0 :: args0) /\
      ~ List.In cd (f0 :: args0) /\ ~ List.In en (f0 :: args0) /\ cd <> en /\
      ~ List.In cd' (f0 :: args0) /\ ~ List.In en' (f0 :: args0) /\ cd' <> en'.

  Lemma params_env (rho : env) f0 args0 vf avs :
    NoDup (f0 :: args0) -> length args0 = length avs ->
    exists rhoh, set_lists (f0 :: args0) (vf :: avs) rho = Some rhoh /\
            M.get f0 rhoh = Some vf /\ get_list args0 rhoh = Some avs.
  Proof.
    intros Hnd Hlen.
    destruct (set_lists_length3 rho (f0 :: args0) (vf :: avs)) as [rhoh Hs]; [ simpl; lia |].
    exists rhoh. split; [ exact Hs |].
    assert (Hg := get_list_set_lists _ _ _ _ Hnd Hs). simpl in Hg.
    destruct (M.get f0 rhoh) as [v |]; [| discriminate ].
    destruct (get_list args0 rhoh) as [l |]; [| discriminate ]. inv Hg. auto.
  Qed.

  Lemma clo_val_shape k vs1 v2 :
    ap_val k (Vconstr clo_tag vs1) v2 ->
    exists t2 vs2, v2 = Vconstr t2 vs2 /\ (t2 = clo_tag \/ t2 = c2).
  Proof.
    intros H. rewrite ap_val_eq in H. destruct v2 as [t2 vs2 | | |]; try contradiction.
    exists t2, vs2. split; [ reflexivity |]. destruct H as [[<- _] | (_ & -> & _)]; auto.
  Qed.

  Lemma apply1_body_oot t f0 args0 cd en cd' en' rhoh t2 vs2 :
    M.get f0 rhoh = Some (Vconstr t2 vs2) -> (t2 = clo_tag \/ t2 = c2) ->
    tgt_oot 1 rhoh (apply1_body t f0 args0 cd en cd' en').
  Proof.
    intros Hf Ht. change 1 with (0 + 1). unfold apply1_body. destruct Ht as [-> | ->].
    - eapply oot_case; [ exact Hf | apply case_clo; now left | constructor | apply tgt_oot_0 ].
    - eapply oot_case; [ exact Hf | apply case_clo; now right
                         | apply find_tag_lt; [ constructor | exact Hneq ] | apply tgt_oot_0 ].
  Qed.

  (** ** Calls of closures *)

  Lemma site_letapp k rho1 rho2 cd en f y t args K1 K2 h :
    helper1 rho2 h t (length args) ->
    cd <> en -> f <> cd -> ~ List.In cd args -> ~ List.In en args ->
    ap_var_env k rho1 rho2 f f ->
    Forall2 (ap_var_env k rho1 rho2) args args ->
    (exists avs1, get_list args rho1 = Some avs1) ->
    (forall m cdv1 env1 r1 r2, m < k -> ap_val m r1 r2 ->
        ap_exp m (K1, M.set y r1 (M.set en env1 (M.set cd cdv1 rho1))) (K2, M.set y r2 rho2)) ->
    ap_exp k (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eletapp y cd t (en :: args) K1)), rho1)
           (Eletapp y h t (f :: args) K2, rho2).
  Proof.
    intros (rho0 & B & f0 & args0 & cd0 & en0 & cd0' & en0' & Hh & Hfdh & Hlen & Hnd
            & Hc1 & Hc2 & Hc3 & Hc4 & Hc5 & Hc6) Hce Hfcd Hcda Hena Hf Hargs [avs1 Havs1] HK.
    apply ap_exp_a_0. apply a_src_proj; [ apply tgt_oot_0 |]. intros vs1 cdv1 Hgf Hn0 Hlt.
    destruct (Hf _ Hgf) as (vf2 & Hgf2 & Hvf).
    edestruct (ap_var_env_get_list cenv cenv' clo_tag c2 t3) as (avs2 & Havs2 & Hall);
      [ exact Hargs | exact Havs1 |].
    assert (Hlen2 : length args0 = length avs2).
    { rewrite Hlen. eapply get_list_length_eq. exact Havs2. }
    destruct (params_env (def_funs B B rho0 rho0) f0 args0 vf2 avs2 Hnd Hlen2) as (rhoh & Hsh & Hf0h & Hargsh).
    destruct (clo_val_shape _ _ _ Hvf) as (t2 & vs2 & -> & Ht2).
    assert (Hgl2 : get_list (f :: args) rho2 = Some (Vconstr t2 vs2 :: avs2)).
    { simpl. now rewrite Hgf2, Havs2. }
    apply a_src_proj.
    { change 1 with (0 + 1).
      eapply oot_letapp; [ exact Hh | exact Hgl2 | exact Hfdh | exact Hsh | apply tgt_oot_0 ]. }
    intros vs1' env1 Hgf' Hn1 Hlt'.
    rewrite M.gso in Hgf' by exact Hfcd. rewrite Hgf in Hgf'. inv Hgf'.
    eapply a_letapp.
    - change 2 with (1 + 1). eapply oot_letapp; [ exact Hh | exact Hgl2 | exact Hfdh | exact Hsh |].
      eapply apply1_body_oot; [ exact Hf0h | exact Ht2 ].
    - intros rhoc1 Bc g1 vs1c xs1 eb1 rhoc1' Hg Hl Hfd Hs Hlt2.
      rewrite M.gso in Hg by exact Hce. rewrite M.gss in Hg. inv Hg.
      simpl in Hl. rewrite M.gss in Hl.
      rewrite get_list_set_neq in Hl by exact Hena. rewrite get_list_set_neq in Hl by exact Hcda.
      rewrite Havs1 in Hl. inv Hl.
      exists rho0, B, h, (Vconstr t2 vs2 :: avs2), (f0 :: args0),
        (apply1_body t f0 args0 cd0 en0 cd0' en0'), rhoh.
      split; [ exact Hh |]. split; [ exact Hgl2 |]. split; [ exact Hfdh |]. split; [ exact Hsh |].
      eapply ap_exp_a_weaken with (n := 4); [| lia ].
      eapply apply1_callee;
        [ exact Hc1 | exact Hc2 | exact Hc3 | exact Hc4 | exact Hc5 | exact Hc6 | exact Hf0h | exact Hargsh
          | | exact Hn0 | exact Hn1 | exact Hfd | exact Hs | ].
      + eapply ap_val_monotonic; [ exact Hvf | lia ].
      + eapply ap_val_Forall2_mono; [ exact Hall | lia ].
    - intros m r1 r2 Hm Hr. eapply HK; [ lia | exact Hr ].
  Qed.

  Lemma site_app k rho1 rho2 cd en f t args h :
    helper1 rho2 h t (length args) ->
    cd <> en -> f <> cd -> ~ List.In cd args -> ~ List.In en args ->
    ap_var_env k rho1 rho2 f f ->
    Forall2 (ap_var_env k rho1 rho2) args args ->
    (exists avs1, get_list args rho1 = Some avs1) ->
    ap_exp k (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eapp cd t (en :: args))), rho1)
           (Eapp h t (f :: args), rho2).
  Proof.
    intros (rho0 & B & f0 & args0 & cd0 & en0 & cd0' & en0' & Hh & Hfdh & Hlen & Hnd
            & Hc1 & Hc2 & Hc3 & Hc4 & Hc5 & Hc6) Hce Hfcd Hcda Hena Hf Hargs [avs1 Havs1].
    apply ap_exp_a_0. apply a_src_proj; [ apply tgt_oot_0 |]. intros vs1 cdv1 Hgf Hn0 Hlt.
    destruct (Hf _ Hgf) as (vf2 & Hgf2 & Hvf).
    edestruct (ap_var_env_get_list cenv cenv' clo_tag c2 t3) as (avs2 & Havs2 & Hall);
      [ exact Hargs | exact Havs1 |].
    assert (Hlen2 : length args0 = length avs2).
    { rewrite Hlen. eapply get_list_length_eq. exact Havs2. }
    destruct (params_env (def_funs B B rho0 rho0) f0 args0 vf2 avs2 Hnd Hlen2) as (rhoh & Hsh & Hf0h & Hargsh).
    destruct (clo_val_shape _ _ _ Hvf) as (t2 & vs2 & -> & Ht2).
    assert (Hgl2 : get_list (f :: args) rho2 = Some (Vconstr t2 vs2 :: avs2)).
    { simpl. now rewrite Hgf2, Havs2. }
    apply a_src_proj.
    { change 1 with (0 + 1).
      eapply oot_app; [ exact Hh | exact Hgl2 | exact Hfdh | exact Hsh | apply tgt_oot_0 ]. }
    intros vs1' env1 Hgf' Hn1 Hlt'.
    rewrite M.gso in Hgf' by exact Hfcd. rewrite Hgf in Hgf'. inv Hgf'.
    apply a_src_app.
    - change 2 with (1 + 1). eapply oot_app; [ exact Hh | exact Hgl2 | exact Hfdh | exact Hsh |].
      eapply apply1_body_oot; [ exact Hf0h | exact Ht2 ].
    - intros rhoc1 Bc g1 vs1c xs1 eb1 rhoc1' Hg Hl Hfd Hs Hlt2.
      rewrite M.gso in Hg by exact Hce. rewrite M.gss in Hg. inv Hg.
      simpl in Hl. rewrite M.gss in Hl.
      rewrite get_list_set_neq in Hl by exact Hena. rewrite get_list_set_neq in Hl by exact Hcda.
      rewrite Havs1 in Hl. inv Hl.
      eapply ap_exp_a_weaken with (n := 4 + 1); [| lia ].
      eapply a_tgt_app; [ exact Hh | exact Hgl2 | exact Hfdh | exact Hsh |].
      eapply apply1_callee;
        [ exact Hc1 | exact Hc2 | exact Hc3 | exact Hc4 | exact Hc5 | exact Hc6 | exact Hf0h | exact Hargsh
          | | exact Hn0 | exact Hn1 | exact Hfd | exact Hs | ].
      + eapply ap_val_monotonic; [ exact Hvf | lia ].
      + eapply ap_val_Forall2_mono; [ exact Hall | lia ].
  Qed.

  (** ** Other reads of a closure *)

  Definition selector (rho2 : env) (s : var) (N : N) : Prop :=
    exists rho0 B f0 x x',
      M.get s rho2 = Some (Vfun rho0 B s) /\
      find_def s B = Some (ts, [f0], Ecase f0 [(clo_tag, Eproj x clo_tag N f0 (Ehalt x));
                                               (c2, Eproj x' c2 N f0 (Ehalt x'))]).

  Lemma site_sel k rho1 rho2 x f N s K1 K2 :
    selector rho2 s N -> (N = 0%N \/ N = 1%N) ->
    ap_var_env k rho1 rho2 f f ->
    (forall m v1 v2, m < k -> ap_val m v1 v2 -> ap_exp m (K1, M.set x v1 rho1) (K2, M.set x v2 rho2)) ->
    ap_exp k (Eproj x clo_tag N f K1, rho1) (Eletapp x s ts [f] K2, rho2).
  Proof.
    intros (rho0 & B & f0 & x0 & x0' & Hs & Hfds) HN Hf HK.
    apply ap_exp_a_0. apply a_src_proj; [ apply tgt_oot_0 |]. intros vs1 v1 Hgf Hn Hlt.
    destruct (Hf _ Hgf) as (vf2 & Hgf2 & Hvf).
    assert (Hfield : exists t2 vs2 v2, vf2 = Vconstr t2 vs2 /\ (t2 = clo_tag \/ t2 = c2) /\
                                  nthN vs2 N = Some v2 /\ ap_val k v1 v2).
    { rewrite ap_val_eq in Hvf. destruct vf2 as [t2 vs2 | | |]; try contradiction.
      destruct Hvf as [[<- Hvs] | (_ & -> & f1 & e1 & f2 & e2 & g2 & -> & -> & _ & Hvf1 & Hve & _)].
      - destruct (Forall2_nthN _ _ _ _ _ Hvs Hn) as (v2 & Hn2 & Hv). exists clo_tag, vs2, v2. auto.
      - destruct HN as [-> | ->]; simpl in Hn; inv Hn.
        + exists c2, [f2; e2; g2], f2. repeat split; auto.
        + exists c2, [f2; e2; g2], e2. repeat split; auto. }
    destruct Hfield as (t2 & vs2 & v2 & -> & Ht2 & Hn2 & Hv).
    set (rhoh := M.set f0 (Vconstr t2 vs2) (def_funs B B rho0 rho0)).
    assert (Hf0 : M.get f0 rhoh = Some (Vconstr t2 vs2)) by (unfold rhoh; now rewrite M.gss).
    assert (Hrun : exists tr, bsf2 rhoh (Ecase f0 [(clo_tag, Eproj x0 clo_tag N f0 (Ehalt x0));
                                              (c2, Eproj x0' c2 N f0 (Ehalt x0'))]) 3 (Res v2) tr).
    { destruct Ht2 as [-> | ->].
      - edestruct (bsf_halt cenv' (M.set x0 v2 rhoh) x0 v2) as [tr1 Htr1]; [ now rewrite M.gss |].
        edestruct (run_proj cenv') as [tr2 Htr2]; [ exact Hf0 | exact Hn2 | exact Htr1 |].
        edestruct (run_case cenv') as [tr3 Htr3];
          [ exact Hf0 | apply case_clo; now left | constructor | exact Htr2 |].
        exists tr3. exact Htr3.
      - edestruct (bsf_halt cenv' (M.set x0' v2 rhoh) x0' v2) as [tr1 Htr1]; [ now rewrite M.gss |].
        edestruct (run_proj cenv') as [tr2 Htr2]; [ exact Hf0 | exact Hn2 | exact Htr1 |].
        edestruct (run_case cenv') as [tr3 Htr3];
          [ exact Hf0 | apply case_clo; now right | apply find_tag_lt; [ constructor | exact Hneq ]
            | exact Htr2 |].
        exists tr3. exact Htr3. }
    destruct Hrun as [tr Hrun].
    eapply ap_exp_a_weaken with (n := 0 + 3 + 1); [| lia ].
    eapply a_tgt_letapp; [ exact Hs | simpl; now rewrite Hgf2 | exact Hfds | reflexivity | exact Hrun |].
    apply ap_exp_a_0. apply HK; [ lia | eapply ap_val_monotonic; [ exact Hv | lia ] ].
  Qed.

  (** ** The second entry *)

  Notation second_entry := (apply_rel.second_entry cenv cenv' clo_tag c2 t3).
  Notation two_calls := (apply_rel.two_calls clo_tag).
  Notation one_call := (apply_rel.one_call t3).

  (* The two calls of the source, after the first one returned *)
  Definition tc_rest (tb : fun_tag) : exp :=
    Eproj vC clo_tag 0%N vY (Eproj vN clo_tag 1%N vY (Eapp vC tb [vN; vB])).

  Lemma two_calls_call1 ta tb rhoc1 Bc g1 e1v a1v b1v xs1 eb1 rhoc1' c1 y1 tr1 c r tr :
    find_def g1 Bc = Some (ta, xs1, eb1) ->
    set_lists xs1 [e1v; a1v] (def_funs Bc Bc rhoc1 rhoc1) = Some rhoc1' ->
    bsf1 rhoc1' eb1 c1 (Res y1) tr1 ->
    bsf1 (M.set vY y1 (call_env (Vfun rhoc1 Bc g1) e1v a1v b1v)) (tc_rest tb) c r tr ->
    exists tr', bsf1 (call_env (Vfun rhoc1 Bc g1) e1v a1v b1v) (two_calls ta tb) (c1 + c + 1) r tr'.
  Proof.
    intros Hfd Hs Hb1 Hb2. unfold apply_rel.two_calls.
    eapply (run_letapp cenv); [ reflexivity | reflexivity | exact Hfd | exact Hs | exact Hb1 | exact Hb2 ].
  Qed.

  Lemma two_calls_call1_oot ta tb rhoc1 Bc g1 e1v a1v b1v xs1 eb1 rhoc1' c tr :
    find_def g1 Bc = Some (ta, xs1, eb1) ->
    set_lists xs1 [e1v; a1v] (def_funs Bc Bc rhoc1 rhoc1) = Some rhoc1' ->
    bsf1 rhoc1' eb1 c OOT tr ->
    exists tr', bsf1 (call_env (Vfun rhoc1 Bc g1) e1v a1v b1v) (two_calls ta tb) (c + 1) OOT tr'.
  Proof.
    intros Hfd Hs Hb. unfold apply_rel.two_calls.
    eapply (run_letapp_oot cenv); [ reflexivity | reflexivity | exact Hfd | exact Hs | exact Hb ].
  Qed.

  (* The second call *)
  Lemma tc_rest_call2 tb f1v e1v a1v b1v ys1 rhoch Bh gh henv1 xs_h eb_h rhoch' c r tr :
    nthN ys1 0%N = Some (Vfun rhoch Bh gh) -> nthN ys1 1%N = Some henv1 ->
    find_def gh Bh = Some (tb, xs_h, eb_h) ->
    set_lists xs_h [henv1; b1v] (def_funs Bh Bh rhoch rhoch) = Some rhoch' ->
    bsf1 rhoch' eb_h c r tr ->
    exists tr', bsf1 (M.set vY (Vconstr clo_tag ys1) (call_env f1v e1v a1v b1v)) (tc_rest tb)
                     (c + 1 + 1 + 1) r tr'.
  Proof.
    intros Hn0 Hn1 Hfd Hs Hb. unfold tc_rest.
    set (E := M.set vY (Vconstr clo_tag ys1) (call_env f1v e1v a1v b1v)).
    set (E1 := M.set vC (Vfun rhoch Bh gh) E). set (E2 := M.set vN henv1 E1).
    assert (H1 : exists tr1, bsf1 E2 (Eapp vC tb [vN; vB]) (c + 1) r tr1).
    { eapply (run_app cenv); [ reflexivity | reflexivity | exact Hfd | exact Hs | exact Hb ]. }
    destruct H1 as [tr1 H1].
    assert (H2 : exists tr2, bsf1 E1 (Eproj vN clo_tag 1%N vY (Eapp vC tb [vN; vB])) (c + 1 + 1) r tr2).
    { eapply (run_proj cenv); [ reflexivity | exact Hn1 | exact H1 ]. }
    destruct H2 as [tr2 H2].
    eapply (run_proj cenv); [ reflexivity | exact Hn0 | exact H2 ].
  Qed.

  (* How far the source got after the first call returned [y1] *)
  Definition tc_stage (y1 : val) (i : nat) : Prop :=
    i = 0 \/
    (exists ys1 v0, y1 = Vconstr clo_tag ys1 /\ nthN ys1 0%N = Some v0 /\
               (i = 1 \/ (exists v1, nthN ys1 1%N = Some v1 /\ i = 2))).

  Lemma tc_rest_oot tb f1v e1v a1v b1v y1 i :
    tc_stage y1 i ->
    exists tr, bsf1 (M.set vY y1 (call_env f1v e1v a1v b1v)) (tc_rest tb) i OOT tr.
  Proof.
    intros [-> | (ys1 & v0 & -> & Hn0 & Hi)]; [ apply (bsf_oot0 cenv) |].
    unfold tc_rest.
    set (E := M.set vY (Vconstr clo_tag ys1) (call_env f1v e1v a1v b1v)).
    destruct Hi as [-> | (v1 & Hn1 & ->)].
    - destruct (bsf_oot0 cenv (M.set vC v0 E) (Eproj vN clo_tag 1%N vY (Eapp vC tb [vN; vB]))) as [tr Htr].
      eapply (run_proj cenv) with (c := 0); [ reflexivity | exact Hn0 | exact Htr ].
    - destruct (bsf_oot0 cenv (M.set vN v1 (M.set vC v0 E)) (Eapp vC tb [vN; vB])) as [tr Htr].
      assert (H2 : exists tr2, bsf1 (M.set vC v0 E) (Eproj vN clo_tag 1%N vY (Eapp vC tb [vN; vB]))
                                    (0 + 1) OOT tr2).
      { eapply (run_proj cenv); [ reflexivity | exact Hn1 | exact Htr ]. }
      destruct H2 as [tr2 H2].
      eapply (run_proj cenv) with (c := 0 + 1); [ reflexivity | exact Hn0 | exact H2 ].
  Qed.

  (* A run of the two calls gives a run of the second entry *)
  Lemma fast_run k f1v e1v g2v e2v ta tb j' a1v a2v b1v b2v n r tr :
    second_entry k f1v e1v g2v e2v -> j' < k -> ap_val j' a1v a2v -> ap_val j' b1v b2v ->
    bsf1 (call_env f1v e1v a1v b1v) (two_calls ta tb) (n + 1) r tr -> n + 1 <= j' ->
    exists rhocg Bg gg xsg ebg rhog' r2 c2' tr2,
      g2v = Vfun rhocg Bg gg /\ find_def gg Bg = Some (t3, xsg, ebg) /\
      set_lists xsg [e2v; a2v; b2v] (def_funs Bg Bg rhocg rhocg) = Some rhog' /\
      bsf2 rhog' ebg c2' r2 tr2 /\ n <= c2' /\ ap_res ap_val (j' - (n + 1)) r r2.
  Proof.
    intros Hse Hlt Ha Hb Hrun Hle.
    destruct (Hse j' ta tb a1v a2v b1v b2v Hlt Ha Hb r (n + 1) tr Hle Hrun)
      as (r2 & c'' & tr'' & Hrun2 & Hf & Hres).
    destruct (bsf_inv cenv' _ _ _ _ _ Hrun2) as [[Hlt0 _] | (cin0 & cout0 & -> & Hbs)]; [ lia |].
    destruct (bs_app cenv' _ _ _ _ _ _ _ Hbs)
      as (rhocg & Bg & gg & vs & xsg & ebg & rhog' & Hg & Hl & Hfd & Hs & Hbody).
    change (Some g2v = Some (Vfun rhocg Bg gg)) in Hg. inv Hg.
    change (Some [e2v; a2v; b2v] = Some vs) in Hl. inv Hl.
    do 9 eexists. split; [ reflexivity |]. split; [ exact Hfd |]. split; [ exact Hs |].
    split; [ exact Hbody |]. split; [ lia | exact Hres ].
  Qed.

  (* The body of the second entry is ahead of the code of the second call *)
  Lemma fast_callee k f1v e1v g2v e2v ta tb j' a1v a2v b1v b2v
        rhoc1 Bc g1 xs1 eb1 rhoc1' c1 ys1 tr1 rhoch Bh gh henv1 xs_h eb_h rhoch' j :
    second_entry k f1v e1v g2v e2v ->
    f1v = Vfun rhoc1 Bc g1 -> find_def g1 Bc = Some (ta, xs1, eb1) ->
    set_lists xs1 [e1v; a1v] (def_funs Bc Bc rhoc1 rhoc1) = Some rhoc1' ->
    bsf1 rhoc1' eb1 c1 (Res (Vconstr clo_tag ys1)) tr1 ->
    nthN ys1 0%N = Some (Vfun rhoch Bh gh) -> nthN ys1 1%N = Some henv1 ->
    find_def gh Bh = Some (tb, xs_h, eb_h) ->
    set_lists xs_h [henv1; b1v] (def_funs Bh Bh rhoch rhoch) = Some rhoch' ->
    j' < k -> ap_val j' a1v a2v -> ap_val j' b1v b2v -> j + c1 + 4 <= j' ->
    exists rhocg Bg gg xsg ebg rhog',
      g2v = Vfun rhocg Bg gg /\ find_def gg Bg = Some (t3, xsg, ebg) /\
      set_lists xsg [e2v; a2v; b2v] (def_funs Bg Bg rhocg rhocg) = Some rhog' /\
      ap_exp_a (c1 + 3) j (eb_h, rhoch') (ebg, rhog').
  Proof.
    intros Hse -> Hfd1 Hs1 Hb1 Hn0 Hn1 Hfdh Hsh Hlt Ha Hb Hle.
    (* the run of the two calls for a run of the second callee *)
    assert (Htc : forall c r tr, bsf1 rhoch' eb_h c r tr ->
                            exists tr', bsf1 (call_env (Vfun rhoc1 Bc g1) e1v a1v b1v) (two_calls ta tb)
                                             (c1 + c + 3 + 1) r tr').
    { intros c r tr Hrun.
      destruct (tc_rest_call2 tb (Vfun rhoc1 Bc g1) e1v a1v b1v _ _ _ _ _ _ _ _ _ _ _ Hn0 Hn1 Hfdh Hsh Hrun)
        as [tr2 Htr2].
      destruct (two_calls_call1 ta tb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfd1 Hs1 Hb1 Htr2) as [tr3 Htr3].
      exists tr3. replace (c1 + c + 3 + 1) with (c1 + (c + 1 + 1 + 1) + 1) by lia. exact Htr3. }
    (* the function *)
    destruct (bsf_oot0 cenv rhoch' eb_h) as [tr0 Htr0].
    destruct (Htc 0 OOT tr0 Htr0) as [tr0' Htr0'].
    destruct (fast_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hse Hlt Ha Hb Htr0' ltac:(lia))
      as (rhocg & Bg & gg & xsg & ebg & rhog' & r2 & c2' & tr2 & -> & Hfdg & Hsg & _).
    exists rhocg, Bg, gg, xsg, ebg, rhog'. split; [ reflexivity |]. split; [ exact Hfdg |].
    split; [ exact Hsg |].
    intros r cin cout Hcin Hrun.
    destruct (Htc cin r cout Hrun) as [tr' Htr'].
    destruct (fast_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hse Hlt Ha Hb Htr' ltac:(lia))
      as (rhocg' & Bg' & gg' & xsg' & ebg' & rhog'' & r2' & c2'' & tr2' & Heq & Hfdg' & Hsg' & Hrun2 & Hf & Hres).
    inv Heq. rewrite Hfdg in Hfdg'. inv Hfdg'. rewrite Hsg in Hsg'. inv Hsg'.
    exists r2', c2'', tr2'. split; [ exact Hrun2 |]. split; [ lia |].
    eapply ap_res_monotonic; [ exact Hres | lia ].
  Qed.

  (** ** The helper of two calls *)

  Definition apply2_body (ta tb : fun_tag) (f a b cd en y cd2 en2 h1 : var) : exp :=
    Ecase f [(clo_tag, Eproj cd clo_tag 0%N f
                             (Eproj en clo_tag 1%N f (Eletapp y cd ta [en; a] (Eapp h1 tb [y; b]))));
             (c2, Eproj cd2 c2 2%N f (Eproj en2 c2 1%N f (Eapp cd2 t3 [en2; a; b])))].

  Lemma NoDup_neq {A} (l : list A) i j x y :
    NoDup l -> nth_error l i = Some x -> nth_error l j = Some y -> i <> j -> x <> y.
  Proof.
    intros Hnd Hi Hj Hij ->. apply Hij. rewrite NoDup_nth_error in Hnd.
    apply Hnd; [ apply nth_error_Some; congruence | congruence ].
  Qed.

  (* Different variables. Kept folded so that [lia] does not split on it. *)
  Definition dif (x y : var) : Prop := x <> y.

  Lemma dif_gso {A} x y (v : A) rho : dif x y -> M.get x (M.set y v rho) = M.get x rho.
  Proof. intros H. now apply M.gso. Qed.

  (* The elements [i] and [j] of a list without duplicates are different *)
  Ltac nd H i j :=
    unfold dif; eapply (NoDup_neq _ i j); [ exact H | reflexivity | reflexivity | discriminate ].

  (* The first call of the source runs out of fuel *)
  Lemma apply2_oot_call1 K ta tb f0 a0 b0 cd en y cd2 en2 h1 (rho_a : env) vs1 vf2 a1v a2v b1v b2v
        rhoc1 Bc g1 env1 xs1 eb1 rhoc1' c tr :
    NoDup [f0; a0; b0; cd; en; y] -> NoDup [f0; a0; b0; cd2; en2] ->
    M.get f0 rho_a = Some vf2 -> M.get a0 rho_a = Some a2v -> M.get b0 rho_a = Some b2v ->
    ap_val K (Vconstr clo_tag vs1) vf2 -> ap_val K a1v a2v -> ap_val K b1v b2v ->
    nthN vs1 0%N = Some (Vfun rhoc1 Bc g1) -> nthN vs1 1%N = Some env1 ->
    find_def g1 Bc = Some (ta, xs1, eb1) ->
    set_lists xs1 [env1; a1v] (def_funs Bc Bc rhoc1 rhoc1) = Some rhoc1' ->
    bsf1 rhoc1' eb1 c OOT tr -> c + 2 <= K ->
    tgt_oot (c + 2) rho_a (apply2_body ta tb f0 a0 b0 cd en y cd2 en2 h1).
  Proof.
    intros Hnd1 Hnd2 Hf0 Ha0 Hb0 Hv Ha Hb Hn0 Hn1 Hfd Hs Hrun HK.
    assert (Na1 : dif a0 cd) by nd Hnd1 1 3. assert (Na2 : dif a0 en) by nd Hnd1 1 4.
    assert (Na3 : dif f0 cd) by nd Hnd1 0 3. assert (Na4 : dif cd en) by nd Hnd1 3 4.
    assert (Nb1 : dif a0 cd2) by nd Hnd2 1 3. assert (Nb2 : dif a0 en2) by nd Hnd2 1 4.
    assert (Nb3 : dif b0 cd2) by nd Hnd2 2 3. assert (Nb4 : dif b0 en2) by nd Hnd2 2 4.
    assert (Nb5 : dif f0 cd2) by nd Hnd2 0 3. assert (Nb6 : dif cd2 en2) by nd Hnd2 3 4.
    rewrite ap_val_eq in Hv. destruct vf2 as [t2 vs2 | | |]; try contradiction.
    destruct Hv as [[<- Hvs] | (_ & -> & f1 & e1 & f2 & e2 & g2 & -> & -> & _ & Hvf & Hve & Hse)].
    - (* a closure without a second entry *)
      destruct (Forall2_nthN _ _ _ _ _ Hvs Hn0) as (cdv2 & Hn0' & Hcdv).
      destruct (Forall2_nthN _ _ _ _ _ Hvs Hn1) as (env2 & Hn1' & Henv).
      edestruct (ap_val_fun cenv cenv' clo_tag c2 t3 K) with (j := K - 1) (vs1 := [env1; a1v]) (vs2 := [env2; a2v])
        as (rhoc2 & B2c & g2c & xs2 & eb2 & rhoc2' & Heq & Hfd2 & Hs2 & Hbody);
        [ exact Hcdv | exact Hfd | exact Hs
          | constructor; [ eapply ap_val_monotonic; [ exact Henv | lia ]
                         | constructor; [ eapply ap_val_monotonic; [ exact Ha | lia ] | constructor ] ]
          | lia |].
      subst cdv2.
      destruct (Hbody OOT c tr ltac:(lia) Hrun) as (r2 & c' & tr' & Hrun2 & Hc' & Hres).
      destruct r2 as [| ?]; [| destruct Hres ].
      eapply tgt_oot_weaken with (n := c' + 1 + 1 + 1 + 1); [| lia ]. unfold apply2_body.
      eapply oot_case; [ exact Hf0 | apply case_clo; now left | constructor |].
      eapply oot_proj; [ exact Hf0 | exact Hn0' |].
      eapply oot_proj; [ rewrite dif_gso by exact Na3; exact Hf0 | exact Hn1' |].
      eapply oot_letapp; [ | | exact Hfd2 | exact Hs2 | exists c', tr'; split; [ lia | exact Hrun2 ] ].
      + rewrite dif_gso by exact Na4. now rewrite M.gss.
      + simpl. rewrite M.gss. rewrite !dif_gso by assumption. now rewrite Ha0.
    - (* a closure with a second entry *)
      simpl in Hn0, Hn1. inv Hn0. inv Hn1.
      destruct (two_calls_call1_oot ta tb _ _ _ _ a1v b1v _ _ _ _ _ Hfd Hs Hrun) as [tr' Htr'].
      edestruct (fast_run K) with (j' := K - 1)
        as (rhocg & Bg & gg & xsg & ebg & rhog' & r2 & c2' & tr2 & Heq & Hfdg & Hsg & Hrun2 & Hc2 & Hres);
        [ exact Hse | lia | eapply ap_val_monotonic; [ exact Ha | lia ]
          | eapply ap_val_monotonic; [ exact Hb | lia ] | exact Htr' | lia |].
      subst g2. destruct r2 as [| ?]; [| destruct Hres ].
      eapply tgt_oot_weaken with (n := c2' + 1 + 1 + 1 + 1); [| lia ]. unfold apply2_body.
      eapply oot_case; [ exact Hf0 | apply case_clo; now right
                         | apply find_tag_lt; [ constructor | exact Hneq ] |].
      eapply oot_proj; [ exact Hf0 | reflexivity |].
      eapply oot_proj; [ rewrite dif_gso by exact Nb5; exact Hf0 | reflexivity |].
      eapply oot_app; [ | | exact Hfdg | exact Hsg | exists c2', tr2; split; [ lia | exact Hrun2 ] ].
      + rewrite dif_gso by exact Nb6. now rewrite M.gss.
      + simpl. rewrite M.gss. rewrite !dif_gso by assumption. now rewrite Ha0, Hb0.
  Qed.

  Lemma tc_stage_le y1 i : tc_stage y1 i -> i <= 2.
  Proof. intros [-> | (ys1 & v0 & _ & _ & [-> | (v1 & _ & ->)])]; lia. Qed.

  (* The first call returned and the source runs out of fuel before the second call *)
  Lemma apply2_oot_rest K ta tb f0 a0 b0 cd en y cd2 en2 h1 (rho_a : env) vs1 vf2 a1v a2v b1v b2v
        rhoc1 Bc g1 env1 xs1 eb1 rhoc1' c1 y1 tr1 i :
    NoDup [f0; a0; b0; cd; en; y] -> NoDup [f0; a0; b0; cd2; en2] ->
    M.get f0 rho_a = Some vf2 -> M.get a0 rho_a = Some a2v -> M.get b0 rho_a = Some b2v ->
    ap_val K (Vconstr clo_tag vs1) vf2 -> ap_val K a1v a2v -> ap_val K b1v b2v ->
    nthN vs1 0%N = Some (Vfun rhoc1 Bc g1) -> nthN vs1 1%N = Some env1 ->
    find_def g1 Bc = Some (ta, xs1, eb1) ->
    set_lists xs1 [env1; a1v] (def_funs Bc Bc rhoc1 rhoc1) = Some rhoc1' ->
    bsf1 rhoc1' eb1 c1 (Res y1) tr1 -> tc_stage y1 i -> c1 + i + 2 <= K ->
    tgt_oot (c1 + i + 2) rho_a (apply2_body ta tb f0 a0 b0 cd en y cd2 en2 h1).
  Proof.
    intros Hnd1 Hnd2 Hf0 Ha0 Hb0 Hv Ha Hb Hn0 Hn1 Hfd Hs Hrun Hst HK.
    assert (Hi := tc_stage_le _ _ Hst).
    assert (Na1 : dif a0 cd) by nd Hnd1 1 3. assert (Na2 : dif a0 en) by nd Hnd1 1 4.
    assert (Na3 : dif f0 cd) by nd Hnd1 0 3. assert (Na4 : dif cd en) by nd Hnd1 3 4.
    assert (Nb1 : dif a0 cd2) by nd Hnd2 1 3. assert (Nb2 : dif a0 en2) by nd Hnd2 1 4.
    assert (Nb3 : dif b0 cd2) by nd Hnd2 2 3. assert (Nb4 : dif b0 en2) by nd Hnd2 2 4.
    assert (Nb5 : dif f0 cd2) by nd Hnd2 0 3. assert (Nb6 : dif cd2 en2) by nd Hnd2 3 4.
    rewrite ap_val_eq in Hv. destruct vf2 as [t2 vs2 | | |]; try contradiction.
    destruct Hv as [[<- Hvs] | (_ & -> & f1 & e1 & f2 & e2 & g2 & -> & -> & _ & Hvf & Hve & Hse)].
    - destruct (Forall2_nthN _ _ _ _ _ Hvs Hn0) as (cdv2 & Hn0' & Hcdv).
      destruct (Forall2_nthN _ _ _ _ _ Hvs Hn1) as (env2 & Hn1' & Henv).
      edestruct (ap_val_fun cenv cenv' clo_tag c2 t3 K) with (j := K - 1) (vs1 := [env1; a1v]) (vs2 := [env2; a2v])
        as (rhoc2 & B2c & g2c & xs2 & eb2 & rhoc2' & Heq & Hfd2 & Hs2 & Hbody);
        [ exact Hcdv | exact Hfd | exact Hs
          | constructor; [ eapply ap_val_monotonic; [ exact Henv | lia ]
                         | constructor; [ eapply ap_val_monotonic; [ exact Ha | lia ] | constructor ] ]
          | lia |].
      subst cdv2.
      destruct (Hbody (Res y1) c1 tr1 ltac:(lia) Hrun) as (r2 & c1' & tr1' & Hrun2 & Hc1' & Hres).
      destruct r2 as [| y2]; [ destruct Hres |].
      eapply tgt_oot_weaken with (n := 0 + c1' + 1 + 1 + 1 + 1); [| lia ]. unfold apply2_body.
      eapply oot_case; [ exact Hf0 | apply case_clo; now left | constructor |].
      eapply oot_proj; [ exact Hf0 | exact Hn0' |].
      eapply oot_proj; [ rewrite dif_gso by exact Na3; exact Hf0 | exact Hn1' |].
      eapply oot_letapp_k; [ | | exact Hfd2 | exact Hs2 | exact Hrun2 | apply tgt_oot_0 ].
      + rewrite dif_gso by exact Na4. now rewrite M.gss.
      + simpl. rewrite M.gss. rewrite !dif_gso by assumption. now rewrite Ha0.
    - simpl in Hn0, Hn1. inv Hn0. inv Hn1.
      destruct (tc_rest_oot tb (Vfun rhoc1 Bc g1) env1 a1v b1v y1 i Hst) as [tr0 Htr0].
      destruct (two_calls_call1 ta tb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfd Hs Hrun Htr0) as [tr' Htr'].
      edestruct (fast_run K) with (j' := K - 1) (n := c1 + i)
        as (rhocg & Bg & gg & xsg & ebg & rhog' & r2 & c2' & tr2 & Heq & Hfdg & Hsg & Hrun2 & Hc2 & Hres);
        [ exact Hse | lia | eapply ap_val_monotonic; [ exact Ha | lia ]
          | eapply ap_val_monotonic; [ exact Hb | lia ] | exact Htr' | lia |].
      subst g2. destruct r2 as [| ?]; [| destruct Hres ].
      eapply tgt_oot_weaken with (n := c2' + 1 + 1 + 1 + 1); [| lia ]. unfold apply2_body.
      eapply oot_case; [ exact Hf0 | apply case_clo; now right
                         | apply find_tag_lt; [ constructor | exact Hneq ] |].
      eapply oot_proj; [ exact Hf0 | reflexivity |].
      eapply oot_proj; [ rewrite dif_gso by exact Nb5; exact Hf0 | reflexivity |].
      eapply oot_app; [ | | exact Hfdg | exact Hsg | exists c2', tr2; split; [ lia | exact Hrun2 ] ].
      + rewrite dif_gso by exact Nb6. now rewrite M.gss.
      + simpl. rewrite M.gss. rewrite !dif_gso by assumption. now rewrite Ha0, Hb0.
  Qed.

  (* The body of the helper is ahead of the code of the second call *)
  Lemma apply2_callee K j ta tb f0 a0 b0 cd en y cd2 en2 h1 (rho_a : env) vs1 vf2 a1v a2v b1v b2v
        rhoc1 Bc g1 env1 xs1 eb1 rhoc1' c1 ys1 tr1 rhoch Bh gh henv1 xs_h eb_h rhoch' :
    NoDup [f0; a0; b0; cd; en; y] -> NoDup [f0; a0; b0; cd2; en2] ->
    helper1 rho_a h1 tb 1 -> ~ List.In h1 [cd; en; y] ->
    M.get f0 rho_a = Some vf2 -> M.get a0 rho_a = Some a2v -> M.get b0 rho_a = Some b2v ->
    ap_val K (Vconstr clo_tag vs1) vf2 -> ap_val K a1v a2v -> ap_val K b1v b2v ->
    nthN vs1 0%N = Some (Vfun rhoc1 Bc g1) -> nthN vs1 1%N = Some env1 ->
    find_def g1 Bc = Some (ta, xs1, eb1) ->
    set_lists xs1 [env1; a1v] (def_funs Bc Bc rhoc1 rhoc1) = Some rhoc1' ->
    bsf1 rhoc1' eb1 c1 (Res (Vconstr clo_tag ys1)) tr1 ->
    nthN ys1 0%N = Some (Vfun rhoch Bh gh) -> nthN ys1 1%N = Some henv1 ->
    find_def gh Bh = Some (tb, xs_h, eb_h) ->
    set_lists xs_h [henv1; b1v] (def_funs Bh Bh rhoch rhoch) = Some rhoch' ->
    j + c1 + 6 <= K ->
    ap_exp_a (c1 + 5) j (eb_h, rhoch') (apply2_body ta tb f0 a0 b0 cd en y cd2 en2 h1, rho_a).
  Proof.
    intros Hnd1 Hnd2 Hh1 Hh1n Hf0 Ha0 Hb0 Hv Ha Hb Hn0 Hn1 Hfd Hs Hb1 Hyn0 Hyn1 Hfdh Hsh HK.
    assert (Na1 : dif a0 cd) by nd Hnd1 1 3. assert (Na2 : dif a0 en) by nd Hnd1 1 4.
    assert (Na3 : dif f0 cd) by nd Hnd1 0 3. assert (Na4 : dif cd en) by nd Hnd1 3 4.
    assert (Na5 : dif b0 cd) by nd Hnd1 2 3. assert (Na6 : dif b0 en) by nd Hnd1 2 4.
    assert (Na7 : dif b0 y) by nd Hnd1 2 5.
    assert (Nb1 : dif a0 cd2) by nd Hnd2 1 3. assert (Nb2 : dif a0 en2) by nd Hnd2 1 4.
    assert (Nb3 : dif b0 cd2) by nd Hnd2 2 3. assert (Nb4 : dif b0 en2) by nd Hnd2 2 4.
    assert (Nb5 : dif f0 cd2) by nd Hnd2 0 3. assert (Nb6 : dif cd2 en2) by nd Hnd2 3 4.
    assert (Nh1 : dif h1 cd) by (intros ->; apply Hh1n; now left).
    assert (Nh2 : dif h1 en) by (intros ->; apply Hh1n; right; now left).
    assert (Nh3 : dif h1 y) by (intros ->; apply Hh1n; right; right; now left).
    rewrite ap_val_eq in Hv. destruct vf2 as [t2 vs2 | | |]; try contradiction.
    destruct Hv as [[<- Hvs] | (_ & -> & f1 & e1 & f2 & e2 & g2 & -> & -> & _ & Hvf & Hve & Hse)].
    - (* a closure without a second entry: the two calls, through the helper of one call *)
      destruct (Forall2_nthN _ _ _ _ _ Hvs Hn0) as (cdv2 & Hn0' & Hcdv).
      destruct (Forall2_nthN _ _ _ _ _ Hvs Hn1) as (env2 & Hn1' & Henv).
      edestruct (ap_val_fun cenv cenv' clo_tag c2 t3 K) with (j := K - 1) (vs1 := [env1; a1v]) (vs2 := [env2; a2v])
        as (rhoc2 & B2c & g2c & xs2 & eb2 & rhoc2' & Heq & Hfd2 & Hs2 & Hbody);
        [ exact Hcdv | exact Hfd | exact Hs
          | constructor; [ eapply ap_val_monotonic; [ exact Henv | lia ]
                         | constructor; [ eapply ap_val_monotonic; [ exact Ha | lia ] | constructor ] ]
          | lia |].
      subst cdv2.
      destruct (Hbody (Res (Vconstr clo_tag ys1)) c1 tr1 ltac:(lia) Hb1)
        as (r2 & c1' & tr1' & Hrun2 & Hc1' & Hres).
      destruct r2 as [| y2]; [ destruct Hres |]. simpl in Hres.
      destruct Hh1 as (rho0' & B' & f1p & args1p & cd1 & en1 & cd1' & en1' & Hgh1 & Hfdh1 & Hlen1 & Hnd1'
                       & Hq1 & Hq2 & Hq3 & Hq4 & Hq5 & Hq6).
      assert (Hlen1' : length args1p = length [b2v]) by exact Hlen1.
      destruct (params_env (def_funs B' B' rho0' rho0') f1p args1p y2 [b2v] Hnd1' Hlen1')
        as (rhoh1 & Hsh1 & Hf1p & Hargs1p).
      eapply ap_exp_a_weaken with (n := 4 + 1 + c1' + 1 + 1 + 1 + 1); [| lia ]. unfold apply2_body.
      eapply a_tgt_case; [ exact Hf0 | apply case_clo; now left | constructor |].
      eapply a_tgt_proj; [ exact Hf0 | exact Hn0' |].
      eapply a_tgt_proj; [ rewrite dif_gso by exact Na3; exact Hf0 | exact Hn1' |].
      eapply a_tgt_letapp; [ | | exact Hfd2 | exact Hs2 | exact Hrun2 |].
      { rewrite dif_gso by exact Na4. now rewrite M.gss. }
      { simpl. rewrite M.gss. rewrite !dif_gso by assumption. now rewrite Ha0. }
      eapply a_tgt_app; [ | | exact Hfdh1 | exact Hsh1 |].
      { rewrite !dif_gso by assumption. exact Hgh1. }
      { simpl. rewrite M.gss. rewrite !dif_gso by assumption. now rewrite Hb0. }
      eapply apply1_callee;
        [ exact Hq1 | exact Hq2 | exact Hq3 | exact Hq4 | exact Hq5 | exact Hq6 | exact Hf1p | exact Hargs1p
          | | exact Hyn0 | exact Hyn1 | exact Hfdh | exact Hsh | ].
      + eapply ap_val_monotonic; [ exact Hres | lia ].
      + constructor; [ eapply ap_val_monotonic; [ exact Hb | lia ] | constructor ].
    - (* a closure with a second entry *)
      simpl in Hn0, Hn1. inv Hn0. inv Hn1.
      edestruct (fast_callee K) with (j' := K - 1) (j := j)
        as (rhocg & Bg & gg & xsg & ebg & rhog' & Heq & Hfdg & Hsg & Hjud);
        [ exact Hse | reflexivity | exact Hfd | exact Hs | exact Hb1 | exact Hyn0 | exact Hyn1
          | exact Hfdh | exact Hsh | lia | eapply ap_val_monotonic; [ exact Ha | lia ]
          | eapply ap_val_monotonic; [ exact Hb | lia ] | lia |].
      subst g2.
      eapply ap_exp_a_weaken with (n := c1 + 3 + 1 + 1 + 1 + 1); [| lia ]. unfold apply2_body.
      eapply a_tgt_case; [ exact Hf0 | apply case_clo; now right
                           | apply find_tag_lt; [ constructor | exact Hneq ] |].
      eapply a_tgt_proj; [ exact Hf0 | reflexivity |].
      eapply a_tgt_proj; [ rewrite dif_gso by exact Nb5; exact Hf0 | reflexivity |].
      eapply a_tgt_app; [ | | exact Hfdg | exact Hsg | exact Hjud ].
      + rewrite dif_gso by exact Nb6. now rewrite M.gss.
      + simpl. rewrite M.gss. rewrite !dif_gso by assumption. now rewrite Ha0, Hb0.
  Qed.

  (** ** Two calls merged into one *)

  Definition helper2 (rho2 : env) (h2 : var) (ta tb : fun_tag) : Prop :=
    exists rho0 B f0 a0 b0 cd en y cd2 en2 h1,
      M.get h2 rho2 = Some (Vfun rho0 B h2) /\
      find_def h2 B = Some (t3, [f0; a0; b0], apply2_body ta tb f0 a0 b0 cd en y cd2 en2 h1) /\
      NoDup [f0; a0; b0; cd; en; y] /\ NoDup [f0; a0; b0; cd2; en2] /\
      helper1 (def_funs B B rho0 rho0) h1 tb 1 /\ ~ List.In h1 [f0; a0; b0; cd; en; y].

  Lemma helper2_env rho2 h2 ta tb vf2 a2v b2v :
    helper2 rho2 h2 ta tb ->
    exists rho0 B f0 a0 b0 cd en y cd2 en2 h1 rho_a,
      M.get h2 rho2 = Some (Vfun rho0 B h2) /\
      find_def h2 B = Some (t3, [f0; a0; b0], apply2_body ta tb f0 a0 b0 cd en y cd2 en2 h1) /\
      set_lists [f0; a0; b0] [vf2; a2v; b2v] (def_funs B B rho0 rho0) = Some rho_a /\
      NoDup [f0; a0; b0; cd; en; y] /\ NoDup [f0; a0; b0; cd2; en2] /\
      helper1 rho_a h1 tb 1 /\ ~ List.In h1 [cd; en; y] /\
      M.get f0 rho_a = Some vf2 /\ M.get a0 rho_a = Some a2v /\ M.get b0 rho_a = Some b2v.
  Proof.
    intros (rho0 & B & f0 & a0 & b0 & cd & en & y & cd2 & en2 & h1 & Hg & Hfd & Hnd1 & Hnd2 & Hh1 & Hh1n).
    assert (N1 : dif a0 f0) by nd Hnd1 1 0. assert (N2 : dif b0 f0) by nd Hnd1 2 0.
    assert (N3 : dif b0 a0) by nd Hnd1 2 1.
    assert (M1 : dif h1 f0) by (intros ->; apply Hh1n; now left).
    assert (M2 : dif h1 a0) by (intros ->; apply Hh1n; right; now left).
    assert (M3 : dif h1 b0) by (intros ->; apply Hh1n; right; right; now left).
    exists rho0, B, f0, a0, b0, cd, en, y, cd2, en2, h1,
      (M.set f0 vf2 (M.set a0 a2v (M.set b0 b2v (def_funs B B rho0 rho0)))).
    split; [ exact Hg |]. split; [ exact Hfd |]. split; [ reflexivity |].
    split; [ exact Hnd1 |]. split; [ exact Hnd2 |]. split; [| split; [| split; [| split ] ] ].
    - destruct Hh1 as (rho0' & B' & f1p & args1p & cd1 & en1 & cd1' & en1' & Hgh1 & Hrest).
      exists rho0', B', f1p, args1p, cd1, en1, cd1', en1'. split; [| exact Hrest ].
      rewrite !dif_gso by assumption. exact Hgh1.
    - intros Hc. apply Hh1n. simpl in *. tauto.
    - now rewrite M.gss.
    - rewrite dif_gso by exact N1. now rewrite M.gss.
    - rewrite !dif_gso by assumption. now rewrite M.gss.
  Qed.

  Lemma apply2_body_oot ta tb f0 a0 b0 cd en y cd2 en2 h1 rho_a t2 vs2 :
    M.get f0 rho_a = Some (Vconstr t2 vs2) -> (t2 = clo_tag \/ t2 = c2) ->
    tgt_oot 1 rho_a (apply2_body ta tb f0 a0 b0 cd en y cd2 en2 h1).
  Proof.
    intros Hf Ht. change 1 with (0 + 1). unfold apply2_body. destruct Ht as [-> | ->].
    - eapply oot_case; [ exact Hf | apply case_clo; now left | constructor | apply tgt_oot_0 ].
    - eapply oot_case; [ exact Hf | apply case_clo; now right
                         | apply find_tag_lt; [ constructor | exact Hneq ] | apply tgt_oot_0 ].
  Qed.

  (* The source up to its second call. [Sfin] is the second call, [Tfin] the call of the helper. *)
  Lemma merge_prefix k rho1 rho2 cd en f y ta a cd' en' b tb h2 (Sfin Tfin : exp) :
    helper2 rho2 h2 ta tb ->
    (forall n rho0 B f0 a0 b0 body vf2 a2v b2v rho_a,
        M.get h2 rho2 = Some (Vfun rho0 B h2) -> find_def h2 B = Some (t3, [f0; a0; b0], body) ->
        M.get f rho2 = Some vf2 -> M.get a rho2 = Some a2v -> M.get b rho2 = Some b2v ->
        set_lists [f0; a0; b0] [vf2; a2v; b2v] (def_funs B B rho0 rho0) = Some rho_a ->
        tgt_oot n rho_a body -> tgt_oot (n + 1) rho2 Tfin) ->
    dif cd en -> dif f cd -> dif a cd -> dif a en -> dif y cd' ->
    ap_var_env k rho1 rho2 f f -> ap_var_env k rho1 rho2 a a -> ap_var_env k rho1 rho2 b b ->
    (exists av, M.get a rho1 = Some av) -> (exists bv, M.get b rho1 = Some bv) ->
    (forall rhoc1 Bc g1 env1 a1v b1v c1 ys1 hv1 henv1 j,
        M.get a rho1 = Some a1v -> M.get b rho1 = Some b1v ->
        nthN ys1 0%N = Some hv1 -> nthN ys1 1%N = Some henv1 ->
        j + c1 + 5 <= k ->
        tgt_oot (c1 + 5) rho2 Tfin ->
        (forall rhoch Bh gh xs_h eb_h rhoch' j',
            hv1 = Vfun rhoch Bh gh -> find_def gh Bh = Some (tb, xs_h, eb_h) ->
            set_lists xs_h [henv1; b1v] (def_funs Bh Bh rhoch rhoch) = Some rhoch' ->
            j' + c1 + 6 <= k ->
            exists rho0 B f0 a0 b0 body vf2 a2v b2v rho_a,
              M.get h2 rho2 = Some (Vfun rho0 B h2) /\
              find_def h2 B = Some (t3, [f0; a0; b0], body) /\
              get_list [f; a; b] rho2 = Some [vf2; a2v; b2v] /\
              set_lists [f0; a0; b0] [vf2; a2v; b2v] (def_funs B B rho0 rho0) = Some rho_a /\
              ap_exp_a (c1 + 5) j' (eb_h, rhoch') (body, rho_a)) ->
        ap_exp_a (c1 + 5) j
                 (Sfin, M.set en' henv1 (M.set cd' hv1 (M.set y (Vconstr clo_tag ys1)
                          (M.set en env1 (M.set cd (Vfun rhoc1 Bc g1) rho1)))))
                 (Tfin, rho2)) ->
    ap_exp k (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eletapp y cd ta [en; a]
                (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y Sfin)))), rho1)
           (Tfin, rho2).
  Proof.
    intros Hh2 Henter Dce Dfcd Dacd Daen Dycd' Hf Ha Hb [a1v Ha1] [b1v Hb1] Hfin.
    apply ap_exp_a_0. apply a_src_proj; [ apply tgt_oot_0 |]. intros vs1 cdv1 Hgf Hn0 Hlt.
    destruct (Hf _ Hgf) as (vf2 & Hgf2 & Hvf). destruct (Ha _ Ha1) as (a2v & Ha2 & Hav).
    destruct (Hb _ Hb1) as (b2v & Hb2 & Hbv).
    destruct (helper2_env rho2 h2 ta tb vf2 a2v b2v Hh2)
      as (rho0 & B & f0 & a0 & b0 & cd0 & en0 & y0 & cd2 & en2 & h1 & rho_a & Hgh2 & Hfdh2 & Hsa
          & Hnd1 & Hnd2 & Hh1 & Hh1n & Hf0 & Ha0 & Hb0).
    assert (Hent : forall n, tgt_oot n rho_a (apply2_body ta tb f0 a0 b0 cd0 en0 y0 cd2 en2 h1) ->
                        tgt_oot (n + 1) rho2 Tfin).
    { intros n Hn. eapply Henter; eassumption. }
    destruct (clo_val_shape _ _ _ Hvf) as (t2 & vs2 & Heq2 & Ht2).
    apply a_src_proj.
    { change 1 with (0 + 1). apply Hent. apply tgt_oot_0. }
    intros vs1' env1 Hgf' Hn1 Hlt'. rewrite dif_gso in Hgf' by exact Dfcd. rewrite Hgf in Hgf'. inv Hgf'.
    apply a_src_letapp.
    { change 2 with (1 + 1). apply Hent. eapply apply2_body_oot; [ exact Hf0 | exact Ht2 ]. }
    intros rhoc1 Bc g1 vs1c xs1 eb1 rhoc1' Hg Hl Hfd Hs.
    rewrite dif_gso in Hg by exact Dce. rewrite M.gss in Hg. inv Hg.
    simpl in Hl. rewrite M.gss in Hl. rewrite !dif_gso in Hl by assumption. rewrite Ha1 in Hl. inv Hl.
    split.
    - (* the first call runs out of fuel *)
      intros c tr Hoot Hc. eapply tgt_oot_weaken with (n := (c + 2) + 1); [| lia ]. apply Hent.
      eapply apply2_oot_call1 with (K := k);
        [ exact Hnd1 | exact Hnd2 | exact Hf0 | exact Ha0 | exact Hb0 | exact Hvf | exact Hav | exact Hbv
          | exact Hn0 | exact Hn1 | exact Hfd | exact Hs | exact Hoot | lia ].
    - (* the first call returns *)
      intros c1 y1 tr1 Hrun1 Hc1.
      apply a_src_proj.
      { eapply tgt_oot_weaken with (n := (c1 + 0 + 2) + 1); [| lia ]. apply Hent.
        eapply apply2_oot_rest with (K := k) (i := 0);
          [ exact Hnd1 | exact Hnd2 | exact Hf0 | exact Ha0 | exact Hb0 | exact Hvf | exact Hav | exact Hbv
            | exact Hn0 | exact Hn1 | exact Hfd | exact Hs | exact Hrun1 | now left | lia ]. }
      intros ys1 hv1 Hgy Hyn0 Hlt3. rewrite M.gss in Hgy. inv Hgy.
      apply a_src_proj.
      { eapply tgt_oot_weaken with (n := (c1 + 1 + 2) + 1); [| lia ]. apply Hent.
        eapply apply2_oot_rest with (K := k) (i := 1);
          [ exact Hnd1 | exact Hnd2 | exact Hf0 | exact Ha0 | exact Hb0 | exact Hvf | exact Hav | exact Hbv
            | exact Hn0 | exact Hn1 | exact Hfd | exact Hs | exact Hrun1 | | lia ].
        right. do 2 eexists. split; [ reflexivity |]. split; [ exact Hyn0 | now left ]. }
      intros ys1' henv1 Hgy' Hyn1 Hlt4.
      rewrite dif_gso in Hgy' by exact Dycd'. rewrite M.gss in Hgy'. inv Hgy'.
      eapply ap_exp_a_weaken with (n := c1 + 5); [| lia ].
      eapply Hfin with (j := k - 1 - 1 - c1 - 1 - 1 - 1);
        [ exact Ha1 | exact Hb1 | exact Hyn0 | exact Hyn1 | lia | | ].
      + eapply tgt_oot_weaken with (n := (c1 + 2 + 2) + 1); [| lia ]. apply Hent.
        eapply apply2_oot_rest with (K := k) (i := 2);
          [ exact Hnd1 | exact Hnd2 | exact Hf0 | exact Ha0 | exact Hb0 | exact Hvf | exact Hav | exact Hbv
            | exact Hn0 | exact Hn1 | exact Hfd | exact Hs | exact Hrun1 | | lia ].
        right. do 2 eexists. split; [ reflexivity |]. split; [ exact Hyn0 |]. right. eexists. split; [ exact Hyn1 | reflexivity ].
      + intros rhoch Bh gh xs_h eb_h rhoch' j' -> Hfdh Hsh Hj'.
        exists rho0, B, f0, a0, b0, (apply2_body ta tb f0 a0 b0 cd0 en0 y0 cd2 en2 h1), (Vconstr t2 vs2), a2v, b2v, rho_a.
        split; [ exact Hgh2 |]. split; [ exact Hfdh2 |].
        split; [ simpl; now rewrite Hgf2, Ha2, Hb2 |]. split; [ exact Hsa |].
        eapply apply2_callee with (K := k);
          [ exact Hnd1 | exact Hnd2 | exact Hh1 | exact Hh1n | exact Hf0 | exact Ha0 | exact Hb0
            | exact Hvf | exact Hav | exact Hbv | exact Hn0 | exact Hn1 | exact Hfd | exact Hs | exact Hrun1
            | exact Hyn0 | exact Hyn1 | exact Hfdh | exact Hsh | exact Hj' ].
  Qed.

  Lemma site_merge_letapp k rho1 rho2 cd en f y ta a cd' en' z tb b K1 K2 h2 :
    helper2 rho2 h2 ta tb ->
    dif cd en -> dif f cd -> dif a cd -> dif a en -> dif y cd' -> dif cd' en' ->
    dif b cd -> dif b en -> dif b y -> dif b cd' -> dif b en' ->
    ap_var_env k rho1 rho2 f f -> ap_var_env k rho1 rho2 a a -> ap_var_env k rho1 rho2 b b ->
    (exists av, M.get a rho1 = Some av) -> (exists bv, M.get b rho1 = Some bv) ->
    (forall m cdv1 env1 y1 hv1 henv1 r1 r2, m < k -> ap_val m r1 r2 ->
        ap_exp m (K1, M.set z r1 (M.set en' henv1 (M.set cd' hv1 (M.set y y1
                       (M.set en env1 (M.set cd cdv1 rho1))))))
               (K2, M.set z r2 rho2)) ->
    ap_exp k (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eletapp y cd ta [en; a]
                (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y (Eletapp z cd' tb [en'; b] K1))))), rho1)
           (Eletapp z h2 t3 [f; a; b] K2, rho2).
  Proof.
    intros Hh2 Dce Dfcd Dacd Daen Dycd' Dcd'en' Dbcd Dben Dby Dbcd' Dben' Hf Ha Hb Hab Hbb HK.
    eapply merge_prefix; try eassumption.
    - intros n rho0 B f0 a0 b0 body vf2 a2v b2v rho_a Hg Hfd Hf2 Ha2 Hb2 Hs Hn.
      eapply oot_letapp; [ exact Hg | simpl; now rewrite Hf2, Ha2, Hb2 | exact Hfd | exact Hs | exact Hn ].
    - intros rhoc1 Bc g1 env1 a1v b1v c1 ys1 hv1 henv1 j Ha1 Hb1 Hyn0 Hyn1 Hj Hoot Hprov.
      eapply a_letapp; [ exact Hoot | | ].
      + intros rhoch Bh gh vsc xs_h eb_h rhoch' Hg Hl Hfdh Hsh Hlt.
        rewrite dif_gso in Hg by exact Dcd'en'. rewrite M.gss in Hg. injection Hg as Hg. subst hv1.
        simpl in Hl. rewrite M.gss in Hl. rewrite !dif_gso in Hl by assumption. rewrite Hb1 in Hl. inv Hl.
        destruct (Hprov _ _ _ _ _ _ (j - 1) eq_refl Hfdh Hsh ltac:(lia))
          as (rho0 & B & f0 & a0 & b0 & body & vf2 & a2v & b2v & rho_a & Hgh & Hfdh2 & Hgl & Hsa & Hjud).
        do 7 eexists. split; [ exact Hgh |]. split; [ exact Hgl |]. split; [ exact Hfdh2 |].
        split; [ exact Hsa | exact Hjud ].
      + intros m r1 r2 Hm Hr. eapply HK; [ lia | exact Hr ].
  Qed.

  Lemma site_merge_app k rho1 rho2 cd en f y ta a cd' en' tb b h2 :
    helper2 rho2 h2 ta tb ->
    dif cd en -> dif f cd -> dif a cd -> dif a en -> dif y cd' -> dif cd' en' ->
    dif b cd -> dif b en -> dif b y -> dif b cd' -> dif b en' ->
    ap_var_env k rho1 rho2 f f -> ap_var_env k rho1 rho2 a a -> ap_var_env k rho1 rho2 b b ->
    (exists av, M.get a rho1 = Some av) -> (exists bv, M.get b rho1 = Some bv) ->
    ap_exp k (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eletapp y cd ta [en; a]
                (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y (Eapp cd' tb [en'; b]))))), rho1)
           (Eapp h2 t3 [f; a; b], rho2).
  Proof.
    intros Hh2 Dce Dfcd Dacd Daen Dycd' Dcd'en' Dbcd Dben Dby Dbcd' Dben' Hf Ha Hb Hab Hbb.
    eapply merge_prefix; try eassumption.
    - intros n rho0 B f0 a0 b0 body vf2 a2v b2v rho_a Hg Hfd Hf2 Ha2 Hb2 Hs Hn.
      eapply oot_app; [ exact Hg | simpl; now rewrite Hf2, Ha2, Hb2 | exact Hfd | exact Hs | exact Hn ].
    - intros rhoc1 Bc g1 env1 a1v b1v c1 ys1 hv1 henv1 j Ha1 Hb1 Hyn0 Hyn1 Hj Hoot Hprov.
      apply a_src_app; [ exact Hoot |].
      intros rhoch Bh gh vsc xs_h eb_h rhoch' Hg Hl Hfdh Hsh Hlt.
      rewrite dif_gso in Hg by exact Dcd'en'. rewrite M.gss in Hg. injection Hg as Hg. subst hv1.
      simpl in Hl. rewrite M.gss in Hl. rewrite !dif_gso in Hl by assumption. rewrite Hb1 in Hl. inv Hl.
      destruct (Hprov _ _ _ _ _ _ (j - 1) eq_refl Hfdh Hsh ltac:(lia))
        as (rho0 & B & f0 & a0 & b0 & body & vf2 & a2v & b2v & rho_a & Hgh & Hfdh2 & Hgl & Hsa & Hjud).
      eapply a_tgt_app; [ exact Hgh | exact Hgl | exact Hfdh2 | exact Hsa | exact Hjud ].
  Qed.

  (** ** The program *)

  (* The functions of the source and of the target, and the environments they are defined in *)
  Context (B1 B2 : fundefs) (rho01 rho02 : env).

  Context (HsubN : forall g, name_in_fundefs B1 g -> name_in_fundefs B2 g).

  (* Every name of the two blocks is bound to its function *)
  Definition genv (rho1 rho2 : env) : Prop :=
    (forall g, name_in_fundefs B1 g -> M.get g rho1 = Some (Vfun rho01 B1 g)) /\
    (forall g, name_in_fundefs B2 g -> M.get g rho2 = Some (Vfun rho02 B2 g)).

  Lemma genv_eq rho1 rho2 rho1' rho2' :
    genv rho1 rho2 ->
    (forall g, name_in_fundefs B1 g -> M.get g rho1' = M.get g rho1) ->
    (forall g, name_in_fundefs B2 g -> M.get g rho2' = M.get g rho2) ->
    genv rho1' rho2'.
  Proof.
    intros [H1 H2] E1 E2. split; intros g Hg; [ rewrite E1 by exact Hg; now apply H1
                                               | rewrite E2 by exact Hg; now apply H2 ].
  Qed.

  Lemma genv_set rho1 rho2 x v1 v2 :
    genv rho1 rho2 -> ~ name_in_fundefs B2 x -> genv (M.set x v1 rho1) (M.set x v2 rho2).
  Proof.
    intros Hg Hx. eapply genv_eq; [ exact Hg | |]; intros g Hn; rewrite M.gso; try reflexivity;
      intros ->; apply Hx; auto.
  Qed.

  Lemma genv_set_l rho1 rho2 x v1 :
    genv rho1 rho2 -> ~ name_in_fundefs B2 x -> genv (M.set x v1 rho1) rho2.
  Proof.
    intros Hg Hx. eapply genv_eq; [ exact Hg | | reflexivity ]. intros g Hn. rewrite M.gso; [ reflexivity |].
    intros ->. apply Hx. auto.
  Qed.

  (* The binders of a term are not names of the blocks, and the term does not mention the new
     names *)
  Definition ap_pre (e : exp) : Prop :=
    unique_bindings e /\
    Disjoint _ (bound_var e) (occurs_free e) /\
    Disjoint _ (bound_var e) (name_in_fundefs B2) /\
    Disjoint _ (occurs_free e) (name_in_fundefs B2 \\ name_in_fundefs B1).

  Lemma ap_pre_sub e e0 (X : Ensemble var) :
    ap_pre e -> unique_bindings e0 -> bound_var e0 \subset bound_var e ->
    occurs_free e0 \subset occurs_free e :|: X -> X \subset bound_var e ->
    Disjoint _ X (bound_var e0) -> ap_pre e0.
  Proof.
    intros (_ & Hd1 & Hd2 & Hd3) Hub Hbv Hfv HX HXd. split; [ assumption | split; [| split ] ].
    - constructor. intros z Hz. inv Hz.
      match goal with Hf : Ensembles.In _ (occurs_free e0) _ |- _ => apply Hfv in Hf; inv Hf end.
      + eapply Hd1. constructor; [ apply Hbv; eassumption | eassumption ].
      + eapply HXd. constructor; eassumption.
    - eapply Disjoint_Included_l; eassumption.
    - constructor. intros z Hz. inv Hz.
      match goal with Hf : Ensembles.In _ (occurs_free e0) _ |- _ => apply Hfv in Hf; inv Hf end.
      + eapply Hd3. constructor; eassumption.
      + match goal with Hs : Ensembles.In _ (_ \\ _) z |- _ => destruct Hs as [Hn _] end.
        eapply Hd2. constructor; [ apply HX; eassumption | exact Hn ].
  Qed.

  Lemma ap_pre_bound e x : ap_pre e -> bound_var e x -> ~ occurs_free e x /\ ~ name_in_fundefs B2 x.
  Proof.
    intros (_ & Hd1 & Hd2 & _) Hb. split; intros Hc; [ eapply Hd1 | eapply Hd2 ]; constructor; eassumption.
  Qed.

  Lemma ap_pre_free e x : ap_pre e -> occurs_free e x -> name_in_fundefs B2 x -> name_in_fundefs B1 x.
  Proof.
    intros (_ & _ & _ & Hd3) Hf Hn.
    destruct (Decidable_name_in_fundefs B1) as [Hdec]. destruct (Hdec x) as [Hy | Hy]; [ exact Hy |].
    exfalso. eapply Hd3. constructor; [ exact Hf | constructor; assumption ].
  Qed.

  Lemma ap_pre_constr x t ys k : ap_pre (Econstr x t ys k) -> ap_pre k.
  Proof.
    intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
    eapply ap_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
    - intros z Hz. now constructor.
    - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hzx]; [ now right | left; now constructor ].
    - intros z Hz. inv Hz. now constructor.
    - eapply Disjoint_Singleton_l. assumption.
  Qed.

  Lemma ap_pre_proj x t n y k : ap_pre (Eproj x t n y k) -> ap_pre k.
  Proof.
    intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
    eapply ap_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
    - intros z Hz. now constructor.
    - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hzx]; [ now right | left; now constructor ].
    - intros z Hz. inv Hz. now constructor.
    - eapply Disjoint_Singleton_l. assumption.
  Qed.

  Lemma ap_pre_letapp x f t ys k : ap_pre (Eletapp x f t ys k) -> ap_pre k.
  Proof.
    intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
    eapply ap_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
    - intros z Hz. now constructor.
    - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hzx]; [ now right | left; now constructor ].
    - intros z Hz. inv Hz. now constructor.
    - eapply Disjoint_Singleton_l. assumption.
  Qed.

  Lemma ap_pre_prim_val x p k : ap_pre (Eprim_val x p k) -> ap_pre k.
  Proof.
    intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
    eapply ap_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
    - intros z Hz. now constructor.
    - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hzx]; [ now right | left; now constructor ].
    - intros z Hz. inv Hz. now constructor.
    - eapply Disjoint_Singleton_l. assumption.
  Qed.

  Lemma ub_case_In x bs c e : unique_bindings (Ecase x bs) -> List.In (c, e) bs -> unique_bindings e.
  Proof.
    induction bs as [| [c0 e0] bs IH]; intros Hub Hin; [ destruct Hin |]. inv Hub.
    destruct Hin as [Heq | Hin]; [ now inv Heq | now apply IH ].
  Qed.

  Lemma fv_case_In x bs c e z : occurs_free e z -> List.In (c, e) bs -> occurs_free (Ecase x bs) z.
  Proof.
    induction bs as [| [c0 e0] bs IH]; intros Hz Hin; [ destruct Hin |].
    destruct Hin as [Heq | Hin]; [ inv Heq; now eapply Free_Ecase2 | eapply Free_Ecase3; now apply IH ].
  Qed.

  Lemma ap_pre_case x bs c e : ap_pre (Ecase x bs) -> List.In (c, e) bs -> ap_pre e.
  Proof.
    intros Hpre Hin.
    eapply ap_pre_sub with (X := Empty_set _); [ eassumption | | | | | ].
    - eapply ub_case_In; [ exact (proj1 Hpre) | exact Hin ].
    - intros z Hz. econstructor; eassumption.
    - intros z Hz. left. eapply fv_case_In; eassumption.
    - intros z Hz. inv Hz.
    - eapply Disjoint_Empty_set_l.
  Qed.

  Lemma ap_pre_fun_k B k : ap_pre (Efun B k) -> ap_pre k.
  Proof.
    intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
    eapply ap_pre_sub with (X := name_in_fundefs B); [ eassumption | assumption | | | | ].
    - intros z Hz. now eapply Bound_Efun2.
    - intros z Hz. destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn];
        [ now right | left; now eapply Free_Efun1 ].
    - intros z Hz. constructor. now apply name_in_fundefs_bound_var_fundefs.
    - constructor. intros z Hz. inv Hz.
      match goal with Hd : Disjoint _ (bound_var k) (bound_var_fundefs B) |- _ =>
                      eapply Hd; constructor; [ eassumption | now eapply name_in_fundefs_bound_var_fundefs ] end.
  Qed.

  (* The body of a function of a block inside the term *)
  Lemma ap_pre_fun_body B k f t xs e :
    ap_pre (Efun B k) -> fun_in_fundefs B (f, t, xs, e) -> ap_pre e.
  Proof.
    intros Hpre Hin. assert (Hub := proj1 Hpre). inv Hub.
    match goal with H : unique_bindings_fundefs B |- _ =>
      destruct (unique_bindings_fun_in_fundefs _ _ _ _ _ Hin H) as (Hube & Hnf & Hnxf & Hdn & Hdxn & Hdx & Hnd) end.
    eapply ap_pre_sub with (X := FromList xs :|: name_in_fundefs B); [ eassumption | assumption | | | | ].
    - intros z Hz. constructor. eapply fun_in_fundefs_bound_var_fundefs; [ exact Hin |]. right. now right.
    - intros z Hz. apply (occurs_free_in_fun _ _ _ _ _ Hin) in Hz.
      destruct Hz as [z Hz | z Hz]; [ right; now left |].
      destruct Hz as [z Hz | z Hz]; [ right; now right | left; now eapply Free_Efun2 ].
    - intros z Hz. constructor. destruct Hz as [z Hz | z Hz].
      + eapply fun_in_fundefs_bound_var_fundefs; [ exact Hin |]. right. now left.
      + now apply name_in_fundefs_bound_var_fundefs.
    - constructor. intros z Hz. inv Hz.
      match goal with Hx : Ensembles.In _ (_ :|: _) z |- _ => inv Hx end.
      + eapply Hdx. constructor; eassumption.
      + eapply Hdn. constructor; eassumption.
  Qed.

  Lemma rw_names B : name_in_fundefs (Rf B) <--> name_in_fundefs B.
  Proof. induction B; simpl; [ rewrite IHB; reflexivity | reflexivity ]. Qed.

  Lemma rw_names_l B z : name_in_fundefs (Rf B) z -> name_in_fundefs B z.
  Proof.
    induction B; simpl; intros H; [| exact H ]. inv H; [ now left | right; now apply IHB ].
  Qed.

  Lemma rw_names_r B z : name_in_fundefs B z -> name_in_fundefs (Rf B) z.
  Proof.
    induction B; simpl; intros H; [| exact H ]. inv H; [ now left | right; now apply IHB ].
  Qed.

  Lemma rw_find_def B f :
    find_def f (Rf B) = match find_def f B with
                        | Some (t, xs, e) => Some (t, xs, R e)
                        | None => None
                        end.
  Proof.
    induction B; simpl; [| reflexivity ].
    destruct (M.elt_eq f v); [ reflexivity | assumption ].
  Qed.

  (** ** The definitions of the helpers and of the second entries *)

  Context (Hnd1 : NoDup (names1 ap1))
          (Hap1 : forall t n h, List.In (t, (n, h)) ap1 ->
              exists f0 args0 cd en cd' en',
                find_def h B2 = Some (t, f0 :: args0, apply1_body t f0 args0 cd en cd' en') /\
                length args0 = n /\ NoDup (f0 :: args0) /\
                ~ List.In cd (f0 :: args0) /\ ~ List.In en (f0 :: args0) /\ cd <> en /\
                ~ List.In cd' (f0 :: args0) /\ ~ List.In en' (f0 :: args0) /\ cd' <> en')
          (Hap2 : forall ta tb h, List.In (ta, tb, h) ap2 ->
              exists f0 a0 b0 cd en y cd2 en2 h1,
                find_def h B2 = Some (t3, [f0; a0; b0], apply2_body ta tb f0 a0 b0 cd en y cd2 en2 h1) /\
                NoDup [f0; a0; b0; cd; en; y] /\ NoDup [f0; a0; b0; cd2; en2] /\
                List.In (tb, (1, h1)) ap1 /\ ~ List.In h1 [f0; a0; b0; cd; en; y])
          (Hsel0 : exists f0 x x',
              find_def sel0 B2 = Some (ts, [f0], Ecase f0 [(clo_tag, Eproj x clo_tag 0%N f0 (Ehalt x));
                                                            (c2, Eproj x' c2 0%N f0 (Ehalt x'))]))
          (Hsel1 : exists f0 x x',
              find_def sel1 B2 = Some (ts, [f0], Ecase f0 [(clo_tag, Eproj x clo_tag 1%N f0 (Ehalt x));
                                                            (c2, Eproj x' c2 1%N f0 (Ehalt x'))]))
          (HB : forall g t xs e, find_def g B1 = Some (t, xs, e) -> find_def g B2 = Some (t, xs, R e))
          (HpreB : forall g t xs e, find_def g B1 = Some (t, xs, e) ->
                                 ap_pre e /\ Disjoint _ (FromList xs) (name_in_fundefs B2))
          (Hw : forall g g2, M.get g w = Some g2 ->
              exists t ht env2 a2 b2 y cd en xs body h hxs hbody,
                find_def g2 B2 = Some (t3, [env2; a2; b2],
                                       R (Eletapp y g t [env2; a2]
                                            (Eproj cd clo_tag 0%N y
                                                   (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2]))))) /\
                find_def g B1 = Some (t, xs, body) /\ curry_target clo_tag body = Some h /\
                find_def h B1 = Some (ht, hxs, hbody) /\
                NoDup [env2; a2; b2; y; cd; en] /\
                (forall z, List.In z [env2; a2; b2; y; cd; en] -> ~ name_in_fundefs B2 z))
          (Hnew1 : forall t n h, List.In (t, (n, h)) ap1 -> ~ name_in_fundefs B1 h).

  Lemma helper1_genv rho1 rho2 t n h :
    genv rho1 rho2 -> List.In (t, (n, h)) ap1 -> helper1 rho2 h t n.
  Proof.
    intros [_ H2] Hin. destruct (Hap1 _ _ _ Hin) as (f0 & args0 & cd & en & cd' & en' & Hfd & Hrest).
    exists rho02, B2, f0, args0, cd, en, cd', en'.
    split; [ apply H2; eapply find_def_name_in_fundefs; exact Hfd | split; [ exact Hfd | exact Hrest ] ].
  Qed.

  Lemma helper2_genv rho1 rho2 ta tb h :
    genv rho1 rho2 -> List.In (ta, tb, h) ap2 -> helper2 rho2 h ta tb.
  Proof.
    intros Hg Hin.
    destruct (Hap2 _ _ _ Hin) as (f0 & a0 & b0 & cd & en & y & cd2 & en2 & h1 & Hfd & Hn1 & Hn2 & Hin1 & Hh1n).
    exists rho02, B2, f0, a0, b0, cd, en, y, cd2, en2, h1.
    split; [ apply (proj2 Hg); eapply find_def_name_in_fundefs; exact Hfd |]. split; [ exact Hfd |].
    split; [ exact Hn1 |]. split; [ exact Hn2 |]. split; [| exact Hh1n ].
    eapply helper1_genv with (rho1 := rho1); [| exact Hin1 ].
    split; [ exact (proj1 Hg) | intros g Hgn; now apply def_funs_eq ].
  Qed.

  Lemma sel0_genv rho1 rho2 : genv rho1 rho2 -> selector rho2 sel0 0%N.
  Proof.
    intros [_ H2]. destruct Hsel0 as (f0 & x & x' & Hfd). exists rho02, B2, f0, x, x'.
    split; [ apply H2; eapply find_def_name_in_fundefs; exact Hfd | exact Hfd ].
  Qed.

  Lemma sel1_genv rho1 rho2 : genv rho1 rho2 -> selector rho2 sel1 1%N.
  Proof.
    intros [_ H2]. destruct Hsel1 as (f0 & x & x' & Hfd). exists rho02, B2, f0, x, x'.
    split; [ apply H2; eapply find_def_name_in_fundefs; exact Hfd | exact Hfd ].
  Qed.

  Lemma assoc2_In ta tb h (l : list (fun_tag * fun_tag * var)) :
    assoc eq_tag2 (ta, tb) l = Some h -> List.In (ta, tb, h) l.
  Proof.
    induction l as [| [[ta0 tb0] h0] l IH]; simpl; [ discriminate |].
    unfold eq_tag2 at 1. simpl.
    destruct (Pos.eqb_spec ta ta0); destruct (Pos.eqb_spec tb tb0); simpl; intros H;
      try (right; now apply IH).
    inv H. now left.
  Qed.

  (* A function that only builds a closure returns a closure of the function it names *)
  Lemma curry_ret body : forall h rho c v tr hv,
      curry_target clo_tag body = Some h -> ~ bound_var body h -> M.get h rho = Some hv ->
      bsf1 rho body c (Res v) tr -> exists ev, v = Vconstr clo_tag [hv; ev].
  Proof.
    induction body; simpl; intros hh rho cc vv tr hv Hc Hnb Hg Hrun; try discriminate.
    - destruct (bsf_inv cenv _ _ _ _ _ Hrun) as [[_ Habs] | (cin & cout & -> & Hbs)]; [ discriminate |].
      inv Hbs.
      destruct (match body with Ehalt _ => true | _ => false end) eqn:Hh.
      + destruct body; try discriminate.
        match type of Hc with (if ?b then _ else _) = _ => destruct b eqn:Hcond; [| discriminate ] end.
        destruct l as [| h0 [| e0 [| ? ?]]]; try discriminate. inv Hc.
        apply andb_prop in Hcond. destruct Hcond as [Hc1 Hc2].
        apply Pos.eqb_eq in Hc1. apply Pos.eqb_eq in Hc2. subst.
        match goal with Hl : get_list [hh; e0] rho = Some _ |- _ => simpl in Hl; rewrite Hg in Hl end.
        destruct (M.get e0 rho) as [ev |]; [| discriminate ].
        match goal with Hl : Some _ = Some _ |- _ => inv Hl end.
        match goal with Hr : bstep_fuel _ _ (Ehalt _) _ _ _ |- _ =>
                        destruct (bsf_inv cenv _ _ _ _ _ Hr) as [[_ Habs] | (cin' & cout' & Heq & Hbs)];
                          [ discriminate |] end.
        inv Hbs. match goal with Hx : M.get ?x (M.set ?x _ _) = Some _ |- _ => rewrite M.gss in Hx; inv Hx end.
        eexists. reflexivity.
      + assert (Hc' : curry_target clo_tag body = Some hh) by (destruct body; first [ discriminate | exact Hc ]).
        eapply IHbody; [ exact Hc' | intros Hb; apply Hnb; now constructor | | eassumption ].
        rewrite M.gso; [ exact Hg |]. intros ->. apply Hnb. now constructor.
    - destruct (bsf_inv cenv _ _ _ _ _ Hrun) as [[_ Habs] | (cin & cout & -> & Hbs)]; [ discriminate |].
      inv Hbs.
      eapply IHbody; [ exact Hc | intros Hb; apply Hnb; now constructor | | eassumption ].
      rewrite M.gso; [ exact Hg |]. intros ->. apply Hnb. now constructor.
  Qed.

  (* The rest of the two calls, written with other names and the tag of [h] *)
  Lemma tc_rest_sim tb (E1 E1' : env) y cd en b2 ht rhoh Bh h ev b1v hxs hbody c r tr :
    M.get vY E1 = Some (Vconstr clo_tag [Vfun rhoh Bh h; ev]) -> M.get vB E1 = Some b1v ->
    M.get y E1' = Some (Vconstr clo_tag [Vfun rhoh Bh h; ev]) -> M.get b2 E1' = Some b1v ->
    find_def h Bh = Some (ht, hxs, hbody) ->
    dif y cd -> dif cd en -> dif b2 cd -> dif b2 en ->
    bsf1 E1 (tc_rest tb) c r tr ->
    exists tr', bsf1 E1' (Eproj cd clo_tag 0%N y (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2]))) c r tr'.
  Proof.
    intros HY HB' HY' HB2 Hfd Dy Dce Db1 Db2 Hrun. unfold tc_rest in Hrun.
    set (F1 := M.set cd (Vfun rhoh Bh h) E1'). set (F2 := M.set en ev F1).
    assert (HyF1 : M.get y F1 = Some (Vconstr clo_tag [Vfun rhoh Bh h; ev])).
    { unfold F1. rewrite dif_gso by exact Dy. exact HY'. }
    destruct (bsf_inv cenv _ _ _ _ _ Hrun) as [[Hlt ->] | (c1 & t1 & -> & Hbs1)].
    { eexists. apply BStepf_OOT. exact Hlt. }
    inv Hbs1.
    match goal with Hg : M.get vY E1 = Some _ |- _ => rewrite HY in Hg; inv Hg end.
    match goal with Hn : nthN [_; _] 0%N = Some _ |- _ => simpl in Hn; inv Hn end.
    match goal with Hr : bstep_fuel _ _ (Eproj vN _ _ _ _) _ _ _ |- _ => rename Hr into Hrun1 end.
    destruct (bsf_inv cenv _ _ _ _ _ Hrun1) as [[Hlt ->] | (c2' & t2' & -> & Hbs2)].
    { assert (Ho : exists tr0, bsf1 F1 (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2])) c1 OOT tr0).
      { eexists. apply BStepf_OOT. exact Hlt. }
      destruct Ho as [tr0 Ho].
      eapply (run_proj cenv); [ exact HY' | reflexivity | exact Ho ]. }
    inv Hbs2.
    match goal with Hg : M.get vY (M.set vC _ E1) = Some _ |- _ =>
                    rewrite M.gso in Hg by discriminate; rewrite HY in Hg; inv Hg end.
    match goal with Hn : nthN [_; _] 1%N = Some _ |- _ => simpl in Hn; inv Hn end.
    match goal with Hr : bstep_fuel _ _ (Eapp vC _ _) _ _ _ |- _ => rename Hr into Hrun2 end.
    destruct (bsf_inv cenv _ _ _ _ _ Hrun2) as [[Hlt ->] | (c3 & t3' & -> & Hbs3)].
    { assert (Ho : exists tr0, bsf1 F2 (Eapp cd ht [en; b2]) c2' OOT tr0).
      { eexists. apply BStepf_OOT. exact Hlt. }
      destruct Ho as [tr0 Ho].
      assert (Ho1 : exists tr1, bsf1 F1 (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2])) (c2' + 1) OOT tr1).
      { eapply (run_proj cenv); [ exact HyF1 | reflexivity | exact Ho ]. }
      destruct Ho1 as [tr1 Ho1].
      eapply (run_proj cenv); [ exact HY' | reflexivity | exact Ho1 ]. }
    destruct (bs_app cenv _ _ _ _ _ _ _ Hbs3)
      as (rhoc & Bc & gc & vs & xs & eb & rhoc' & Hg & Hl & Hfd' & Hs & Hbody).
    rewrite M.gso in Hg by discriminate. rewrite M.gss in Hg. inv Hg.
    simpl in Hl. rewrite M.gss in Hl. rewrite !M.gso in Hl by discriminate. rewrite HB' in Hl. inv Hl.
    rewrite Hfd in Hfd'. inv Hfd'.
    assert (H3 : exists tr3, bsf1 F2 (Eapp cd tb [en; b2]) (c3 + 1) r tr3).
    { eapply (run_app cenv); [ | | exact Hfd | exact Hs | exact Hbody ].
      - unfold F2, F1. rewrite dif_gso by exact Dce. now rewrite M.gss.
      - simpl. unfold F2. rewrite M.gss. unfold F1. rewrite !dif_gso by assumption. now rewrite HB2. }
    destruct H3 as [tr3 H3].
    assert (H2 : exists tr2, bsf1 F1 (Eproj en clo_tag 1%N y (Eapp cd tb [en; b2])) (c3 + 1 + 1) r tr2).
    { eapply (run_proj cenv); [ exact HyF1 | reflexivity | exact H3 ]. }
    destruct H2 as [tr2 H2].
    eapply (run_proj cenv); [ exact HY' | reflexivity | exact H2 ].
  Qed.

  (** ** The main lemma *)

  Definition ap_rel (k : nat) (e : exp) : Prop :=
    forall rho1 rho2,
      ap_pre e -> genv rho1 rho2 ->
      (forall z, occurs_free e z -> ~ name_in_fundefs B1 z -> ap_var_env k rho1 rho2 z z) ->
      binding_in_map (occurs_free e) rho1 ->
      ap_exp k (e, rho1) (R e, rho2).

  (* The functions of the two blocks are related *)
  Definition glob_rel (k : nat) : Prop :=
    forall g, name_in_fundefs B1 g -> ap_val k (Vfun rho01 B1 g) (Vfun rho02 B2 g).

  Lemma fun_fv B f t xs e z :
    fun_in_fundefs B (f, t, xs, e) -> occurs_free e z -> ~ List.In z xs -> ~ name_in_fundefs B z ->
    occurs_free_fundefs B z.
  Proof.
    intros Hin Hz Hx Hn. apply (occurs_free_in_fun _ _ _ _ _ Hin) in Hz.
    destruct Hz as [z Hz | z Hz]; [ contradiction |].
    destruct Hz as [z Hz | z Hz]; [ contradiction | assumption ].
  Qed.

  Lemma glob_rel_step k :
    (forall z, occurs_free_fundefs B1 z -> ap_var_env k rho01 rho02 z z) ->
    binding_in_map (occurs_free_fundefs B1) rho01 ->
    (forall m, m < k -> forall e, ap_rel m e) ->
    glob_rel k.
  Proof.
    intros Hb1 Hb2 IH g Hg. rewrite ap_val_eq. intros vs1 vs2 j t xs1 e1 rho1' Hlen Hfd Hset.
    symmetry in Hset.
    destruct (set_lists_length (def_funs B1 B1 rho01 rho01) (def_funs B2 B2 rho02 rho02)
                               rho1' xs1 vs1 vs2 Hlen Hset) as [rho2' Hset'].
    exists xs1, (R e1), rho2'. split; [ now apply HB |]. split; [ now symmetry |].
    intros Hlt Hall.
    destruct (HpreB _ _ _ _ Hfd) as [Hpre Hxs].
    assert (Hin := find_def_correct _ _ _ _ _ Hfd).
    assert (Hxn : forall z, List.In z xs1 -> ~ name_in_fundefs B2 z).
    { intros z Hz Hc. eapply Hxs. constructor; eassumption. }
    eapply (IH j Hlt e1); [ exact Hpre | | | ].
    - split; intros g' Hg'.
      + rewrite <- (set_lists_not_In _ _ _ _ _ Hset) by (intros Hc; eapply Hxn; [ exact Hc | now apply HsubN ]).
        now apply def_funs_eq.
      + rewrite <- (set_lists_not_In _ _ _ _ _ Hset') by (intros Hc; eapply Hxn; eassumption).
        now apply def_funs_eq.
    - intros z Hz Hzn. destruct (in_dec Pos.eq_dec z xs1) as [Hzin | Hznin].
      + intros v1 Hg1.
        destruct (set_lists_Forall2_get _ _ _ _ _ _ _ _ z Hall Hset Hset' Hzin)
          as (v1' & v2' & Hg1' & Hg2' & Hv).
        rewrite Hg1' in Hg1. inv Hg1. eauto.
      + assert (Hzn2 : ~ name_in_fundefs B2 z).
        { intros Hc. apply Hzn. eapply ap_pre_free; eassumption. }
        eapply ap_var_env_get_eq.
        * eapply ap_var_env_mono; [ apply Hb1 | lia ]. eapply fun_fv; eassumption.
        * rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin). now apply def_funs_neq.
        * rewrite <- (set_lists_not_In _ _ _ _ _ Hset' Hznin). now apply def_funs_neq.
    - intros z Hz. destruct (in_dec Pos.eq_dec z xs1) as [Hzin | Hznin].
      + eapply get_set_lists_In_xs; eassumption.
      + rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin).
        destruct (Decidable_name_in_fundefs B1) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * rewrite def_funs_eq by assumption. eauto.
        * rewrite def_funs_neq by assumption. apply Hb2. eapply fun_fv; eassumption.
  Qed.

  (* The functions of a block inside the program *)
  Lemma nested_funs k B rho1 rho2 :
    (forall m, m < k -> forall e, ap_rel m e) ->
    (forall f t xs e, fun_in_fundefs B (f, t, xs, e) -> ap_pre e) ->
    Disjoint _ (bound_var_fundefs B) (name_in_fundefs B2) ->
    genv rho1 rho2 ->
    (forall z, occurs_free_fundefs B z -> ~ name_in_fundefs B1 z -> ap_var_env k rho1 rho2 z z) ->
    binding_in_map (occurs_free_fundefs B) rho1 ->
    forall j, j <= k -> forall f, name_in_fundefs B f ->
      ap_val j (Vfun rho1 B f) (Vfun rho2 (Rf B) f).
  Proof.
    intros IH HpreB' Hdis Hg Hvar Hbind.
    induction j as [j IHj] using lt_wf_rec1. intros Hle f Hf.
    rewrite ap_val_eq. intros vs1 vs2 i t xs1 e1 rho1' Hlen Hfd Hset. symmetry in Hset.
    destruct (set_lists_length (def_funs B B rho1 rho1) (def_funs (Rf B) (Rf B) rho2 rho2)
                               rho1' xs1 vs1 vs2 Hlen Hset) as [rho2' Hset'].
    exists xs1, (R e1), rho2'. split; [ rewrite rw_find_def, Hfd; reflexivity |]. split; [ now symmetry |].
    intros Hlt Hall.
    assert (Hin := find_def_correct _ _ _ _ _ Hfd).
    assert (Hpre := HpreB' _ _ _ _ Hin).
    assert (Hbn : forall z, bound_var_fundefs B z -> ~ name_in_fundefs B2 z).
    { intros z Hz Hc. eapply Hdis. constructor; eassumption. }
    assert (Hxs : forall z, List.In z xs1 -> bound_var_fundefs B z).
    { intros z Hz. eapply fun_in_fundefs_bound_var_fundefs; [ exact Hin |]. right. now left. }
    assert (Hnames : forall z, name_in_fundefs B z -> bound_var_fundefs B z).
    { intros z Hz. now apply name_in_fundefs_bound_var_fundefs. }
    assert (Hg1 : forall z, ~ bound_var_fundefs B z -> M.get z rho1' = M.get z rho1).
    { intros z Hz. rewrite <- (set_lists_not_In _ _ _ _ _ Hset) by (intros Hc; apply Hz; now apply Hxs).
      apply def_funs_neq. intros Hc. apply Hz. now apply Hnames. }
    assert (Hg2 : forall z, ~ bound_var_fundefs B z -> M.get z rho2' = M.get z rho2).
    { intros z Hz. rewrite <- (set_lists_not_In _ _ _ _ _ Hset') by (intros Hc; apply Hz; now apply Hxs).
      apply def_funs_neq. intros Hc. apply Hz. apply Hnames. now apply rw_names_l. }
    eapply (IH i ltac:(lia) e1); [ exact Hpre | | | ].
    - eapply genv_eq; [ exact Hg | |]; intros g' Hg'; [ apply Hg1 | apply Hg2 ];
        intros Hc; eapply Hbn; [ exact Hc | auto | exact Hc | auto ].
    - intros z Hz Hzn. destruct (in_dec Pos.eq_dec z xs1) as [Hzin | Hznin].
      + intros v1 Hgv1.
        destruct (set_lists_Forall2_get _ _ _ _ _ _ _ _ z Hall Hset Hset' Hzin)
          as (v1' & v2' & Hg1' & Hg2' & Hv).
        rewrite Hg1' in Hgv1. inv Hgv1. eauto.
      + destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * intros v1 Hgv1. rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin) in Hgv1.
          rewrite def_funs_eq in Hgv1 by assumption. inv Hgv1.
          rewrite <- (set_lists_not_In _ _ _ _ _ Hset' Hznin).
          rewrite def_funs_eq by (now apply rw_names_r).
          eexists. split; [ reflexivity |]. eapply IHj; [ exact Hlt | lia | assumption ].
        * eapply ap_var_env_get_eq.
          -- eapply ap_var_env_mono; [ apply Hvar; [ eapply fun_fv; eassumption | exact Hzn ] | lia ].
          -- rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin). now apply def_funs_neq.
          -- rewrite <- (set_lists_not_In _ _ _ _ _ Hset' Hznin).
             apply def_funs_neq. intros Hc. apply Hn. now apply rw_names_l.
    - intros z Hz. destruct (in_dec Pos.eq_dec z xs1) as [Hzin | Hznin].
      + eapply get_set_lists_In_xs; eassumption.
      + rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin).
        destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * rewrite def_funs_eq by assumption. eauto.
        * rewrite def_funs_neq by assumption. apply Hbind. eapply fun_fv; eassumption.
  Qed.

  (** ** The second entry does the work of the two calls *)

  Lemma fv_T cd en y ht b z :
    occurs_free (Eproj cd clo_tag 0%N y (Eproj en clo_tag 1%N y (Eapp cd ht [en; b]))) z ->
    z = y \/ z = b.
  Proof.
    intros H. inv H; [ now left |].
    match goal with H : occurs_free (Eproj _ _ _ _ _) _ |- _ => inv H end; [ now left |].
    match goal with H : occurs_free (Eapp _ _ _) _ |- _ => inv H end; [ congruence |].
    match goal with H : List.In _ [_; _] |- _ => destruct H as [<- | [<- | []]] end;
      [ congruence | now right ].
  Qed.

  Lemma bv_T cd en y ht b z :
    bound_var (Eproj cd clo_tag 0%N y (Eproj en clo_tag 1%N y (Eapp cd ht [en; b]))) z ->
    z = cd \/ z = en.
  Proof.
    intros H. inv H; [ now left |].
    match goal with H : bound_var (Eproj _ _ _ _ _) _ |- _ => inv H end; [ now right |].
    match goal with H : bound_var (Eapp _ _ _) _ |- _ => inv H end.
  Qed.

  Lemma ap_pre_T cd en y ht b :
    cd <> en -> y <> cd -> y <> en -> b <> cd -> b <> en ->
    ~ name_in_fundefs B2 cd -> ~ name_in_fundefs B2 en ->
    ~ name_in_fundefs B2 y -> ~ name_in_fundefs B2 b ->
    ap_pre (Eproj cd clo_tag 0%N y (Eproj en clo_tag 1%N y (Eapp cd ht [en; b]))).
  Proof.
    intros N1 N2 N3 N4 N5 F1 F2 F3 F4. split; [| split; [| split ] ].
    - constructor; [| constructor; [| constructor ] ].
      + intros Hc. inv Hc; [ congruence |]. match goal with H : bound_var (Eapp _ _ _) _ |- _ => inv H end.
      + intros Hc. inv Hc.
    - constructor. intros z Hz. inv Hz.
      match goal with H : Ensembles.In _ (occurs_free _) z |- _ => apply fv_T in H; destruct H as [-> | ->] end;
        match goal with H : Ensembles.In _ (bound_var _) _ |- _ => apply bv_T in H; destruct H; congruence end.
    - constructor. intros z Hz. inv Hz.
      match goal with H : Ensembles.In _ (bound_var _) _ |- _ => apply bv_T in H; destruct H as [-> | ->] end;
        contradiction.
    - constructor. intros z Hz. inv Hz.
      match goal with H : Ensembles.In _ (_ \\ _) z |- _ => destruct H as [Hn _] end.
      match goal with H : Ensembles.In _ (occurs_free _) z |- _ => apply fv_T in H; destruct H as [-> | ->] end;
        contradiction.
  Qed.

  Lemma second_entry_ok m g g2 ven1 ven2 :
    (forall j, j < m -> forall e, ap_rel j e) ->
    glob_rel m ->
    M.get g w = Some g2 ->
    ap_val m ven1 ven2 ->
    second_entry m (Vfun rho01 B1 g) ven1 (Vfun rho02 B2 g2) ven2.
  Proof.
    intros IH Hglob Hgw Hven j ta tb a1 a2 b1 b2 Hlt Ha Hb.
    destruct (Hw _ _ Hgw) as (t & ht & env2n & a2n & b2n & y & cd & en & xs & body & h & hxs & hbody
                              & Hfd2 & Hfdg & Hcur & Hfdh & Hnd & Hfresh).
    assert (Hgn : name_in_fundefs B1 g) by (eapply find_def_name_in_fundefs; exact Hfdg).
    assert (Hhn : name_in_fundefs B1 h) by (eapply find_def_name_in_fundefs; exact Hfdh).
    destruct (HpreB _ _ _ _ Hfdg) as [Hpreb Hxsb].
    assert (F1 : ~ name_in_fundefs B2 env2n) by (apply Hfresh; now left).
    assert (F2 : ~ name_in_fundefs B2 a2n) by (apply Hfresh; right; now left).
    assert (F3 : ~ name_in_fundefs B2 b2n) by (apply Hfresh; right; right; now left).
    assert (F4 : ~ name_in_fundefs B2 y) by (apply Hfresh; right; right; right; now left).
    assert (F5 : ~ name_in_fundefs B2 cd) by (apply Hfresh; right; right; right; right; now left).
    assert (F6 : ~ name_in_fundefs B2 en) by (apply Hfresh; right; right; right; right; right; now left).
    assert (D1 : dif a2n env2n) by nd Hnd 1 0. assert (D2 : dif b2n env2n) by nd Hnd 2 0.
    assert (D3 : dif b2n a2n) by nd Hnd 2 1. assert (D4 : dif b2n y) by nd Hnd 2 3.
    assert (D5 : dif y cd) by nd Hnd 3 4. assert (D6 : dif cd en) by nd Hnd 4 5.
    assert (D7 : dif b2n cd) by nd Hnd 2 4. assert (D8 : dif b2n en) by nd Hnd 2 5.
    assert (D9 : dif y en) by nd Hnd 3 5.
    set (T := Eproj cd clo_tag 0%N y (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2n]))).
    set (rho2g := M.set env2n ven2 (M.set a2n a2 (M.set b2n b2 (def_funs B2 B2 rho02 rho02)))).
    assert (Hglobal2 : forall z, name_in_fundefs B2 z -> M.get z rho2g = Some (Vfun rho02 B2 z)).
    { intros z Hz. unfold rho2g. rewrite !M.gso by (intros ->; contradiction). now apply def_funs_eq. }
    assert (Hgt : M.get g rho2g = Some (Vfun rho02 B2 g)) by (apply Hglobal2; now apply HsubN).
    assert (Hlt2 : get_list [env2n; a2n] rho2g = Some [ven2; a2]).
    { simpl. unfold rho2g. rewrite M.gss. rewrite dif_gso by exact D1. now rewrite M.gss. }
    apply ap_exp_a_0. eapply ap_exp_a_weaken with (n := 0 + 1); [| lia ].
    eapply a_tgt_app; [ reflexivity | reflexivity | exact Hfd2 | reflexivity |].
    cbn [rw]. fold T. fold rho2g. unfold apply_rel.two_calls.
    apply a_src_letapp; [ apply tgt_oot_0 |].
    intros rhoc Bc gc vs xs1 eb1 rhoc1' Hg Hl Hfd Hs.
    change (Some (Vfun rho01 B1 g) = Some (Vfun rhoc Bc gc)) in Hg. inv Hg.
    change (Some [ven1; a1] = Some vs) in Hl. inv Hl.
    rewrite Hfdg in Hfd. injection Hfd as E1 E2 E3. subst ta xs1 eb1.
    edestruct (ap_val_fun cenv cenv' clo_tag c2 t3 m) with (j := j) (vs1 := [ven1; a1]) (vs2 := [ven2; a2])
      as (rhoc2 & B2c & g2c & xs2 & eb2 & rhoc2' & Heq & Hfdt & Hst & Hbody);
      [ apply Hglob; exact Hgn | exact Hfdg | exact Hs
        | constructor; [ eapply ap_val_monotonic; [ exact Hven | lia ] | constructor; [ exact Ha | constructor ] ]
        | exact Hlt |].
    inv Heq.
    split.
    - (* the first call runs out of fuel *)
      intros c tr Hoot Hc.
      destruct (Hbody OOT c tr ltac:(lia) Hoot) as (r2 & c' & tr' & Hrun2 & Hc' & Hres).
      destruct r2 as [| ?]; [| destruct Hres ].
      eapply tgt_oot_weaken with (n := c' + 1); [| lia ].
      eapply oot_letapp; [ exact Hgt | exact Hlt2 | exact Hfdt | exact Hst | exists c', tr'; split; [ lia | exact Hrun2 ] ].
    - (* the first call returns a closure of [h] *)
      intros c1 y1 tr1 Hrun1 Hc1.
      destruct (Hbody (Res y1) c1 tr1 ltac:(lia) Hrun1) as (r2 & c1' & tr1' & Hrun2 & Hc1' & Hres).
      destruct r2 as [| y2]; [ destruct Hres |]. simpl in Hres.
      assert (Hhb : M.get h rhoc1' = Some (Vfun rho01 B1 h)).
      { rewrite <- (set_lists_not_In _ _ _ _ _ Hs).
        - now apply def_funs_eq.
        - intros Hc. eapply Hxsb. constructor; [ exact Hc | now apply HsubN ]. }
      assert (Hnbh : ~ bound_var body h).
      { intros Hc. destruct (ap_pre_bound _ _ Hpreb Hc) as [_ Hn]. apply Hn. now apply HsubN. }
      destruct (curry_ret body h rhoc1' c1 y1 tr1 _ Hcur Hnbh Hhb Hrun1) as [ev ->].
      eapply ap_exp_a_weaken with (n := 0 + c1' + 1); [| lia ].
      eapply a_tgt_letapp; [ exact Hgt | exact Hlt2 | exact Hfdt | exact Hst | exact Hrun2 |].
      apply ap_exp_a_0. intros r cin cout Hcin Hrun.
      set (E1' := M.set y (Vconstr clo_tag [Vfun rho01 B1 h; ev]) (M.set b2n b1 (def_funs B1 B1 rho01 rho01))).
      edestruct (tc_rest_sim tb) with (E1 := M.set vY (Vconstr clo_tag [Vfun rho01 B1 h; ev]) (call_env (Vfun rho01 B1 g2c) ven1 a1 b1))
                                      (E1' := E1') (y := y) (cd := cd) (en := en) (b2 := b2n)
        as [tr'' Hrun'];
        [ reflexivity | reflexivity | | | exact Hfdh | exact D5 | exact D6 | exact D7 | exact D8 | exact Hrun |].
      { unfold E1'. now rewrite M.gss. }
      { unfold E1'. rewrite dif_gso by exact D4. now rewrite M.gss. }
      eapply (IH (j - c1 - 1) ltac:(lia) T); [ | | | | exact Hcin | exact Hrun' ].
      + apply ap_pre_T; assumption.
      + split; intros z Hz.
        * unfold E1'.
          rewrite !M.gso by (intros ->; ((apply F4; now apply HsubN) || (apply F3; now apply HsubN))).
          now apply def_funs_eq.
        * rewrite M.gso by (intros ->; contradiction). now apply Hglobal2.
      + intros z Hz Hzn. apply fv_T in Hz. destruct Hz as [-> | ->].
        * intros v1 Hv1. unfold E1' in Hv1. rewrite M.gss in Hv1. inv Hv1.
          exists y2. split; [ now rewrite M.gss |]. eapply ap_val_monotonic; [ exact Hres | lia ].
        * intros v1 Hv1. unfold E1' in Hv1. rewrite dif_gso in Hv1 by exact D4. rewrite M.gss in Hv1. inv Hv1.
          exists b2. split.
          -- rewrite dif_gso by exact D4. unfold rho2g. rewrite dif_gso by exact D2.
             rewrite dif_gso by exact D3. now rewrite M.gss.
          -- eapply ap_val_monotonic; [ exact Hb | lia ].
      + intros z Hz. apply fv_T in Hz. destruct Hz as [-> | ->].
        * unfold E1'. rewrite M.gss. eauto.
        * unfold E1'. rewrite dif_gso by exact D4. rewrite M.gss. eauto.
  Qed.

  (** ** The rest of a term after both sides have bound [x] *)

  Lemma cont_gen k m e e' rho1 rho1' rho2 x v1 v2 :
    (forall j, j < k -> forall e0, ap_rel j e0) -> m < k ->
    ap_pre e' -> genv rho1 rho2 -> ~ name_in_fundefs B2 x ->
    (forall g, name_in_fundefs B1 g -> M.get g rho1' = M.get g rho1) ->
    (forall z, occurs_free e' z -> z <> x -> occurs_free e z /\ M.get z rho1' = M.get z rho1) ->
    (forall z, occurs_free e z -> ~ name_in_fundefs B1 z -> ap_var_env k rho1 rho2 z z) ->
    binding_in_map (occurs_free e) rho1 ->
    ap_val m v1 v2 ->
    ap_exp m (e', M.set x v1 rho1') (R e', M.set x v2 rho2).
  Proof.
    intros IH Hm Hpre' Hg Hx Hgl Hfv Hvar Hbind Hv.
    eapply (IH m Hm e'); [ exact Hpre' | | | ].
    - eapply genv_eq; [ exact Hg | |]; intros g Hgn.
      + rewrite M.gso; [ now apply Hgl |]. intros ->. apply Hx. now apply HsubN.
      + rewrite M.gso; [ reflexivity |]. intros ->. contradiction.
    - intros z Hz Hzn. destruct (Pos.eq_dec z x) as [-> | Hzx].
      + now apply ap_var_env_extend_eq.
      + destruct (Hfv z Hz Hzx) as [Hze Heq].
        eapply ap_var_env_get_eq;
          [ eapply ap_var_env_mono; [ apply Hvar; [ exact Hze | exact Hzn ] | lia ]
          | rewrite M.gso by exact Hzx; exact Heq | now rewrite M.gso ].
    - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hzx]; [ rewrite M.gss; eauto |].
      rewrite M.gso by assumption. destruct (Hfv z Hz Hzx) as [Hze Heq]. rewrite Heq. now apply Hbind.
  Qed.

  Lemma var_list k (S : Ensemble var) rho1 rho2 l :
    (forall z, S z -> ap_var_env k rho1 rho2 z z) -> (forall z, List.In z l -> S z) ->
    Forall2 (ap_var_env k rho1 rho2) l l.
  Proof.
    intros Hv Hl. induction l; constructor.
    - apply Hv. apply Hl. now left.
    - apply IHl. intros z Hz. apply Hl. now right.
  Qed.

  Lemma site_names cd en f X :
    ap_pre (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f X)) ->
    cd <> en /\ f <> cd /\ ~ name_in_fundefs B2 cd /\ ~ name_in_fundefs B2 en.
  Proof.
    intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
    destruct (ap_pre_bound _ cd Hpre ltac:(now constructor)) as [Hcf Hcn].
    destruct (ap_pre_bound _ en Hpre ltac:(constructor; now constructor)) as [_ Henn].
    split; [| split; [| split; assumption ] ].
    - intros ->. match goal with H : ~ bound_var (Eproj _ _ _ _ _) _ |- _ => apply H end. now constructor.
    - intros ->. apply Hcf. now constructor.
  Qed.

  Lemma ap_rel_step k :
    (forall m, m < k -> forall e, ap_rel m e) ->
    (forall m, m <= k -> glob_rel m) ->
    forall e, ap_rel k e.
  Proof.
    intros IH Hglob e rho1 rho2 Hpre Hg Hvar Hbind.
    assert (Hv : forall z, occurs_free e z -> ap_var_env k rho1 rho2 z z).
    { intros z Hz. destruct (Decidable_name_in_fundefs B1) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
      - intros v1 Hv1. rewrite (proj1 Hg z Hn) in Hv1. inv Hv1.
        exists (Vfun rho02 B2 z). split; [ apply (proj2 Hg); now apply HsubN |].
        apply (Hglob k (le_n k)). exact Hn.
      - now apply Hvar. }
    destruct e.
    - (* Econstr *)
      destruct (ap_pre_bound _ v Hpre ltac:(now constructor)) as [_ Hvn].
      destruct (rw_Econstr_cases clo_tag c2 t3 ts w ap1 ap2 sel0 sel1 v c l e)
        as [(g & en & g2 & -> & -> & Hgw & Heq) | Heq]; rewrite Heq; clear Heq.
      + (* a closure with a second entry *)
        apply ap_exp_constr_gen. intros vs1 Hgl Hlt.
        simpl in Hgl. destruct (M.get g rho1) as [vg |] eqn:Hgg; [| discriminate ].
        destruct (M.get en rho1) as [ven |] eqn:Hge; [| discriminate ]. inv Hgl.
        destruct (Hw _ _ Hgw) as (t & ht & env2n & a2n & b2n & y & cd & en0 & xs & body & h & hxs & hbody
                                  & Hfd2 & Hfdg & _).
        assert (Hgn : name_in_fundefs B1 g) by (eapply find_def_name_in_fundefs; exact Hfdg).
        assert (Hg2n : name_in_fundefs B2 g2) by (eapply find_def_name_in_fundefs; exact Hfd2).
        rewrite (proj1 Hg g Hgn) in Hgg. inv Hgg.
        destruct (Hv en ltac:(constructor; right; now left) _ Hge) as (ven2 & Hge2 & Hven).
        exists [Vfun rho02 B2 g; ven2; Vfun rho02 B2 g2]. split.
        * simpl. rewrite (proj2 Hg g (HsubN _ Hgn)), Hge2, (proj2 Hg g2 Hg2n). reflexivity.
        * eapply cont_gen with (e := Econstr v clo_tag [g; en] e) (rho1' := rho1);
            [ exact IH | lia | eapply ap_pre_constr; exact Hpre | exact Hg | exact Hvn | reflexivity
              | | exact Hvar | exact Hbind | ].
          -- intros z Hz Hzx. split; [| reflexivity ]. eapply Free_Econstr2; [ congruence | exact Hz ].
          -- rewrite ap_val_eq. right. split; [ reflexivity |]. split; [ reflexivity |].
             exists (Vfun rho01 B1 g), ven, (Vfun rho02 B2 g), ven2, (Vfun rho02 B2 g2).
             split; [ reflexivity |]. split; [ reflexivity |]. split; [ exact I |].
             split; [ apply (Hglob (k - 1) ltac:(lia)); exact Hgn |].
             split; [ eapply ap_val_monotonic; [ exact Hven | lia ] |].
             eapply second_entry_ok; [ intros j Hj; apply IH; lia | apply Hglob; lia | exact Hgw
                                       | eapply ap_val_monotonic; [ exact Hven | lia ] ].
      + (* another record *)
        apply ap_exp_constr_compat.
        * eapply var_list; [ exact Hv | intros z Hz; now constructor ].
        * intros m vs1 vs2 Hm Hall.
          eapply cont_gen with (e := Econstr v c l e) (rho1' := rho1);
            [ exact IH | exact Hm | eapply ap_pre_constr; exact Hpre | exact Hg | exact Hvn | reflexivity
              | | exact Hvar | exact Hbind | ].
          -- intros z Hz Hzx. split; [| reflexivity ]. eapply Free_Econstr2; [ congruence | exact Hz ].
          -- rewrite ap_val_eq. left. split; [ reflexivity | exact Hall ].
    - (* Ecase *)
      cbn [rw]. eapply ap_exp_case_compat; [ exact Hext | exact Hclo | apply Hv; constructor |].
      assert (Hall : forall c0 e0, List.In (c0, e0) l -> forall m, m < k -> ap_exp m (e0, rho1) (R e0, rho2)).
      { intros c0 e0 Hin m Hm. eapply (IH m Hm e0); [ eapply ap_pre_case; eassumption | exact Hg | | ].
        - intros z Hz Hzn.
          eapply ap_var_env_mono; [ apply Hvar; [ eapply fv_case_In; eassumption | exact Hzn ] | lia ].
        - intros z Hz. apply Hbind. eapply fv_case_In; eassumption. }
      clear - Hall. induction l as [| [c0 e0] l IHl]; simpl; constructor.
      + split; [ reflexivity |]. intros m Hm. eapply Hall; [ now left | exact Hm ].
      + apply IHl. intros c1 e1 Hin. eapply Hall. now right.
    - (* Eproj *)
      destruct (rw_Eproj clo_tag c2 t3 ts w ap1 ap2 sel0 sel1 v c n v0 e)
        as [(en & y & t' & args & k0 & m0 & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Hocd & Hoen
             & [(a & e' & -> & Hoy & Hm & Heq) | Heq])
           | [(en & t' & args & m0 & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Heq) | Heq]];
        rewrite Heq; clear Heq.
      + (* two calls merged into one *)
        destruct (site_names _ _ _ _ Hpre) as (Dce & Dfcd & Hvn & Henn).
        assert (Hpre3 : ap_pre k0) by (eapply ap_pre_letapp; eapply ap_pre_proj; eapply ap_pre_proj; exact Hpre).
        destruct (ap_pre_bound _ y Hpre ltac:(constructor; constructor; now constructor)) as [_ Hyn].
        assert (Dav : a <> v) by (intros ->; apply Hcd; now left).
        assert (Dae : a <> en) by (intros ->; apply Hen; now left).
        assert (Hafree : occurs_free (Eproj v clo_tag 0%N v0 (Eproj en clo_tag 1%N v0 (Eletapp y v t' [en; a] k0))) a).
        { eapply Free_Eproj2; [ congruence |]. eapply Free_Eproj2; [ congruence |].
          constructor. right. right. now left. }
        assert (Hnewg : forall g tb n1, tag_of g ap1 = Some (tb, n1) -> ~ occurs_free k0 g).
        { intros g tb n1 Htag Hc. destruct Hpre3 as (_ & _ & _ & Hd). eapply Hd. constructor; [ exact Hc |].
          assert (Hin := tag_of_In _ _ _ _ Htag).
          destruct (Hap1 _ _ _ Hin) as (? & ? & ? & ? & ? & ? & Hfd & _).
          constructor; [ eapply find_def_name_in_fundefs; exact Hfd | eapply Hnew1; exact Hin ]. }
        destruct (merge_Some t3 ap1 ap2 _ _ _ _ _ _ Hm)
          as [(z & g & t'' & b & k'' & tb & n1 & h2 & Hrk & Htag & Hby & Hoyk & Has2 & ->)
             | (g & t'' & b & tb & n1 & h2 & Hrk & Htag & Hby & Has2 & ->)].
        * (* the result of the second call is bound *)
          edestruct (rw_letapp_helper clo_tag c2 t3 ts w ap1 ap2 sel0 sel1)
            as (cd' & en' & k1 & Hk0 & Hk'' & Ht'' & Has1 & Dcd'b & Den'b & Hocd' & Hoen');
            [ exact Hnd1 | exact Hrk | exact Htag | eapply Hnewg; exact Htag |].
          subst k0 k'' t''.
          destruct (site_names _ _ _ _ Hpre3) as (Dc'e' & Dyc' & Hc'n & He'n).
          destruct (ap_pre_bound _ z Hpre3 ltac:(constructor; constructor; now constructor)) as [_ Hzn].
          assert (Hbfree : occurs_free (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y (Eletapp z cd' tb [en'; b] k1))) b).
          { eapply Free_Eproj2; [ exact Dcd'b |]. eapply Free_Eproj2; [ exact Den'b |].
            constructor. right. right. now left. }
          assert (Dbv : b <> v) by (intros ->; eapply (occ_not_free _ _ Hocd); exact Hbfree).
          assert (Dbe : b <> en) by (intros ->; eapply (occ_not_free _ _ Hoen); exact Hbfree).
          assert (Hoy1 : occ y k1 = 0).
          { cbn [occ] in Hoy. rewrite !occ_list_self in Hoy. lia. }
          assert (Hbfree' : occurs_free (Eproj v clo_tag 0%N v0 (Eproj en clo_tag 1%N v0
                              (Eletapp y v t' [en; a] (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y
                                 (Eletapp z cd' tb [en'; b] k1)))))) b).
          { eapply Free_Eproj2; [ congruence |]. eapply Free_Eproj2; [ congruence |].
            eapply Free_Eletapp2; [ congruence | exact Hbfree ]. }
          eapply site_merge_letapp.
          -- eapply helper2_genv; [ exact Hg | eapply assoc2_In; exact Has2 ].
          -- exact Dce. -- exact Dfcd. -- exact Dav. -- exact Dae. -- exact Dyc'. -- exact Dc'e'.
          -- exact Dbv. -- exact Dbe. -- exact Hby.
          -- intros Heq. apply Dcd'b. now symmetry.
          -- intros Heq. apply Den'b. now symmetry.
          -- apply Hv. now constructor.
          -- apply Hv. exact Hafree.
          -- apply Hv. exact Hbfree'.
          -- apply Hbind. exact Hafree.
          -- apply Hbind. exact Hbfree'.
          -- intros m cdv1 env1 y1 hv1 henv1 r1 r2 Hm' Hr.
             eapply cont_gen
               with (e := Eproj v clo_tag 0%N v0 (Eproj en clo_tag 1%N v0
                            (Eletapp y v t' [en; a] (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y
                               (Eletapp z cd' tb [en'; b] k1))))))
                    (rho1' := M.set en' henv1 (M.set cd' hv1 (M.set y y1 (M.set en env1 (M.set v cdv1 rho1)))));
               [ exact IH | exact Hm'
                 | eapply ap_pre_letapp; eapply ap_pre_proj; eapply ap_pre_proj; exact Hpre3
                 | exact Hg | exact Hzn | | | exact Hvar | exact Hbind | exact Hr ].
             ++ intros g0 Hgn. apply HsubN in Hgn.
                rewrite !M.gso by (intros ->; contradiction). reflexivity.
             ++ intros x Hx Hxz.
                assert (N1 : x <> cd') by (intros ->; eapply (occ_not_free _ _ Hocd'); exact Hx).
                assert (N2 : x <> en') by (intros ->; eapply (occ_not_free _ _ Hoen'); exact Hx).
                assert (N3 : x <> y) by (intros ->; eapply (occ_not_free _ _ Hoy1); exact Hx).
                assert (Hxk0 : occurs_free (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y
                                              (Eletapp z cd' tb [en'; b] k1))) x).
                { eapply Free_Eproj2; [ congruence |]. eapply Free_Eproj2; [ congruence |].
                  eapply Free_Eletapp2; [ congruence | exact Hx ]. }
                assert (N4 : x <> v) by (intros ->; eapply (occ_not_free _ _ Hocd); exact Hxk0).
                assert (N5 : x <> en) by (intros ->; eapply (occ_not_free _ _ Hoen); exact Hxk0).
                split; [| rewrite !M.gso by assumption; reflexivity ].
                eapply Free_Eproj2; [ congruence |]. eapply Free_Eproj2; [ congruence |].
                eapply Free_Eletapp2; [ congruence | exact Hxk0 ].
        * (* the second call is a tail call *)
          edestruct (rw_app_helper clo_tag c2 t3 ts w ap1 ap2 sel0 sel1)
            as (cd' & en' & Hk0 & Ht'' & Has1 & Dcd'b & Den'b);
            [ exact Hnd1 | exact Hrk | exact Htag | eapply Hnewg; exact Htag |].
          subst k0 t''.
          destruct (site_names _ _ _ _ Hpre3) as (Dc'e' & Dyc' & Hc'n & He'n).
          assert (Hbfree : occurs_free (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y (Eapp cd' tb [en'; b]))) b).
          { eapply Free_Eproj2; [ exact Dcd'b |]. eapply Free_Eproj2; [ exact Den'b |].
            constructor. right. now left. }
          assert (Dbv : b <> v) by (intros ->; eapply (occ_not_free _ _ Hocd); exact Hbfree).
          assert (Dbe : b <> en) by (intros ->; eapply (occ_not_free _ _ Hoen); exact Hbfree).
          assert (Hbfree' : occurs_free (Eproj v clo_tag 0%N v0 (Eproj en clo_tag 1%N v0
                              (Eletapp y v t' [en; a] (Eproj cd' clo_tag 0%N y (Eproj en' clo_tag 1%N y
                                 (Eapp cd' tb [en'; b])))))) b).
          { eapply Free_Eproj2; [ congruence |]. eapply Free_Eproj2; [ congruence |].
            eapply Free_Eletapp2; [ congruence | exact Hbfree ]. }
          eapply site_merge_app.
          -- eapply helper2_genv; [ exact Hg | eapply assoc2_In; exact Has2 ].
          -- exact Dce. -- exact Dfcd. -- exact Dav. -- exact Dae. -- exact Dyc'. -- exact Dc'e'.
          -- exact Dbv. -- exact Dbe. -- exact Hby.
          -- intros Heq. apply Dcd'b. now symmetry.
          -- intros Heq. apply Den'b. now symmetry.
          -- apply Hv. now constructor.
          -- apply Hv. exact Hafree.
          -- apply Hv. exact Hbfree'.
          -- apply Hbind. exact Hafree.
          -- apply Hbind. exact Hbfree'.
      + (* a call *)
        destruct (site_names _ _ _ _ Hpre) as (Dce & Dfcd & Hvn & Henn).
        assert (Hpre3 : ap_pre k0) by (eapply ap_pre_letapp; eapply ap_pre_proj; eapply ap_pre_proj; exact Hpre).
        destruct (ap_pre_bound _ y Hpre ltac:(constructor; constructor; now constructor)) as [_ Hyn].
        assert (Hargs_fv : forall z, List.In z args ->
                   occurs_free (Eproj v clo_tag 0%N v0 (Eproj en clo_tag 1%N v0 (Eletapp y v t' (en :: args) k0))) z).
        { intros z Hz. eapply Free_Eproj2; [ intros ->; contradiction |].
          eapply Free_Eproj2; [ intros ->; contradiction |]. constructor. right. now right. }
        eapply site_letapp.
        * rewrite Hlen. eapply helper1_genv; [ exact Hg | eapply assoc_In; exact Has ].
        * exact Dce.
        * exact Dfcd.
        * exact Hcd.
        * exact Hen.
        * apply Hv. now constructor.
        * eapply var_list; [ exact Hv | exact Hargs_fv ].
        * eapply binding_in_map_get_list; [ exact Hbind | intros z Hz; now apply Hargs_fv ].
        * intros m cdv1 env1 r1 r2 Hm Hr.
          eapply cont_gen with (e := Eproj v clo_tag 0%N v0 (Eproj en clo_tag 1%N v0 (Eletapp y v t' (en :: args) k0)))
                               (rho1' := M.set en env1 (M.set v cdv1 rho1));
            [ exact IH | exact Hm | exact Hpre3 | exact Hg | exact Hyn | | | exact Hvar | exact Hbind | exact Hr ].
          -- intros g Hgn. apply HsubN in Hgn. rewrite !M.gso by (intros ->; contradiction). reflexivity.
          -- intros z Hz Hzy.
             assert (Hzv : z <> v) by (intros ->; eapply (occ_not_free _ _ Hocd); exact Hz).
             assert (Hze : z <> en) by (intros ->; eapply (occ_not_free _ _ Hoen); exact Hz).
             split; [| rewrite !M.gso by assumption; reflexivity ].
             eapply Free_Eproj2; [ congruence |]. eapply Free_Eproj2; [ congruence |].
             eapply Free_Eletapp2; [ congruence | exact Hz ].
      + (* a tail call *)
        destruct (site_names _ _ _ _ Hpre) as (Dce & Dfcd & Hvn & Henn).
        assert (Hargs_fv : forall z, List.In z args ->
                   occurs_free (Eproj v clo_tag 0%N v0 (Eproj en clo_tag 1%N v0 (Eapp v t' (en :: args)))) z).
        { intros z Hz. eapply Free_Eproj2; [ intros ->; contradiction |].
          eapply Free_Eproj2; [ intros ->; contradiction |]. constructor. now right. }
        eapply site_app.
        * rewrite Hlen. eapply helper1_genv; [ exact Hg | eapply assoc_In; exact Has ].
        * exact Dce.
        * exact Dfcd.
        * exact Hcd.
        * exact Hen.
        * apply Hv. now constructor.
        * eapply var_list; [ exact Hv | exact Hargs_fv ].
        * eapply binding_in_map_get_list; [ exact Hbind | intros z Hz; now apply Hargs_fv ].
      + (* another field *)
        destruct (ap_pre_bound _ v Hpre ltac:(now constructor)) as [_ Hvn].
        assert (Hk : forall m v1 v2, m < k -> ap_val m v1 v2 ->
                                ap_exp m (e, M.set v v1 rho1) (R e, M.set v v2 rho2)).
        { intros m v1 v2 Hm Hr.
          eapply cont_gen with (e := Eproj v c n v0 e) (rho1' := rho1);
            [ exact IH | exact Hm | eapply ap_pre_proj; exact Hpre | exact Hg | exact Hvn | reflexivity
              | | exact Hvar | exact Hbind | exact Hr ].
          intros z Hz Hzx. split; [| reflexivity ]. eapply Free_Eproj2; [ congruence | exact Hz ]. }
        destruct (rw_other_cases clo_tag ts sel0 sel1 v c n v0 (R e))
          as [(-> & -> & Heq) | [(-> & -> & Heq) | (Hcn & Heq)]]; rewrite Heq; clear Heq.
        * eapply site_sel; [ eapply sel0_genv; exact Hg | now left | apply Hv; now constructor | exact Hk ].
        * eapply site_sel; [ eapply sel1_genv; exact Hg | now right | apply Hv; now constructor | exact Hk ].
        * eapply ap_exp_proj_compat; [ exact Hcn | apply Hv; now constructor | exact Hk ].
    - (* Eletapp *)
      destruct (ap_pre_bound _ v Hpre ltac:(now constructor)) as [_ Hvn].
      cbn [rw]. eapply ap_exp_letapp_compat.
      + apply Hv. constructor. now left.
      + eapply var_list; [ exact Hv | intros z Hz; constructor; now right ].
      + intros m r1 r2 Hm Hr.
        eapply cont_gen with (e := Eletapp v v0 f l e) (rho1' := rho1);
          [ exact IH | exact Hm | eapply ap_pre_letapp; exact Hpre | exact Hg | exact Hvn | reflexivity
            | | exact Hvar | exact Hbind | exact Hr ].
        intros z Hz Hzx. split; [| reflexivity ]. eapply Free_Eletapp2; [ congruence | exact Hz ].
    - (* Efun *)
      cbn [rw]. apply ap_exp_fun_compat. intros Hlt.
      assert (Hbf : forall z, bound_var_fundefs f z -> ~ name_in_fundefs B2 z).
      { intros z Hz. now destruct (ap_pre_bound _ z Hpre ltac:(now constructor)). }
      assert (Hnf : forall z, name_in_fundefs f z -> ~ name_in_fundefs B2 z).
      { intros z Hz. apply Hbf. now apply name_in_fundefs_bound_var_fundefs. }
      assert (Hclos : forall j, j <= k - 1 -> forall g, name_in_fundefs f g ->
                 ap_val j (Vfun rho1 f g) (Vfun rho2 (Rf f) g)).
      { eapply nested_funs with (k := k - 1).
        - intros m Hm. apply IH. lia.
        - intros g t xs eb Hin. eapply ap_pre_fun_body; eassumption.
        - constructor. intros z Hz. inv Hz. eapply Hbf; eassumption.
        - exact Hg.
        - intros z Hz Hzn.
          eapply ap_var_env_mono; [ apply Hvar; [ now eapply Free_Efun2 | exact Hzn ] | lia ].
        - intros z Hz. apply Hbind. now eapply Free_Efun2. }
      eapply (IH (k - 1) ltac:(lia) e); [ eapply ap_pre_fun_k; exact Hpre | | | ].
      + eapply genv_eq; [ exact Hg | |]; intros g Hgn.
        * apply def_funs_neq. intros Hc. eapply Hnf; [ exact Hc | now apply HsubN ].
        * apply def_funs_neq. intros Hc. apply rw_names_l in Hc. eapply Hnf; eassumption.
      + intros z Hz Hzn. destruct (Decidable_name_in_fundefs f) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * intros v1 Hv1. rewrite def_funs_eq in Hv1 by assumption. inv Hv1.
          rewrite def_funs_eq by (now apply rw_names_r).
          eexists. split; [ reflexivity |]. apply Hclos; [ lia | assumption ].
        * eapply ap_var_env_get_eq.
          -- eapply ap_var_env_mono; [ apply Hvar; [ now eapply Free_Efun1 | exact Hzn ] | lia ].
          -- now apply def_funs_neq.
          -- apply def_funs_neq. intros Hc. apply Hn. now apply rw_names_l.
      + intros z Hz. destruct (Decidable_name_in_fundefs f) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * rewrite def_funs_eq by assumption. eauto.
        * rewrite def_funs_neq by assumption. apply Hbind. now eapply Free_Efun1.
    - (* Eapp *)
      cbn [rw]. eapply ap_exp_app_compat.
      + apply Hv. constructor.
      + eapply var_list; [ exact Hv | intros z Hz; now constructor ].
    - (* Eprim_val *)
      destruct (ap_pre_bound _ v Hpre ltac:(now constructor)) as [_ Hvn].
      cbn [rw]. apply ap_exp_prim_val_compat. intros m Hm.
      eapply cont_gen with (e := Eprim_val v p e) (rho1' := rho1);
        [ exact IH | exact Hm | eapply ap_pre_prim_val; exact Hpre | exact Hg | exact Hvn | reflexivity
          | | exact Hvar | exact Hbind | ].
      + intros z Hz Hzx. split; [| reflexivity ]. eapply Free_Eprim_val; [ congruence | exact Hz ].
      + rewrite ap_val_eq. reflexivity.
    - (* Eprim *)
      cbn [rw]. apply ap_exp_prim_compat.
    - (* Ehalt *)
      cbn [rw]. apply a_halt. apply Hv. constructor.
  Qed.

  Lemma ap_rel_all K :
    (forall z, occurs_free_fundefs B1 z -> ap_var_env K rho01 rho02 z z) ->
    binding_in_map (occurs_free_fundefs B1) rho01 ->
    forall k, k <= K -> glob_rel k /\ (forall e, ap_rel k e).
  Proof.
    intros Hb1 Hb2. induction k as [k IHk] using lt_wf_rec1. intros Hle.
    assert (Hglob : forall m, m <= k -> glob_rel m).
    { intros m Hm. destruct (Nat.eq_dec m k) as [-> | Hmk].
      - apply glob_rel_step; [ | exact Hb2 | intros j Hj; apply IHk; lia ].
        intros z Hz. eapply ap_var_env_mono; [ now apply Hb1 | lia ].
      - apply IHk; lia. }
    split; [ apply Hglob; lia |].
    apply ap_rel_step; [ intros m Hm; apply IHk; lia | exact Hglob ].
  Qed.

  (* The whole program: the functions [B1] and the main expression *)
  Lemma ap_top K main :
    ap_pre main ->
    (forall z, (occurs_free_fundefs B1 :|: (occurs_free main \\ name_in_fundefs B1)) z ->
          ap_var_env K rho01 rho02 z z) ->
    binding_in_map (occurs_free_fundefs B1 :|: (occurs_free main \\ name_in_fundefs B1)) rho01 ->
    ap_exp K (main, def_funs B1 B1 rho01 rho01) (R main, def_funs B2 B2 rho02 rho02).
  Proof.
    intros Hpre Hvar Hbind.
    destruct (ap_rel_all K) with (k := K) as [_ Hrel];
      [ intros z Hz; apply Hvar; now left | intros z Hz; apply Hbind; now left | lia |].
    apply Hrel; [ exact Hpre | | | ].
    - split; intros g Hg; now apply def_funs_eq.
    - intros z Hz Hzn.
      assert (Hzn2 : ~ name_in_fundefs B2 z).
      { intros Hc. apply Hzn. eapply ap_pre_free; eassumption. }
      eapply ap_var_env_get_eq; [ apply Hvar; right; constructor; assumption | | ]; now apply def_funs_neq.
    - intros z Hz. destruct (Decidable_name_in_fundefs B1) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
      + rewrite def_funs_eq by assumption. eauto.
      + rewrite def_funs_neq by assumption. apply Hbind. right. constructor; assumption.
  Qed.

End Sem.


(** * The names of the rewritten program *)

Fixpoint sz (e : exp) {struct e} : nat :=
  match e with
  | Econstr _ _ _ k | Eproj _ _ _ _ k | Eletapp _ _ _ _ k | Eprim_val _ _ k
  | Eprim _ _ _ k => S (sz k)
  | Ecase _ bs =>
    S ((fix go (bs : list (ctor_tag * exp)) : nat :=
          match bs with
          | [] => 0
          | (_, e') :: bs' => sz e' + go bs'
          end) bs)
  | Efun fds k => S (sz_fds fds + sz k)
  | Eapp _ _ _ | Ehalt _ => 1
  end
with sz_fds (fds : fundefs) {struct fds} : nat :=
  match fds with
  | Fcons _ _ _ e fds' => S (sz e + sz_fds fds')
  | Fnil => 0
  end.

Lemma sz_pos e : 0 < sz e.
Proof. destruct e; simpl; lia. Qed.

Lemma sz_case_In x l c e : List.In (c, e) l -> sz e < sz (Ecase x l).
Proof.
  simpl. induction l as [| [c0 e0] l IH]; intros Hin; [ destruct Hin |].
  destruct Hin as [Heq | Hin]; [ inv Heq; lia | specialize (IH Hin); lia ].
Qed.

Section Syn.

  Context (clo_tag c2 : ctor_tag) (t3 ts : fun_tag).
  Context (w : M.t var) (ap1 : helpers) (ap2 : list (fun_tag * fun_tag * var)) (sel0 sel1 : var).

  Notation R := (rw clo_tag c2 t3 ts w ap1 ap2 sel0 sel1).
  Notation Rf := (rw_fds clo_tag c2 t3 ts w ap1 ap2 sel0 sel1).

  (* The names that the rewriting adds *)
  Context (HN : Ensemble var)
          (HN1 : forall t m h, assoc Pos.eqb t ap1 = Some (m, h) -> HN h)
          (HN2 : forall p h, assoc eq_tag2 p ap2 = Some h -> HN h)
          (HNs0 : HN sel0) (HNs1 : HN sel1)
          (HNw : forall g g2, M.get g w = Some g2 -> HN g2).

  Definition syn3 (e e' : exp) : Prop :=
    bound_var e' \subset bound_var e /\
    (unique_bindings e -> unique_bindings e') /\
    occurs_free e' \subset occurs_free e :|: HN.

  Definition syn (e : exp) : Prop := syn3 e (R e).

  Definition syn_fds (B : fundefs) : Prop :=
    bound_var_fundefs (Rf B) \subset bound_var_fundefs B /\
    (unique_bindings_fundefs B -> unique_bindings_fundefs (Rf B)) /\
    occurs_free_fundefs (Rf B) \subset occurs_free_fundefs B :|: HN.

  (* [e'] binds [x] over the rewriting of [k], a part of [e] *)
  Lemma syn_bind e e' x k :
    syn k ->
    bound_var e x -> (forall z, bound_var k z -> bound_var e z) ->
    (unique_bindings e -> ~ bound_var k x /\ unique_bindings k) ->
    (forall z, bound_var e' z -> z = x \/ bound_var (R k) z) ->
    (~ bound_var (R k) x -> unique_bindings (R k) -> unique_bindings e') ->
    (forall z, occurs_free e' z -> (occurs_free e z \/ HN z) \/ (occurs_free (R k) z /\ z <> x)) ->
    (forall z, occurs_free k z -> z <> x -> occurs_free e z) ->
    syn3 e e'.
  Proof.
    intros (Hb & Hu & Hf) Hbx Hbk Hue Hbe' Hue' Hfe' Hfk. split; [| split ].
    - intros z Hz. destruct (Hbe' z Hz) as [-> | Hz']; [ exact Hbx | apply Hbk; now apply Hb ].
    - intros Hub. destruct (Hue Hub) as [Hnx Huk]. apply Hue'; [| now apply Hu ].
      intros Hc. apply Hnx. now apply Hb.
    - intros z Hz. destruct (Hfe' z Hz) as [[Hz' | Hz'] | [Hz' Hzx]]; [ now left | now right |].
      assert (Hx := Hf z Hz'). inv Hx; [ left; now apply Hfk | now right ].
  Qed.

  Ltac bv_tgt := let z := fresh "z" in let Hz := fresh "Hz" in
                 intros z Hz; inv Hz; [ now left | now right ].

  Lemma syn_Econstr x c ys k : syn k -> syn (Econstr x c ys k).
  Proof.
    intros Hk. unfold syn.
    assert (Hgen : forall c' ys', (forall z, List.In z ys' -> List.In z ys \/ HN z) ->
                             syn3 (Econstr x c ys k) (Econstr x c' ys' (R k))).
    { intros c' ys' Hys. eapply syn_bind with (x := x) (k := k).
      - exact Hk.
      - constructor.
      - intros z Hz. now constructor.
      - intros Hu. inv Hu. split; assumption.
      - bv_tgt.
      - intros Hn Hu. constructor; assumption.
      - intros z Hz. inv Hz.
        + left. match goal with Hin : List.In z ys' |- _ => destruct (Hys z Hin) as [Hin' | Hin'] end;
                  [ left; now constructor | now right ].
        + right. split; [ assumption | congruence ].
      - intros z Hz Hzx. apply Free_Econstr2; [ congruence | exact Hz ]. }
    destruct (rw_Econstr_cases clo_tag c2 t3 ts w ap1 ap2 sel0 sel1 x c ys k)
      as [(g & en & g2 & -> & -> & Hgw & ->) | ->].
    - apply Hgen. intros z [<- | [<- | [<- | []]]].
      + left. now left.
      + left. right. now left.
      + right. eapply HNw. exact Hgw.
    - apply Hgen. intros z Hz. now left.
  Qed.

  Lemma syn_Ecase x l : (forall c e, List.In (c, e) l -> syn e) -> syn (Ecase x l).
  Proof.
    intros Hall. unfold syn. cbn [rw].
    induction l as [| [c e] l IH]; simpl.
    - split; [ intros z Hz; exact Hz | split; [ intros _; constructor |] ].
      intros z Hz. now left.
    - destruct (Hall c e (or_introl eq_refl)) as (Hb & Hu & Hf).
      destruct IH as (Hb' & Hu' & Hf'); [ intros c0 e0 Hin; eapply Hall; right; exact Hin |].
      split; [| split ].
      + intros z Hz. apply bound_var_Ecase_cons in Hz. apply bound_var_Ecase_cons.
        inv Hz; [ left; now apply Hb | right; now apply Hb' ].
      + intros Hub. inv Hub. constructor; [ now apply Hu' | now apply Hu |].
        eapply Disjoint_Included; [ | | eassumption ]; assumption.
      + intros z Hz. inv Hz.
        * left. constructor.
        * match goal with Hz' : occurs_free (R e) z |- _ => assert (Hx := Hf z Hz') end.
          inv Hx; [ left; now apply Free_Ecase2 | now right ].
        * match goal with Hz' : occurs_free (Ecase x _) z |- _ => assert (Hx := Hf' z Hz') end.
          inv Hx; [ left; now apply Free_Ecase3 | now right ].
  Qed.

  Lemma syn_Eletapp x f ft ys k : syn k -> syn (Eletapp x f ft ys k).
  Proof.
    intros Hk. unfold syn. cbn [rw]. eapply syn_bind with (x := x) (k := k).
    - exact Hk.
    - constructor.
    - intros z Hz. now constructor.
    - intros Hu. inv Hu. split; assumption.
    - bv_tgt.
    - intros Hn Hu. constructor; assumption.
    - intros z Hz. inv Hz; [ left; left; now constructor | right; split; [ assumption | congruence ] ].
    - intros z Hz Hzx. apply Free_Eletapp2; [ congruence | exact Hz ].
  Qed.

  Lemma syn_Eprim_val x p k : syn k -> syn (Eprim_val x p k).
  Proof.
    intros Hk. unfold syn. cbn [rw]. eapply syn_bind with (x := x) (k := k).
    - exact Hk.
    - constructor.
    - intros z Hz. now constructor.
    - intros Hu. inv Hu. split; assumption.
    - bv_tgt.
    - intros Hn Hu. constructor; assumption.
    - intros z Hz. inv Hz. right. split; [ assumption | congruence ].
    - intros z Hz Hzx. apply Free_Eprim_val; [ congruence | exact Hz ].
  Qed.

  Lemma syn_Eprim x p ys k : syn k -> syn (Eprim x p ys k).
  Proof.
    intros Hk. unfold syn. cbn [rw]. eapply syn_bind with (x := x) (k := k).
    - exact Hk.
    - constructor.
    - intros z Hz. now constructor.
    - intros Hu. inv Hu. split; assumption.
    - bv_tgt.
    - intros Hn Hu. constructor; assumption.
    - intros z Hz. inv Hz; [ left; left; now constructor | right; split; [ assumption | congruence ] ].
    - intros z Hz Hzx. apply Free_Eprim2; [ congruence | exact Hz ].
  Qed.

  Lemma syn_Eapp f ft ys : syn (Eapp f ft ys).
  Proof.
    unfold syn. cbn [rw]. split; [ intros z Hz; exact Hz | split; [ intros Hu; exact Hu |] ].
    intros z Hz. now left.
  Qed.

  Lemma syn_Ehalt x : syn (Ehalt x).
  Proof.
    unfold syn. cbn [rw]. split; [ intros z Hz; exact Hz | split; [ intros Hu; exact Hu |] ].
    intros z Hz. now left.
  Qed.

  Lemma syn_Efun B k : syn_fds B -> syn k -> syn (Efun B k).
  Proof.
    intros (Hb & Hu & Hf) (Hb' & Hu' & Hf'). unfold syn.
    change (R (Efun B k)) with (Efun (Rf B) (R k)). split; [| split ].
    - intros z Hz. inv Hz; [ apply Bound_Efun1; now apply Hb | apply Bound_Efun2; now apply Hb' ].
    - intros Hub. inv Hub. constructor; [ now apply Hu' | now apply Hu |].
      eapply Disjoint_Included; [ | | eassumption ]; assumption.
    - intros z Hz. inv Hz.
      + match goal with Hz' : occurs_free (R k) z |- _ => assert (Hx := Hf' z Hz') end.
        inv Hx; [ left; apply Free_Efun1; [| assumption ] | now right ].
        intros Hc. match goal with Hn : ~ name_in_fundefs _ z |- _ => apply Hn end. now apply rw_names_r.
      + match goal with Hz' : occurs_free_fundefs _ z |- _ => assert (Hx := Hf z Hz') end.
        inv Hx; [ left; now apply Free_Efun2 | now right ].
  Qed.

  Lemma syn_Fnil : syn_fds Fnil.
  Proof.
    unfold syn_fds. cbn [rw_fds]. split; [ intros z Hz; exact Hz | split; [ intros Hu; exact Hu |] ].
    intros z Hz. now left.
  Qed.

  Lemma syn_Fcons f t xs e B : syn e -> syn_fds B -> syn_fds (Fcons f t xs e B).
  Proof.
    intros (Hb & Hu & Hf) (Hb' & Hu' & Hf'). unfold syn_fds.
    change (Rf (Fcons f t xs e B)) with (Fcons f t xs (R e) (Rf B)). split; [| split ].
    - intros z Hz. inv Hz; [ now apply Bound_Fcons1 | apply Bound_Fcons2; now apply Hb'
                             | apply Bound_Fcons3; now apply Hb ].
    - intros Hub. inv Hub. constructor; try assumption.
      + intros Hc. match goal with Hn : ~ bound_var e f |- _ => apply Hn end. now apply Hb.
      + intros Hc. match goal with Hn : ~ bound_var_fundefs B f |- _ => apply Hn end. now apply Hb'.
      + eapply Disjoint_Included_l; [ exact Hb | assumption ].
      + eapply Disjoint_Included_l; [ exact Hb' | assumption ].
      + eapply Disjoint_Included; [ | | eassumption ]; assumption.
      + now apply Hu.
      + now apply Hu'.
    - intros z Hz. inv Hz.
      + match goal with Hz' : occurs_free (R e) z |- _ => assert (Hx := Hf z Hz') end.
        inv Hx; [ left; apply Free_Fcons1; try assumption | now right ].
        intros Hc. match goal with Hn : ~ name_in_fundefs _ z |- _ => apply Hn end. now apply rw_names_r.
      + match goal with Hz' : occurs_free_fundefs _ z |- _ => assert (Hx := Hf' z Hz') end.
        inv Hx; [ left; now apply Free_Fcons2 | now right ].
  Qed.

  (* A call of a closure: [cd = f.0; en = f.1; y = cd(en, args); k] *)
  Lemma call_fv_k cd f en y g t' ys k z c c' n n' :
    occurs_free k z -> z <> y -> occ cd k = 0 -> occ en k = 0 ->
    occurs_free (Eproj cd c n f (Eproj en c' n' f (Eletapp y g t' ys k))) z.
  Proof.
    intros Hz Hzy Hocd Hoen.
    assert (z <> cd) by (intros ->; eapply (occ_not_free _ _ Hocd); exact Hz).
    assert (z <> en) by (intros ->; eapply (occ_not_free _ _ Hoen); exact Hz).
    apply Free_Eproj2; [ congruence |]. apply Free_Eproj2; [ congruence |].
    apply Free_Eletapp2; [ congruence | exact Hz ].
  Qed.

  Lemma syn_call cd f en y t' args k h :
    ~ List.In cd args -> ~ List.In en args -> occ cd k = 0 -> occ en k = 0 -> HN h -> syn k ->
    syn3 (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eletapp y cd t' (en :: args) k)))
         (Eletapp y h t' (f :: args) (R k)).
  Proof.
    intros Hcd Hen Hocd Hoen Hh Hk. eapply syn_bind with (x := y) (k := k).
    - exact Hk.
    - do 2 apply Bound_Eproj2. constructor.
    - intros z Hz. do 2 apply Bound_Eproj2. now apply Bound_Eletapp2.
    - intros Hu. inv Hu. match goal with Hu' : unique_bindings (Eproj _ _ _ _ _) |- _ => inv Hu' end.
      match goal with Hu' : unique_bindings (Eletapp _ _ _ _ _) |- _ => inv Hu' end. split; assumption.
    - bv_tgt.
    - intros Hn Hu. constructor; assumption.
    - intros z Hz. inv Hz.
      + left. match goal with Hin : List.In z (h :: f :: args) |- _ => destruct Hin as [<- | [<- | Hin]] end.
        * now right.
        * left. constructor.
        * left. apply Free_Eproj2; [ intros ->; contradiction |].
          apply Free_Eproj2; [ intros ->; contradiction |]. constructor. right. now right.
      + right. split; [ assumption | congruence ].
    - intros z Hz Hzy. now apply call_fv_k.
  Qed.

  Lemma syn_tail cd f en t' args h :
    ~ List.In cd args -> ~ List.In en args -> HN h ->
    syn3 (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eapp cd t' (en :: args))))
         (Eapp h t' (f :: args)).
  Proof.
    intros Hcd Hen Hh. split; [| split ].
    - intros z Hz. inv Hz.
    - intros _. constructor.
    - intros z Hz. inv Hz; [ now right |].
      left. match goal with Hin : List.In z (f :: args) |- _ => destruct Hin as [<- | Hin] end.
      + constructor.
      + apply Free_Eproj2; [ intros ->; contradiction |].
        apply Free_Eproj2; [ intros ->; contradiction |]. apply Free_Eapp2. now right.
  Qed.

  Lemma syn_merge_letapp cd f en y t' a k z g t'' b k'' h2 :
    a <> cd -> a <> en -> occ cd k = 0 -> occ en k = 0 -> HN h2 -> syn k ->
    R k = Eletapp z g t'' [y; b] k'' -> b <> y -> occ y k'' = 0 ->
    syn3 (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eletapp y cd t' [en; a] k)))
         (Eletapp z h2 t3 [f; a; b] k'').
  Proof.
    intros Hacd Haen Hocd Hoen Hh (Hb & Hu & Hf) HRk Hby Hoy. rewrite HRk in Hb, Hu, Hf.
    split; [| split ].
    - intros v Hv. do 2 apply Bound_Eproj2. apply Bound_Eletapp2. apply Hb.
      inv Hv; [ constructor | now constructor ].
    - intros Hub. inv Hub. match goal with Hu' : unique_bindings (Eproj _ _ _ _ _) |- _ => inv Hu' end.
      match goal with Hu' : unique_bindings (Eletapp _ _ _ _ _) |- _ => inv Hu' end.
      match goal with Hk : unique_bindings k |- _ => assert (Hu' := Hu Hk) end.
      inv Hu'. constructor; assumption.
    - intros v Hv. inv Hv.
      + match goal with Hin : List.In v [h2; f; a; b] |- _ =>
                        destruct Hin as [<- | [<- | [<- | [<- | []]]]] end.
        * now right.
        * left. constructor.
        * left. apply Free_Eproj2; [ congruence |]. apply Free_Eproj2; [ congruence |].
          constructor. right. right. now left.
        * assert (Hx : (occurs_free k :|: HN) b).
          { apply Hf. constructor. right. right. now left. }
          inv Hx; [ left; now apply call_fv_k | now right ].
      + assert (Hx : (occurs_free k :|: HN) v) by (apply Hf; now apply Free_Eletapp2).
        inv Hx; [ left | now right ]. apply call_fv_k; try assumption.
        intros ->. eapply (occ_not_free _ _ Hoy). eassumption.
  Qed.

  Lemma syn_merge_app cd f en y t' a k g t'' b h2 :
    a <> cd -> a <> en -> occ cd k = 0 -> occ en k = 0 -> HN h2 -> syn k ->
    R k = Eapp g t'' [y; b] -> b <> y ->
    syn3 (Eproj cd clo_tag 0%N f (Eproj en clo_tag 1%N f (Eletapp y cd t' [en; a] k)))
         (Eapp h2 t3 [f; a; b]).
  Proof.
    intros Hacd Haen Hocd Hoen Hh (Hb & Hu & Hf) HRk Hby. rewrite HRk in Hb, Hu, Hf.
    split; [| split ].
    - intros v Hv. inv Hv.
    - intros _. constructor.
    - intros v Hv. inv Hv; [ now right |].
      match goal with Hin : List.In v [f; a; b] |- _ => destruct Hin as [<- | [<- | [<- | []]]] end.
      + left. constructor.
      + left. apply Free_Eproj2; [ congruence |]. apply Free_Eproj2; [ congruence |].
        constructor. right. right. now left.
      + assert (Hx : (occurs_free k :|: HN) b).
        { apply Hf. apply Free_Eapp2. right. now left. }
        inv Hx; [ left; now apply call_fv_k | now right ].
  Qed.

  Lemma syn_Eproj cd c n f k1 :
    (forall e, sz e < sz (Eproj cd c n f k1) -> syn e) -> syn (Eproj cd c n f k1).
  Proof.
    intros IH. unfold syn.
    destruct (rw_Eproj clo_tag c2 t3 ts w ap1 ap2 sel0 sel1 cd c n f k1)
      as [(en & y & t' & args & k & m & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Hocd & Hoen
           & [(a & e' & -> & Hoy & Hm & Heq) | Heq])
         | [(en & t' & args & m & h & -> & -> & -> & Has & Hlen & Hne & Hcd & Hen & Heq) | Heq]];
      rewrite Heq; clear Heq.
    - assert (Hk : syn k) by (apply IH; simpl; lia).
      destruct (merge_Some t3 ap1 ap2 _ _ _ _ _ _ Hm)
        as [(z & g & t'' & b & k'' & tb & n1 & h2 & Hrk & Htag & Hby & Hoyk & Has2 & ->)
           | (g & t'' & b & tb & n1 & h2 & Hrk & Htag & Hby & Has2 & ->)].
      + eapply syn_merge_letapp; try eassumption.
        * intros ->. apply Hcd. now left.
        * intros ->. apply Hen. now left.
        * eapply HN2. exact Has2.
      + eapply syn_merge_app; try eassumption.
        * intros ->. apply Hcd. now left.
        * intros ->. apply Hen. now left.
        * eapply HN2. exact Has2.
    - apply syn_call; try assumption; [ eapply HN1; exact Has | apply IH; simpl; lia ].
    - apply syn_tail; try assumption. eapply HN1; exact Has.
    - assert (Hk : syn k1) by (apply IH; simpl; lia).
      assert (Hgen : forall e', (forall z, bound_var e' z -> z = cd \/ bound_var (R k1) z) ->
                           (~ bound_var (R k1) cd -> unique_bindings (R k1) -> unique_bindings e') ->
                           (forall z, occurs_free e' z -> (z = f \/ HN z) \/ (occurs_free (R k1) z /\ z <> cd)) ->
                           syn3 (Eproj cd c n f k1) e').
      { intros e' Hb' Hu' Hf'. eapply syn_bind with (x := cd) (k := k1).
        - exact Hk.
        - constructor.
        - intros z Hz. now constructor.
        - intros Hu. inv Hu. split; assumption.
        - exact Hb'.
        - exact Hu'.
        - intros z Hz. destruct (Hf' z Hz) as [[-> | Hz'] | Hz']; [ left; left; constructor | left; now right | now right ].
        - intros z Hz Hzx. apply Free_Eproj2; [ congruence | exact Hz ]. }
      destruct (rw_other_cases clo_tag ts sel0 sel1 cd c n f (R k1))
        as [(-> & -> & ->) | [(-> & -> & ->) | (_ & ->)]]; apply Hgen.
      + bv_tgt.
      + intros Hn Hu. constructor; assumption.
      + intros z Hz. inv Hz.
        * left. match goal with Hin : List.In z [sel0; f] |- _ => destruct Hin as [<- | [<- | []]] end;
                  [ now right | now left ].
        * right. split; [ assumption | congruence ].
      + bv_tgt.
      + intros Hn Hu. constructor; assumption.
      + intros z Hz. inv Hz.
        * left. match goal with Hin : List.In z [sel1; f] |- _ => destruct Hin as [<- | [<- | []]] end;
                  [ now right | now left ].
        * right. split; [ assumption | congruence ].
      + bv_tgt.
      + intros Hn Hu. constructor; assumption.
      + intros z Hz. inv Hz; [ left; now left | right; split; [ assumption | congruence ] ].
  Qed.

  Lemma syn_all n : (forall e, sz e <= n -> syn e) /\ (forall B, sz_fds B <= n -> syn_fds B).
  Proof.
    induction n as [| n [IHe IHB]].
    - split; [ intros e He; pose proof (sz_pos e); lia |].
      intros B HB. destruct B; simpl in HB; [ lia | apply syn_Fnil ].
    - assert (He : forall e, sz e <= S n -> syn e).
      { intros e He. destruct e.
        + apply syn_Econstr. apply IHe. simpl in He. lia.
        + apply syn_Ecase. intros c0 e0 Hin. apply IHe. pose proof (sz_case_In v l c0 e0 Hin). lia.
        + apply syn_Eproj. intros e0 Hlt. apply IHe. lia.
        + apply syn_Eletapp. apply IHe. simpl in He. lia.
        + apply syn_Efun; [ apply IHB | apply IHe ]; simpl in He; lia.
        + apply syn_Eapp.
        + apply syn_Eprim_val. apply IHe. simpl in He. lia.
        + apply syn_Eprim. apply IHe. simpl in He. lia.
        + apply syn_Ehalt. }
      split; [ exact He |].
      intros B HB. destruct B; [| apply syn_Fnil ].
      apply syn_Fcons; [ apply IHe | apply IHB ]; simpl in HB; lia.
  Qed.

  Lemma rw_syn e : syn e.
  Proof. apply (proj1 (syn_all (sz e))). lia. Qed.

  Lemma rw_syn_fds B : syn_fds B.
  Proof. apply (proj2 (syn_all (sz_fds B))). lia. Qed.

  Lemma rw_fun_in B f t xs e' :
    fun_in_fundefs (Rf B) (f, t, xs, e') -> exists e, e' = R e /\ fun_in_fundefs B (f, t, xs, e).
  Proof.
    induction B as [g t0 ys e0 B IH |]; intros Hin.
    - change (Rf (Fcons g t0 ys e0 B)) with (Fcons g t0 ys (R e0) (Rf B)) in Hin.
      inv Hin.
      + match goal with Hs : Ensembles.In _ [set _] _ |- _ => inv Hs end.
        exists e0. split; [ reflexivity | now left ].
      + match goal with Hs : Ensembles.In _ (fun_in_fundefs _) _ |- _ => destruct (IH Hs) as (e & -> & Hin') end.
        exists e. split; [ reflexivity | now right ].
    - inv Hin.
  Qed.

End Syn.


(** * The definitions that the pass generates *)

Require Import LambdaANF.state.
Require Import MetaRocq.Utils.bytestring.

(* The names from [lo] up to [hi] *)
Definition rng (lo hi : positive) (z : var) : Prop := (lo <= z)%positive /\ (z < hi)%positive.

(* A block of functions whose names and local variables are all in a range *)
Definition blk (lo hi : positive) (d : fundefs) : Prop :=
  unique_bindings_fundefs d /\ (forall z, bound_var_fundefs d z -> rng lo hi z).

(* The bodies only use their parameters and the names in [S] *)
Definition closed_blk (S : Ensemble var) (d : fundefs) : Prop :=
  forall f t xs e, fun_in_fundefs d (f, t, xs, e) -> forall z, occurs_free e z -> List.In z xs \/ S z.

Lemma blk_Fnil lo hi : blk lo hi Fnil.
Proof. split; [ constructor | intros z Hz; inv Hz ]. Qed.

Lemma closed_blk_Fnil S : closed_blk S Fnil.
Proof. intros f t xs e Hin. inv Hin. Qed.

Lemma blk_weaken lo hi lo' hi' d :
  blk lo hi d -> (lo' <= lo)%positive -> (hi <= hi')%positive -> blk lo' hi' d.
Proof.
  intros [Hu Hr] H1 H2. split; [ exact Hu |]. intros z Hz. destruct (Hr z Hz). split; lia.
Qed.

Lemma blk_name lo hi d z : blk lo hi d -> name_in_fundefs d z -> rng lo hi z.
Proof. intros [_ Hr] Hz. apply Hr. now apply name_in_fundefs_bound_var_fundefs. Qed.

Lemma blk_cons lo hi h t xs body d :
  blk lo h d -> (lo <= h)%positive -> (h < hi)%positive ->
  NoDup xs -> unique_bindings body ->
  (forall z, List.In z xs -> rng (Pos.succ h) hi z) ->
  (forall z, bound_var body z -> rng (Pos.succ h) hi z) ->
  (forall z, bound_var body z -> ~ List.In z xs) ->
  blk lo hi (Fcons h t xs body d).
Proof.
  intros [Hu Hr] Hlo Hhi Hnd Hub Hxs Hbv Hdis. unfold rng in *. split.
  - constructor; try assumption.
    + intros Hc. apply Hbv in Hc. lia.
    + intros Hc. apply Hr in Hc. lia.
    + constructor. intros z Hz. inv Hz. eapply Hdis; eassumption.
    + constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (bound_var_fundefs d) z, H2 : Ensembles.In _ (FromList xs) z |- _ =>
                      apply Hr in H1; apply Hxs in H2 end. lia.
    + constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (bound_var body) z, H2 : Ensembles.In _ (bound_var_fundefs d) z |- _ =>
                      apply Hbv in H1; apply Hr in H2 end. lia.
    + intros Hc. apply Hxs in Hc. lia.
  - intros z Hz. unfold rng. inv Hz.
    + match goal with H1 : Ensembles.In _ (_ :|: _) z |- _ => inv H1 end.
      * match goal with H1 : Ensembles.In _ [set h] z |- _ => inv H1 end. lia.
      * match goal with H1 : Ensembles.In _ (FromList xs) z |- _ => apply Hxs in H1 end. lia.
    + match goal with H1 : bound_var_fundefs d z |- _ => apply Hr in H1 end. lia.
    + match goal with H1 : bound_var body z |- _ => apply Hbv in H1 end. lia.
Qed.

Lemma closed_blk_cons (S : Ensemble var) h t xs body d :
  closed_blk S d -> (forall z, occurs_free body z -> List.In z xs \/ S z) ->
  closed_blk S (Fcons h t xs body d).
Proof.
  intros Hc Hb f t0 xs0 e Hin. inv Hin.
  - match goal with H1 : Ensembles.In _ [set _] _ |- _ => inv H1 end. exact Hb.
  - eapply Hc. eassumption.
Qed.

Lemma closed_blk_mon (S S' : Ensemble var) d :
  closed_blk S d -> (forall z, S z -> S' z) -> closed_blk S' d.
Proof.
  intros Hc HS f t xs e Hin z Hz. destruct (Hc _ _ _ _ Hin z Hz) as [H1 | H1]; [ now left | right; now apply HS ].
Qed.

Lemma find_def_head h t xs body d : find_def h (Fcons h t xs body d) = Some (t, xs, body).
Proof. simpl. destruct (M.elt_eq h h); [ reflexivity | contradiction ]. Qed.

Lemma find_def_tail h h' t xs body d : h' <> h -> find_def h' (Fcons h t xs body d) = find_def h' d.
Proof. intros Hn. simpl. destruct (M.elt_eq h' h); [ contradiction | reflexivity ]. Qed.

Lemma find_skip d X h : ~ name_in_fundefs d h -> find_def h (fundefs_append d X) = find_def h X.
Proof.
  induction d; simpl; intros Hn; [| reflexivity ].
  destruct (M.elt_eq h v); [ subst; exfalso; apply Hn; now left | apply IHd; intros Hc; apply Hn; now right ].
Qed.

Lemma find_app_l d X h v : find_def h d = Some v -> find_def h (fundefs_append d X) = Some v.
Proof. intros Hf. erewrite find_def_fundefs_append_l; eassumption. Qed.

Lemma app_names d d' z :
  name_in_fundefs (fundefs_append d d') z <-> name_in_fundefs d z \/ name_in_fundefs d' z.
Proof.
  destruct (fundefs_append_name_in_fundefs d d' _ eq_refl) as [H1 H2]. split.
  - intros Hz. apply H1 in Hz. inv Hz; [ now left | now right ].
  - intros [Hz | Hz]; apply H2; [ now left | now right ].
Qed.

Lemma app_fun_in d d' p :
  fun_in_fundefs (fundefs_append d d') p -> fun_in_fundefs d p \/ fun_in_fundefs d' p.
Proof.
  destruct (fundefs_append_fun_in_fundefs d d' _ eq_refl) as [H1 _].
  intros Hz. apply H1 in Hz. inv Hz; [ now left | now right ].
Qed.

Lemma fv_fundefs_inv B z :
  occurs_free_fundefs B z ->
  exists f t xs e, fun_in_fundefs B (f, t, xs, e) /\ occurs_free e z /\ ~ List.In z xs /\ ~ name_in_fundefs B z.
Proof.
  induction B as [f0 t0 xs0 e0 B IH |]; intros Hz; inv Hz.
  - exists f0, t0, xs0, e0. split; [ now left | split; [ assumption | split; [ assumption |] ] ].
    intros Hc. inv Hc; [| contradiction ].
    match goal with H1 : Ensembles.In _ [set f0] z |- _ => inv H1 end. congruence.
  - match goal with H1 : occurs_free_fundefs B z |- _ => destruct (IH H1) as (f & t & xs & e & Hin & Hfv & Hxs & Hn) end.
    exists f, t, xs, e. split; [ now right | split; [ assumption | split; [ assumption |] ] ].
    intros Hc. inv Hc; [| contradiction ].
    match goal with H1 : Ensembles.In _ [set f0] z |- _ => inv H1 end. congruence.
Qed.

(* Two blocks with different variables *)
Lemma ub_app (S S' : Ensemble var) d d' :
  unique_bindings_fundefs d -> bound_var_fundefs d \subset S ->
  unique_bindings_fundefs d' -> bound_var_fundefs d' \subset S' ->
  Disjoint _ S S' ->
  unique_bindings_fundefs (fundefs_append d d') /\ bound_var_fundefs (fundefs_append d d') \subset S :|: S'.
Proof.
  intros Hu Hs Hu' Hs' Hd. split.
  - eapply fundefs_append_unique_bindings_r; [ reflexivity | exact Hu | exact Hu' |].
    eapply Disjoint_Included; [ exact Hs' | exact Hs | exact Hd ].
  - intros z Hz. apply (proj1 (fundefs_append_bound_vars d d' _ eq_refl)) in Hz.
    inv Hz; [ left; now apply Hs | right; now apply Hs' ].
Qed.

Section Gen.

  Context (clo_tag c2 : ctor_tag) (t3 ts : fun_tag).

  Lemma fresh_spec name (c : comp_data) :
    fst (fresh name c) = next_var c /\ next_var (snd (fresh name c)) = Pos.succ (next_var c).
  Proof. destruct c. split; reflexivity. Qed.

  Lemma register_tags_next (c : comp_data) :
    next_var (snd (register_tags clo_tag c2 t3 ts c)) = next_var c.
  Proof. destruct c. reflexivity. Qed.

  Lemma fresh_list_spec n (c : comp_data) :
    length (fst (fresh_list n c)) = n /\ NoDup (fst (fresh_list n c)) /\
    (next_var c <= next_var (snd (fresh_list n c)))%positive /\
    forall z, List.In z (fst (fresh_list n c)) -> rng (next_var c) (next_var (snd (fresh_list n c))) z.
  Proof.
    unfold rng. revert c. induction n as [| n IH]; intros c.
    - simpl. split; [ reflexivity | split; [ constructor | split; [ lia | intros z [] ] ] ].
    - simpl. unfold bind, ret. destruct (fresh_spec "a"%bs c) as [H1 H2].
      destruct (fresh "a"%bs c) as [x c1] eqn:Hf. simpl in H1, H2. subst x.
      destruct (IH c1) as [Hl [Hnd [Hle Hin]]].
      destruct (fresh_list n c1) as [xs c2'] eqn:Hfl. simpl in *.
      split; [ congruence | split; [| split; [ lia |] ] ].
      + constructor; [| assumption ]. intros Hc. specialize (Hin _ Hc). lia.
      + intros z [<- | Hz]; [ lia | specialize (Hin z Hz); lia ].
  Qed.

  (** ** The helper of an unknown call *)

  Lemma callk_shape_bv c t f cd en args z :
    bound_var (callk_shape c t f cd en args) z -> z = cd \/ z = en.
  Proof.
    unfold callk_shape. intros Hz. inv Hz; [ now left |].
    match goal with H1 : bound_var (Eproj _ _ _ _ _) z |- _ => inv H1 end; [ now right |].
    match goal with H1 : bound_var (Eapp _ _ _) z |- _ => inv H1 end.
  Qed.

  Lemma callk_shape_ub c t f cd en args : cd <> en -> unique_bindings (callk_shape c t f cd en args).
  Proof.
    intros Hn. unfold callk_shape. constructor.
    - intros Hc. inv Hc; [ congruence |]. match goal with H1 : bound_var (Eapp _ _ _) _ |- _ => inv H1 end.
    - constructor; [| constructor ]. intros Hc. inv Hc.
  Qed.

  Lemma callk_shape_fv c t f cd en args z :
    occurs_free (callk_shape c t f cd en args) z -> z = f \/ List.In z args.
  Proof.
    unfold callk_shape. intros Hz. inv Hz; [ now left |].
    match goal with H1 : occurs_free (Eproj _ _ _ _ _) z |- _ => inv H1 end; [ now left |].
    match goal with H1 : occurs_free (Eapp _ _ _) z |- _ => inv H1 end; [ congruence |].
    match goal with H1 : List.In z (en :: args) |- _ => destruct H1 as [<- | H1] end; [ congruence | now right ].
  Qed.

  Lemma apply1_body_bv t f args cd en cd' en' z :
    bound_var (apply1_body clo_tag c2 t f args cd en cd' en') z -> List.In z [cd; en; cd'; en'].
  Proof.
    unfold apply1_body. intros Hz. inv Hz.
    match goal with H1 : List.In _ [_; _] |- _ => destruct H1 as [H1 | [H1 | []]]; inv H1 end;
      match goal with H1 : bound_var (callk_shape _ _ _ _ _ _) z |- _ => apply callk_shape_bv in H1; destruct H1 as [-> | ->] end;
      simpl; tauto.
  Qed.

  Lemma apply1_body_ub t f args cd en cd' en' :
    NoDup [cd; en; cd'; en'] -> unique_bindings (apply1_body clo_tag c2 t f args cd en cd' en').
  Proof.
    intros Hnd. unfold apply1_body.
    assert (D1 : cd <> en) by (eapply (NoDup_neq _ 0 1); [ exact Hnd | reflexivity | reflexivity | lia ]).
    assert (D2 : cd' <> en') by (eapply (NoDup_neq _ 2 3); [ exact Hnd | reflexivity | reflexivity | lia ]).
    constructor; [ constructor; [ constructor | now apply callk_shape_ub |] | now apply callk_shape_ub |].
    - rewrite bound_var_Ecase_nil. apply Disjoint_Empty_set_r.
    - constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (bound_var (callk_shape _ _ _ cd en _)) z |- _ => apply callk_shape_bv in H1 end.
      match goal with H1 : Ensembles.In _ (bound_var (Ecase _ _)) z |- _ => inv H1 end.
      match goal with H1 : List.In _ [_] |- _ => destruct H1 as [H1 | []]; inv H1 end.
      match goal with H1 : bound_var (callk_shape _ _ _ cd' en' _) z |- _ => apply callk_shape_bv in H1 end.
      assert (D3 : cd <> cd') by (eapply (NoDup_neq _ 0 2); [ exact Hnd | reflexivity | reflexivity | lia ]).
      assert (D4 : cd <> en') by (eapply (NoDup_neq _ 0 3); [ exact Hnd | reflexivity | reflexivity | lia ]).
      assert (D5 : en <> cd') by (eapply (NoDup_neq _ 1 2); [ exact Hnd | reflexivity | reflexivity | lia ]).
      assert (D6 : en <> en') by (eapply (NoDup_neq _ 1 3); [ exact Hnd | reflexivity | reflexivity | lia ]).
      intuition congruence.
  Qed.

  Lemma apply1_body_fv t f args cd en cd' en' z :
    occurs_free (apply1_body clo_tag c2 t f args cd en cd' en') z -> List.In z (f :: args).
  Proof.
    unfold apply1_body. intros Hz. inv Hz.
    - now left.
    - match goal with H1 : occurs_free (callk_shape _ _ _ _ _ _) z |- _ => apply callk_shape_fv in H1; destruct H1 as [-> | H1] end;
        [ now left | now right ].
    - match goal with H1 : occurs_free (Ecase _ _) z |- _ => inv H1 end.
      + now left.
      + match goal with H1 : occurs_free (callk_shape _ _ _ _ _ _) z |- _ => apply callk_shape_fv in H1; destruct H1 as [-> | H1] end;
          [ now left | now right ].
      + match goal with H1 : occurs_free (Ecase _ []) z |- _ => inv H1 end. now left.
  Qed.

  Lemma apply1_def_spec t n h (c : comp_data) :
    exists f args cd en cd' en',
      fst (apply1_def clo_tag c2 t n h c) =
        Fcons h t (f :: args) (apply1_body clo_tag c2 t f args cd en cd' en') Fnil /\
      length args = n /\ NoDup (f :: args) /\ NoDup [cd; en; cd'; en'] /\
      (forall z, List.In z [cd; en; cd'; en'] -> ~ List.In z (f :: args)) /\
      (forall z, List.In z (f :: args) \/ List.In z [cd; en; cd'; en'] ->
            rng (next_var c) (next_var (snd (apply1_def clo_tag c2 t n h c))) z) /\
      (next_var c < next_var (snd (apply1_def clo_tag c2 t n h c)))%positive.
  Proof.
    unfold apply1_def, bind, ret.
    destruct (fresh_spec "f"%bs c) as [H1 H2]. destruct (fresh "f"%bs c) as [f c1] eqn:Hf.
    simpl in H1, H2. subst f.
    destruct (fresh_list_spec n c1) as (Hl & Hnd & Hle & Hin).
    destruct (fresh_list n c1) as [args c2'] eqn:Hfl. simpl in Hl, Hnd, Hle, Hin.
    unfold both, callk, bind, ret. destruct c2' as [m ? ? ? ? ? ? ? ?]. simpl in Hle, Hin. simpl.
    exists (next_var c), args, m, (Pos.succ m), (Pos.succ (Pos.succ m)), (Pos.succ (Pos.succ (Pos.succ m))).
    unfold rng in *. split; [ reflexivity |]. split; [ exact Hl |].
    split; [ constructor; [ intros Hc; specialize (Hin _ Hc); lia | exact Hnd ] |].
    split; [ repeat constructor; simpl; intuition lia |].
    split; [| split; [| lia ] ].
    - intros z Hz [Hc | Hc].
      + simpl in Hz. intuition lia.
      + specialize (Hin _ Hc). simpl in Hz. intuition lia.
    - intros z [[<- | Hz] | Hz].
      + lia.
      + specialize (Hin _ Hz). lia.
      + simpl in Hz. intuition lia.
  Qed.

  Lemma names1_In h (l : helpers) : List.In h (names1 l) -> exists t n, List.In (t, (n, h)) l.
  Proof.
    unfold names1. intros Hin. apply in_map_iff in Hin. destruct Hin as [[t [n h']] [Heq Hin]].
    simpl in Heq. subst h'. eauto.
  Qed.

  Lemma make_apply1_spec l (c : comp_data) :
    exists ap1 d1 c',
      make_apply1 clo_tag c2 l c = ((ap1, d1), c') /\
      (next_var c <= next_var c')%positive /\
      blk (next_var c) (next_var c') d1 /\
      closed_blk (Empty_set _) d1 /\
      NoDup (names1 ap1) /\
      (forall t n h, List.In (t, (n, h)) ap1 ->
         exists f0 args0 cd en cd' en',
           find_def h d1 = Some (t, f0 :: args0, apply1_body clo_tag c2 t f0 args0 cd en cd' en') /\
           length args0 = n /\ NoDup (f0 :: args0) /\
           ~ List.In cd (f0 :: args0) /\ ~ List.In en (f0 :: args0) /\ cd <> en /\
           ~ List.In cd' (f0 :: args0) /\ ~ List.In en' (f0 :: args0) /\ cd' <> en').
  Proof.
    revert c. induction l as [| [t n] l IH]; intros c.
    - exists [], Fnil, c. split; [ reflexivity |]. split; [ lia |]. split; [ apply blk_Fnil |].
      split; [ apply closed_blk_Fnil |]. split; [ constructor | intros ? ? ? [] ].
    - destruct (IH c) as (ap1 & d1 & c1 & Hrec & Hle & Hblk & Hcl & Hnd & Hap).
      cbn [make_apply1]. unfold bind, ret. rewrite Hrec.
      destruct (fresh_spec "apply"%bs c1) as [H1 H2].
      destruct (fresh "apply"%bs c1) as [h c2'] eqn:Hf. simpl in H1, H2. subst h.
      destruct (apply1_def_spec t n (next_var c1) c2')
        as (f & args & cd & en & cd' & en' & Hd & Hlen & Hnda & Hndl & Hdis & Hrng & Hlt).
      destruct (apply1_def clo_tag c2 t n (next_var c1) c2') as [d c3] eqn:Hdef.
      simpl in Hd, Hrng, Hlt. subst d. rewrite H2 in Hrng, Hlt.
      assert (Hold : forall t' n' h', List.In (t', (n', h')) ap1 -> (h' < next_var c1)%positive).
      { intros t' n' h' Hin. destruct (Hap _ _ _ Hin) as (? & ? & ? & ? & ? & ? & Hfd & _).
        apply find_def_name_in_fundefs in Hfd. apply (blk_name _ _ _ _ Hblk) in Hfd. destruct Hfd. assumption. }
      exists ((t, (n, next_var c1)) :: ap1),
             (Fcons (next_var c1) t (f :: args) (apply1_body clo_tag c2 t f args cd en cd' en') d1), c3.
      split; [ reflexivity |]. split; [ lia |]. split; [| split; [| split ] ].
      + apply blk_cons; try assumption; try lia.
        * now apply apply1_body_ub.
        * intros z Hz. apply Hrng. now left.
        * intros z Hz. apply Hrng. right. eapply apply1_body_bv. exact Hz.
        * intros z Hz. apply Hdis. eapply apply1_body_bv. exact Hz.
      + apply closed_blk_cons; [ exact Hcl |]. intros z Hz. left. eapply apply1_body_fv. exact Hz.
      + cbn [names1 List.map]. constructor; [| exact Hnd ].
        intros Hc. apply names1_In in Hc. destruct Hc as (t' & n' & Hc). specialize (Hold _ _ _ Hc). simpl in Hold. lia.
      + intros t' n' h' [Heq | Hin].
        * inv Heq. exists f, args, cd, en, cd', en'. split; [ apply find_def_head |].
          split; [ reflexivity |]. split; [ exact Hnda |].
          split; [ apply Hdis; now left |]. split; [ apply Hdis; right; now left |].
          split; [ eapply (NoDup_neq _ 0 1); [ exact Hndl | reflexivity | reflexivity | lia ] |].
          split; [ apply Hdis; right; right; now left |]. split; [ apply Hdis; right; right; right; now left |].
          eapply (NoDup_neq _ 2 3); [ exact Hndl | reflexivity | reflexivity | lia ].
        * destruct (Hap _ _ _ Hin) as (f0 & args0 & cd0 & en0 & cd0' & en0' & Hfd & Hrest).
          exists f0, args0, cd0, en0, cd0', en0'. split; [| exact Hrest ].
          rewrite find_def_tail; [ exact Hfd |]. specialize (Hold _ _ _ Hin). lia.
  Qed.

  Ltac inv_bv :=
    unfold Ensembles.In in *;
    repeat match goal with
           | H : bound_var (Ecase _ _) _ |- _ => inv H
           | H : bound_var (Eproj _ _ _ _ _) _ |- _ => inv H
           | H : bound_var (Eletapp _ _ _ _ _) _ |- _ => inv H
           | H : bound_var (Eapp _ _ _) _ |- _ => inv H
           | H : bound_var (Ehalt _) _ |- _ => inv H
           | H : List.In (_, _) (_ :: _) |- _ => destruct H as [H | H]
           | H : List.In (_, _) [] |- _ => destruct H
           | H : (_, _) = (_, _) |- _ => inv H
           end.

  Ltac inv_fv :=
    unfold Ensembles.In in *;
    repeat match goal with
           | H : occurs_free (Ecase _ (_ :: _)) _ |- _ => inv H
           | H : occurs_free (Ecase _ []) _ |- _ => inv H
           | H : occurs_free (Eproj _ _ _ _ _) _ |- _ => inv H
           | H : occurs_free (Eletapp _ _ _ _ _) _ |- _ => inv H
           | H : occurs_free (Eapp _ _ _) _ |- _ => inv H
           | H : occurs_free (Ehalt _) _ |- _ => inv H
           | H : List.In _ (_ :: _) |- _ => destruct H as [H | H]
           | H : List.In _ [] |- _ => destruct H
           end; subst.

  (** ** The helper of two unknown calls *)

  Lemma apply2_def_spec ta tb h1 h (c : comp_data) :
    let f := next_var c in let a := Pos.succ f in let b := Pos.succ a in let cd := Pos.succ b in
    let en := Pos.succ cd in let y := Pos.succ en in let cd2 := Pos.succ y in let en2 := Pos.succ cd2 in
    fst (apply2_def clo_tag c2 t3 ta tb h1 h c) =
      Fcons h t3 [f; a; b] (apply2_body clo_tag c2 t3 ta tb f a b cd en y cd2 en2 h1) Fnil /\
    next_var (snd (apply2_def clo_tag c2 t3 ta tb h1 h c)) = Pos.succ en2.
  Proof. destruct c. split; reflexivity. Qed.

  Lemma apply2_body_bv ta tb f a b cd en y cd2 en2 h1 z :
    bound_var (apply2_body clo_tag c2 t3 ta tb f a b cd en y cd2 en2 h1) z ->
    List.In z [cd; en; y; cd2; en2].
  Proof. unfold apply2_body. intros Hz. inv_bv; simpl; tauto. Qed.

  Lemma apply2_body_ub ta tb f a b cd en y cd2 en2 h1 :
    cd <> en -> cd <> y -> en <> y -> cd2 <> en2 ->
    (forall z, List.In z [cd; en; y] -> ~ List.In z [cd2; en2]) ->
    unique_bindings (apply2_body clo_tag c2 t3 ta tb f a b cd en y cd2 en2 h1).
  Proof.
    intros D1 D2 D3 D4 Hd. unfold apply2_body.
    constructor; [ constructor; [ constructor | |] | |].
    - constructor; [ intros Hc; inv_bv; congruence |]. constructor; [ intros Hc; inv_bv | constructor ].
    - rewrite bound_var_Ecase_nil. apply Disjoint_Empty_set_r.
    - constructor; [ intros Hc; inv_bv; congruence |].
      constructor; [ intros Hc; inv_bv; congruence |]. constructor; [ intros Hc; inv_bv | constructor ].
    - constructor. intros z Hz. inv Hz.
      assert (Hl : List.In z [cd; en; y]) by (inv_bv; simpl; tauto).
      assert (Hr : List.In z [cd2; en2]) by (inv_bv; simpl; tauto).
      eapply Hd; eassumption.
  Qed.

  Lemma apply2_body_fv ta tb f a b cd en y cd2 en2 h1 z :
    occurs_free (apply2_body clo_tag c2 t3 ta tb f a b cd en y cd2 en2 h1) z ->
    List.In z [f; a; b] \/ z = h1.
  Proof. unfold apply2_body. intros Hz. inv_fv; try congruence; simpl; tauto. Qed.

  Lemma make_apply2_spec (pairs : list ((fun_tag * (nat * var)) * (fun_tag * (nat * var)))) (c : comp_data) :
    (forall p q, List.In (p, q) pairs -> (snd (snd q) < next_var c)%positive) ->
    exists ap2 d2 c',
      make_apply2 clo_tag c2 t3 pairs c = ((ap2, d2), c') /\
      (next_var c <= next_var c')%positive /\
      blk (next_var c) (next_var c') d2 /\
      closed_blk (fun z => exists p q, List.In (p, q) pairs /\ z = snd (snd q)) d2 /\
      (forall ta tb h, List.In (ta, tb, h) ap2 ->
         exists f0 a0 b0 cd en y cd2 en2 x n1 h1,
           find_def h d2 = Some (t3, [f0; a0; b0], apply2_body clo_tag c2 t3 ta tb f0 a0 b0 cd en y cd2 en2 h1) /\
           NoDup [f0; a0; b0; cd; en; y] /\ NoDup [f0; a0; b0; cd2; en2] /\
           List.In ((ta, x), (tb, (n1, h1))) pairs /\ ~ List.In h1 [f0; a0; b0; cd; en; y]).
  Proof.
    induction pairs as [| [[ta x] [tb [n1 h1]]] pairs IH]; intros Hlt.
    - exists [], Fnil, c. split; [ reflexivity |]. split; [ lia |]. split; [ apply blk_Fnil |].
      split; [ apply closed_blk_Fnil | intros ? ? ? [] ].
    - destruct IH as (ap2 & d2 & c1 & Hrec & Hle & Hblk & Hcl & Hap);
        [ intros p q Hin; eapply Hlt; right; exact Hin |].
      cbn [make_apply2]. unfold bind, ret. rewrite Hrec.
      destruct (fresh_spec "apply2"%bs c1) as [H1 H2].
      destruct (fresh "apply2"%bs c1) as [h c2'] eqn:Hf. simpl in H1, H2. subst h.
      destruct (apply2_def_spec ta tb h1 (next_var c1) c2') as [Hd Hn].
      destruct (apply2_def clo_tag c2 t3 ta tb h1 (next_var c1) c2') as [d c3] eqn:Hdef.
      simpl in Hd, Hn. subst d. rewrite H2 in *.
      assert (Hh1 : (h1 < next_var c)%positive) by (apply (Hlt (ta, x) (tb, (n1, h1))); now left).
      assert (Hold : forall ta' tb' h', List.In (ta', tb', h') ap2 -> (h' < next_var c1)%positive).
      { intros ta' tb' h' Hin. destruct (Hap _ _ _ Hin) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hfd & _).
        apply find_def_name_in_fundefs in Hfd. apply (blk_name _ _ _ _ Hblk) in Hfd. destruct Hfd. assumption. }
      eexists ((ta, tb, next_var c1) :: ap2), _, c3.
      split; [ reflexivity |]. split; [ lia |]. split; [| split ].
      + apply blk_cons; try assumption; try lia.
        * repeat constructor; simpl; intuition lia.
        * apply apply2_body_ub; try lia. intros z Hz Hc. simpl in Hz, Hc. intuition lia.
        * intros z Hz. unfold rng. simpl in Hz. intuition lia.
        * intros z Hz. apply apply2_body_bv in Hz. unfold rng. simpl in Hz. intuition lia.
        * intros z Hz Hc. apply apply2_body_bv in Hz. simpl in Hz, Hc. intuition lia.
      + apply closed_blk_cons.
        * eapply closed_blk_mon; [ exact Hcl |]. intros z (p & q & Hin & ->). exists p, q. split; [ now right | reflexivity ].
        * intros z Hz. apply apply2_body_fv in Hz. destruct Hz as [Hz | ->]; [ now left |].
          right. exists (ta, x), (tb, (n1, h1)). split; [ now left | reflexivity ].
      + intros ta' tb' h' [Heq | Hin].
        * inv Heq. do 11 eexists. split; [ apply find_def_head |].
          split; [ repeat constructor; simpl; intuition lia |].
          split; [ repeat constructor; simpl; intuition lia |].
          split; [ now left |]. simpl. intuition lia.
        * destruct (Hap _ _ _ Hin) as (f0 & a0 & b0 & cd & en & y & cd2 & en2 & x' & n1' & h1' & Hfd & Hn1 & Hn2 & Hin' & Hni).
          exists f0, a0, b0, cd, en, y, cd2, en2, x', n1', h1'. split; [| split; [ exact Hn1 | split; [ exact Hn2 | split; [ now right | exact Hni ] ] ] ].
          eapply eq_trans; [ apply find_def_tail | exact Hfd ]. specialize (Hold _ _ _ Hin). lia.
  Qed.

  (** ** The selectors *)

  Definition sel_body (n : N) (f x x' : var) : exp :=
    Ecase f [(clo_tag, Eproj x clo_tag n f (Ehalt x)); (c2, Eproj x' c2 n f (Ehalt x'))].

  Lemma sel_def_spec n h (c : comp_data) :
    let f := next_var c in let x := Pos.succ f in let x' := Pos.succ x in
    fst (sel_def clo_tag c2 ts n h c) = Fcons h ts [f] (sel_body n f x x') Fnil /\
    next_var (snd (sel_def clo_tag c2 ts n h c)) = Pos.succ x'.
  Proof. destruct c. split; reflexivity. Qed.

  Lemma sel_blk n h lo hi f x x' :
    (lo <= h)%positive -> rng (Pos.succ h) hi f -> rng (Pos.succ h) hi x -> rng (Pos.succ h) hi x' ->
    x <> x' -> f <> x -> f <> x' ->
    blk lo hi (Fcons h ts [f] (sel_body n f x x') Fnil) /\
    closed_blk (Empty_set _) (Fcons h ts [f] (sel_body n f x x') Fnil).
  Proof.
    intros Hlo Hf Hx Hx' D1 D2 D3. split.
    - apply blk_cons.
      + apply blk_Fnil.
      + exact Hlo.
      + destruct Hf. lia.
      + repeat constructor. intros [].
      + unfold sel_body. constructor; [ constructor; [ constructor | |] | |].
        * constructor; [ intros Hc; inv_bv | constructor ].
        * rewrite bound_var_Ecase_nil. apply Disjoint_Empty_set_r.
        * constructor; [ intros Hc; inv_bv | constructor ].
        * constructor. intros z Hz. inv Hz.
          inv_bv. congruence.
      + intros z [<- | []]. exact Hf.
      + intros z Hz. unfold sel_body in Hz. inv_bv; assumption.
      + intros z Hz [<- | []]. unfold sel_body in Hz. inv_bv; congruence.
    - apply closed_blk_cons; [ apply closed_blk_Fnil |].
      intros z Hz. left. unfold sel_body in Hz. inv_fv; try congruence; now left.
  Qed.

  (** ** The second entries *)

  Definition entry_body (g : var) (t ht : fun_tag) (env2 a2 b2 y cd en : var) : exp :=
    Eletapp y g t [env2; a2] (Eproj cd clo_tag 0%N y (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2]))).

  (* [new]: the second entries of the functions of [fds], with names from [lo] up to [hi] *)
  Definition entries_ok (all fds : fundefs) (lo hi : positive) (w : M.t var) (new : fundefs) : Prop :=
    (lo <= hi)%positive /\
    blk lo hi new /\
    closed_blk (name_in_fundefs fds) new /\
    (forall g g2, M.get g w = Some g2 ->
       exists t ht env2 a2 b2 y cd en xs body h hxs hbody,
         find_def g2 new = Some (t3, [env2; a2; b2], entry_body g t ht env2 a2 b2 y cd en) /\
         fun_in_fundefs fds (g, t, xs, body) /\ curry_target clo_tag body = Some h /\
         find_def h all = Some (ht, hxs, hbody) /\ NoDup [env2; a2; b2; y; cd; en]).

  Lemma entries_ok_cons all g t xs body fds lo hi w new :
    entries_ok all fds lo hi w new -> entries_ok all (Fcons g t xs body fds) lo hi w new.
  Proof.
    intros (Hle & Hblk & Hcl & Hw). split; [ exact Hle | split; [ exact Hblk | split ] ].
    - eapply closed_blk_mon; [ exact Hcl |]. intros z Hz. now right.
    - intros g0 g2 Hg.
      destruct (Hw _ _ Hg) as (t0 & ht & env2 & a2 & b2 & y & cd & en & xs0 & body0 & h & hxs & hbody & H1 & H2 & H3).
      exists t0, ht, env2, a2, b2, y, cd, en, xs0, body0, h, hxs, hbody.
      split; [ exact H1 | split; [ now right | exact H3 ] ].
  Qed.

  Lemma second_entries_spec all fds (c : comp_data) :
    exists w new c',
      second_entries clo_tag t3 all fds c = ((w, new), c') /\
      entries_ok all fds (next_var c) (next_var c') w new.
  Proof.
    revert c. induction fds as [g t xs body fds IH |]; intros c.
    - destruct (IH c) as (w & new & c1 & Hrec & Hok).
      cbn [second_entries]. unfold bind. rewrite Hrec.
      assert (Hkeep : exists w' new' c',
                 ret (w, new) c1 = ((w', new'), c') /\
                 entries_ok all (Fcons g t xs body fds) (next_var c) (next_var c') w' new').
      { exists w, new, c1. split; [ reflexivity | now apply entries_ok_cons ]. }
      destruct xs as [| x1 [| x2 [| x3 xs]]];
        destruct (curry_target clo_tag body) as [h |] eqn:Hcur; try exact Hkeep.
      destruct (find_def h all) as [[[ht hxs] hbody] |] eqn:Hfd; [| exact Hkeep ].
      destruct hxs as [| h1 [| h2 [| h3 hxs]]]; try exact Hkeep.
      clear Hkeep. destruct Hok as (Hle & Hblk & Hcl & Hw).
      destruct c1 as [m ? ? ? ? ? ? ? ?]. simpl in Hle, Hblk. simpl.
      eexists _, _, _. split; [ reflexivity |]. simpl.
      split; [ lia |]. split; [| split ].
      + apply blk_cons; try assumption; try lia.
        * repeat constructor; simpl; intuition lia.
        * constructor; [ intros Hc; inv_bv; lia |]. constructor; [ intros Hc; inv_bv; lia |].
          constructor; [ intros Hc; inv_bv | constructor ].
        * intros z Hz. unfold rng. simpl in Hz. intuition lia.
        * intros z Hz. unfold rng. inv_bv; lia.
        * intros z Hz Hc. simpl in Hc. inv_bv; intuition lia.
      + apply closed_blk_cons.
        * eapply closed_blk_mon; [ exact Hcl |]. intros z Hz. now right.
        * intros z Hz. inv_fv; try congruence; try (left; simpl; tauto); right; now left.
      + intros g0 g2 Hg. destruct (Pos.eq_dec g0 g) as [-> | Hneq'].
        * rewrite M.gss in Hg. inv Hg. unfold entry_body. do 13 eexists.
          split; [ apply find_def_head |]. split; [ now left |]. split; [ exact Hcur |].
          split; [ exact Hfd |]. repeat constructor; simpl; intuition lia.
        * rewrite M.gso in Hg by exact Hneq'.
          destruct (Hw _ _ Hg) as (t0 & ht0 & env2 & a2 & b2 & y & cd & en & xs0 & body0 & h0 & hxs0 & hbody0 & H1 & H2 & H3).
          exists t0, ht0, env2, a2, b2, y, cd, en, xs0, body0, h0, hxs0, hbody0.
          split; [| split; [ now right | exact H3 ] ].
          eapply eq_trans; [ apply find_def_tail | exact H1 ].
          apply find_def_name_in_fundefs in H1. apply (blk_name _ _ _ _ Hblk) in H1. destruct H1. lia.
    - exists (M.empty var), Fnil, c. split; [ reflexivity |].
      split; [ lia |]. split; [ apply blk_Fnil |]. split; [ apply closed_blk_Fnil |].
      intros g g2 Hg. rewrite M.gempty in Hg. discriminate.
  Qed.

  Lemma entries_spec (tags : list (fun_tag * nat)) fds (c : comp_data) :
    exists w new c',
      (match tags with
       | [] => ret (M.empty var, Fnil)
       | _ => second_entries clo_tag t3 fds fds
       end) c = ((w, new), c') /\
      entries_ok fds fds (next_var c) (next_var c') w new.
  Proof.
    destruct tags; [| apply second_entries_spec ].
    exists (M.empty var), Fnil, c. split; [ reflexivity |].
    split; [ lia |]. split; [ apply blk_Fnil |]. split; [ apply closed_blk_Fnil |].
    intros g g2 Hg. rewrite M.gempty in Hg. discriminate.
  Qed.

  (** ** The constructor table of the compiler state *)

  (* The computation leaves the table and the next constructor tag as they are *)
  Definition keeps {A} (m : St A) : Prop :=
    forall c : comp_data, cenv (snd (m c)) = cenv c /\ nect_ctor_tag (snd (m c)) = nect_ctor_tag c.

  Lemma keeps_ret {A} (a : A) : keeps (ret a).
  Proof. intros c. split; reflexivity. Qed.

  Lemma keeps_bind {A B} (m : St A) (f : A -> St B) :
    keeps m -> (forall a, keeps (f a)) -> keeps (bind m f).
  Proof.
    intros Hm Hf c. unfold bind. specialize (Hm c). destruct (m c) as [a c1]. simpl in Hm.
    destruct Hm as [Hm1 Hm2]. rewrite <- Hm1, <- Hm2. apply Hf.
  Qed.

  Lemma keeps_fresh name : keeps (fresh name).
  Proof. intros c. destruct c. split; reflexivity. Qed.

  Lemma keeps_fresh_from x suff : keeps (fresh_from x suff).
  Proof. intros c. destruct c. split; reflexivity. Qed.

  Ltac keeps_tac :=
    repeat first [ apply keeps_ret | apply keeps_fresh | apply keeps_fresh_from
                 | apply keeps_bind; [| intros ? ] ].

  Lemma keeps_fresh_list n : keeps (fresh_list n).
  Proof. induction n; simpl; [ apply keeps_ret |]. keeps_tac. exact IHn. Qed.

  Lemma keeps_apply1_def t n h : keeps (apply1_def clo_tag c2 t n h).
  Proof.
    unfold apply1_def. apply keeps_bind; [ apply keeps_fresh | intros f ].
    apply keeps_bind; [ apply keeps_fresh_list | intros args ].
    apply keeps_bind; [| intros body; apply keeps_ret ]. unfold both, callk. keeps_tac.
  Qed.

  Lemma keeps_make_apply1 l : keeps (make_apply1 clo_tag c2 l).
  Proof.
    induction l as [| [t n] l IH]; cbn [make_apply1]; [ apply keeps_ret |].
    apply keeps_bind; [ exact IH | intros r ]. apply keeps_bind; [ apply keeps_fresh | intros h ].
    apply keeps_bind; [ apply keeps_apply1_def | intros d; apply keeps_ret ].
  Qed.

  Lemma keeps_make_apply2 pairs : keeps (make_apply2 clo_tag c2 t3 pairs).
  Proof.
    induction pairs as [| [[ta x] [tb [n1 h1]]] pairs IH]; cbn [make_apply2]; [ apply keeps_ret |].
    apply keeps_bind; [ exact IH | intros r ]. apply keeps_bind; [ apply keeps_fresh | intros h ].
    apply keeps_bind; [| intros d; apply keeps_ret ]. unfold apply2_def. keeps_tac.
  Qed.

  Lemma keeps_sel_def n h : keeps (sel_def clo_tag c2 ts n h).
  Proof. unfold sel_def. keeps_tac. Qed.

  Lemma keeps_second_entries all fds : keeps (second_entries clo_tag t3 all fds).
  Proof.
    induction fds as [g t xs body fds IH |]; cbn [second_entries]; [| apply keeps_ret ].
    apply keeps_bind; [ exact IH | intros [w new] ].
    destruct xs as [| x1 [| x2 [| x3 xs]]];
      destruct (curry_target clo_tag body) as [h |]; try apply keeps_ret.
    destruct (find_def h all) as [[[ht hxs] hbody] |]; [| apply keeps_ret ].
    destruct hxs as [| h1 [| h2 [| h3 hxs]]]; try apply keeps_ret. keeps_tac.
  Qed.

  Lemma keeps_after {A B} (m : St A) (f : A -> St B) (c : comp_data) :
    (forall a, keeps (f a)) ->
    cenv (snd (bind m f c)) = cenv (snd (m c)) /\
    nect_ctor_tag (snd (bind m f c)) = nect_ctor_tag (snd (m c)).
  Proof. intros Hf. unfold bind. destruct (m c) as [a c1]. simpl. apply Hf. Qed.

  (* Only the registration changes the table, and nothing changes the next constructor tag *)
  Lemma apply_prog_state tags fds main (c : comp_data) :
    cenv (snd (apply_prog clo_tag c2 t3 ts tags fds main c)) = cenv (snd (register_tags clo_tag c2 t3 ts c)) /\
    nect_ctor_tag (snd (apply_prog clo_tag c2 t3 ts tags fds main c)) = nect_ctor_tag c.
  Proof.
    assert (Hr : nect_ctor_tag (snd (register_tags clo_tag c2 t3 ts c)) = nect_ctor_tag c)
      by (destruct c; reflexivity).
    rewrite <- Hr. unfold apply_prog. apply keeps_after. intros u.
    apply keeps_bind; [ destruct tags; [ apply keeps_ret | apply keeps_second_entries ] | intros [w new] ].
    apply keeps_bind; [ apply keeps_make_apply1 | intros [ap1 d1] ].
    apply keeps_bind; [ apply keeps_make_apply2 | intros [ap2 d2] ].
    apply keeps_bind; [ apply keeps_fresh | intros s0 ].
    apply keeps_bind; [ apply keeps_sel_def | intros d3 ].
    apply keeps_bind; [ apply keeps_fresh | intros s1 ].
    apply keeps_bind; [ apply keeps_sel_def | intros d4 ]. apply keeps_ret.
  Qed.

  Lemma apply_prog_table tags fds main (c : comp_data) :
    cenv (snd (apply_prog clo_tag c2 t3 ts tags fds main c)) = cenv (snd (register_tags clo_tag c2 t3 ts c)).
  Proof. apply apply_prog_state. Qed.

  Lemma apply_n_state e (c : comp_data) :
    cenv (snd (apply_n clo_tag c2 t3 ts e c)) = cenv (snd (register_tags clo_tag c2 t3 ts c)) /\
    nect_ctor_tag (snd (apply_n clo_tag c2 t3 ts e c)) = nect_ctor_tag c.
  Proof. unfold apply_n. destruct e; apply apply_prog_state. Qed.

  (* After the pass, the table has the new constructor in the type of the closure
     constructor, and its other entries are unchanged *)
  Lemma apply_n_table e (c : comp_data) i1 :
    clo_tag <> c2 -> M.get clo_tag (cenv c) = Some i1 ->
    (forall t i, t <> c2 -> M.get t (cenv c) = Some i ->
            M.get t (cenv (snd (apply_n clo_tag c2 t3 ts e c))) = Some i) /\
    exists i2, M.get c2 (cenv (snd (apply_n clo_tag c2 t3 ts e c))) = Some i2 /\
          ctor_ind_tag i1 = ctor_ind_tag i2.
  Proof.
    intros Hneq Hclo.
    assert (Heq : cenv (snd (apply_n clo_tag c2 t3 ts e c)) = cenv (snd (register_tags clo_tag c2 t3 ts c))).
    { unfold apply_n. destruct e; apply apply_prog_table. }
    rewrite Heq. destruct c as [x ct it f tbl fenv names imap log]. simpl in Hclo.
    unfold register_tags. rewrite Hclo. simpl. split.
    - intros t i Ht Hg. rewrite M.gso by exact Ht. exact Hg.
    - eexists. split; [ apply M.gss | reflexivity ].
  Qed.

End Gen.


(** * The program with the generated blocks *)

Section Blocks.

  Context (cenv cenv' : ctor_env) (clo_tag c2 : ctor_tag) (t3 ts : fun_tag).

  Notation ap_val := (apply_rel.ap_val cenv cenv' clo_tag c2 t3).
  Notation ap_exp := (ap_exp' cenv cenv' ap_val).
  Notation ap_var_env := (apply_rel.ap_var_env cenv cenv' clo_tag c2 t3).

  Context (Hext : forall c i, M.get c cenv = Some i -> M.get c cenv' = Some i)
          (Hclo : M.get clo_tag cenv = None)
          (Hneq : clo_tag <> c2)
          (Hcc : exists i1 i2, M.get clo_tag cenv' = Some i1 /\ M.get c2 cenv' = Some i2 /\
                          ctor_ind_tag i1 = ctor_ind_tag i2).

  (* The second entries [new], the helpers [d1] and [d2] and the selectors [d3] and [d4],
     with names in consecutive ranges *)
  Context (fds : fundefs) (main : exp) (n0 n1 n2 n3 n4 n5 : positive).
  Context (w : M.t var) (new : fundefs) (ap1 : helpers) (d1 : fundefs)
          (ap2 : list (fun_tag * fun_tag * var)) (d2 d3 d4 : fundefs) (s0 s1 : var).

  Notation R := (rw clo_tag c2 t3 ts w ap1 ap2 s0 s1).
  Notation Rf := (rw_fds clo_tag c2 t3 ts w ap1 ap2 s0 s1).
  Notation X4 := (fundefs_append (Rf new) (Rf fds)).
  Notation X3 := (fundefs_append d4 X4).
  Notation X2 := (fundefs_append d3 X3).
  Notation X1 := (fundefs_append d2 X2).
  Notation B2 := (fundefs_append d1 X1).

  Context (Hws : well_scoped (Efun fds main))
          (Hold : forall z, bound_var (Efun fds main) z \/ occurs_free (Efun fds main) z -> (z < n0)%positive)
          (Hnew : entries_ok clo_tag t3 fds fds n0 n1 w new)
          (H12 : (n1 <= n2)%positive) (Hd1 : blk n1 n2 d1) (Hd1c : closed_blk (Empty_set _) d1)
          (Hnd1 : NoDup (names1 ap1))
          (Hap1 : forall t n h, List.In (t, (n, h)) ap1 ->
              exists f0 args0 cd en cd' en',
                find_def h d1 = Some (t, f0 :: args0, apply1_body clo_tag c2 t f0 args0 cd en cd' en') /\
                length args0 = n /\ NoDup (f0 :: args0) /\
                ~ List.In cd (f0 :: args0) /\ ~ List.In en (f0 :: args0) /\ cd <> en /\
                ~ List.In cd' (f0 :: args0) /\ ~ List.In en' (f0 :: args0) /\ cd' <> en')
          (H23 : (n2 <= n3)%positive) (Hd2 : blk n2 n3 d2)
          (Hd2c : closed_blk (fun z => exists t n, List.In (t, (n, z)) ap1) d2)
          (Hap2 : forall ta tb h, List.In (ta, tb, h) ap2 ->
              exists f0 a0 b0 cd en y cd2 en2 h1,
                find_def h d2 = Some (t3, [f0; a0; b0], apply2_body clo_tag c2 t3 ta tb f0 a0 b0 cd en y cd2 en2 h1) /\
                NoDup [f0; a0; b0; cd; en; y] /\ NoDup [f0; a0; b0; cd2; en2] /\
                List.In (tb, (1, h1)) ap1 /\ ~ List.In h1 [f0; a0; b0; cd; en; y])
          (H34 : (n3 <= n4)%positive) (Hd3 : blk n3 n4 d3) (Hd3c : closed_blk (Empty_set _) d3)
          (Hsel0 : exists f0 x x', find_def s0 d3 = Some (ts, [f0], sel_body clo_tag c2 0%N f0 x x'))
          (H45 : (n4 <= n5)%positive) (Hd4 : blk n4 n5 d4) (Hd4c : closed_blk (Empty_set _) d4)
          (Hsel1 : exists f0 x x', find_def s1 d4 = Some (ts, [f0], sel_body clo_tag c2 1%N f0 x x')).

  Lemma le01 : (n0 <= n1)%positive.
  Proof. exact (proj1 Hnew). Qed.

  Lemma new_blk : blk n0 n1 new.
  Proof. exact (proj1 (proj2 Hnew)). Qed.

  (* The names of the generated functions *)
  Definition HN (z : var) : Prop :=
    name_in_fundefs d1 z \/ name_in_fundefs d2 z \/ name_in_fundefs d3 z \/ name_in_fundefs d4 z \/
    name_in_fundefs new z.

  Lemma HN_fresh z : HN z -> rng n0 n5 z.
  Proof.
    pose proof le01 as H01. intros [Hz | [Hz | [Hz | [Hz | Hz]]]].
    - apply (blk_name _ _ _ _ Hd1) in Hz. unfold rng in *. lia.
    - apply (blk_name _ _ _ _ Hd2) in Hz. unfold rng in *. lia.
    - apply (blk_name _ _ _ _ Hd3) in Hz. unfold rng in *. lia.
    - apply (blk_name _ _ _ _ Hd4) in Hz. unfold rng in *. lia.
    - apply (blk_name _ _ _ _ new_blk) in Hz. unfold rng in *. lia.
  Qed.

  Lemma old_bound z : bound_var (Efun fds main) z -> (z < n0)%positive.
  Proof. intros Hz. apply Hold. now left. Qed.

  Lemma old_free z : occurs_free (Efun fds main) z -> (z < n0)%positive.
  Proof. intros Hz. apply Hold. now right. Qed.

  Lemma old_name z : name_in_fundefs fds z -> (z < n0)%positive.
  Proof. intros Hz. apply old_bound. apply Bound_Efun1. now apply name_in_fundefs_bound_var_fundefs. Qed.

  Lemma B2_names z : name_in_fundefs B2 z <-> HN z \/ name_in_fundefs fds z.
  Proof.
    rewrite !app_names. unfold HN. split.
    - intros [H | [H | [H | [H | [H | H]]]]]; try tauto.
      + apply rw_names_l in H. tauto.
      + apply rw_names_l in H. tauto.
    - intros [[H | [H | [H | [H | H]]]] | H]; try tauto.
      + do 4 right. left. now apply rw_names_r.
      + do 5 right. now apply rw_names_r.
  Qed.

  Lemma HN_ap1 t m h : assoc Pos.eqb t ap1 = Some (m, h) -> HN h.
  Proof.
    intros Ha. apply assoc_In in Ha. destruct (Hap1 _ _ _ Ha) as (? & ? & ? & ? & ? & ? & Hfd & _).
    left. eapply find_def_name_in_fundefs. exact Hfd.
  Qed.

  Lemma HN_ap2 (p : fun_tag * fun_tag) h : assoc eq_tag2 p ap2 = Some h -> HN h.
  Proof.
    destruct p as [ta tb]. intros Ha. apply assoc2_In in Ha.
    destruct (Hap2 _ _ _ Ha) as (? & ? & ? & ? & ? & ? & ? & ? & ? & Hfd & _).
    right. left. eapply find_def_name_in_fundefs. exact Hfd.
  Qed.

  Lemma HN_s0 : HN s0.
  Proof.
    destruct Hsel0 as (? & ? & ? & Hfd). right. right. left. eapply find_def_name_in_fundefs. exact Hfd.
  Qed.

  Lemma HN_s1 : HN s1.
  Proof.
    destruct Hsel1 as (? & ? & ? & Hfd). right. right. right. left. eapply find_def_name_in_fundefs. exact Hfd.
  Qed.

  Lemma HN_w g g2 : M.get g w = Some g2 -> HN g2.
  Proof.
    intros Hg. destruct Hnew as (_ & _ & _ & Hw).
    destruct (Hw _ _ Hg) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hfd & _).
    do 4 right. eapply find_def_name_in_fundefs. exact Hfd.
  Qed.

  Lemma syn_e e : syn clo_tag c2 t3 ts w ap1 ap2 s0 s1 HN e.
  Proof. apply rw_syn; [ exact HN_ap1 | exact HN_ap2 | exact HN_s0 | exact HN_s1 | exact HN_w ]. Qed.

  Lemma syn_B B : syn_fds clo_tag c2 t3 ts w ap1 ap2 s0 s1 HN B.
  Proof. apply rw_syn_fds; [ exact HN_ap1 | exact HN_ap2 | exact HN_s0 | exact HN_s1 | exact HN_w ]. Qed.

  (** ** Lookups in the block *)

  Ltac skip Hd :=
    rewrite find_skip;
    [| let Hc := fresh "Hc" in intros Hc; apply (blk_name _ _ _ _ Hd) in Hc; unfold rng in *; lia ].

  Lemma find_d1 h v : find_def h d1 = Some v -> find_def h B2 = Some v.
  Proof. apply find_app_l. Qed.

  Lemma find_d2 h v : find_def h d2 = Some v -> find_def h B2 = Some v.
  Proof.
    intros Hf. assert (Hr := blk_name _ _ _ _ Hd2 (find_def_name_in_fundefs _ _ _ Hf)).
    skip Hd1. now apply find_app_l.
  Qed.

  Lemma find_d3 h v : find_def h d3 = Some v -> find_def h B2 = Some v.
  Proof.
    intros Hf. assert (Hr := blk_name _ _ _ _ Hd3 (find_def_name_in_fundefs _ _ _ Hf)).
    skip Hd1. skip Hd2. now apply find_app_l.
  Qed.

  Lemma find_d4 h v : find_def h d4 = Some v -> find_def h B2 = Some v.
  Proof.
    intros Hf. assert (Hr := blk_name _ _ _ _ Hd4 (find_def_name_in_fundefs _ _ _ Hf)).
    skip Hd1. skip Hd2. skip Hd3. now apply find_app_l.
  Qed.

  Lemma find_new g t xs e : find_def g new = Some (t, xs, e) -> find_def g B2 = Some (t, xs, R e).
  Proof.
    intros Hf. assert (Hr := blk_name _ _ _ _ new_blk (find_def_name_in_fundefs _ _ _ Hf)).
    pose proof le01 as H01. skip Hd1. skip Hd2. skip Hd3. skip Hd4.
    apply find_app_l. rewrite rw_find_def, Hf. reflexivity.
  Qed.

  Lemma find_fds g t xs e : find_def g fds = Some (t, xs, e) -> find_def g B2 = Some (t, xs, R e).
  Proof.
    intros Hf. assert (Hr := old_name _ (find_def_name_in_fundefs _ _ _ Hf)).
    pose proof le01 as H01. skip Hd1. skip Hd2. skip Hd3. skip Hd4.
    rewrite find_skip; [ rewrite rw_find_def, Hf; reflexivity |].
    intros Hc. apply rw_names_l in Hc. apply (blk_name _ _ _ _ new_blk) in Hc. unfold rng in *. lia.
  Qed.

  (** ** The conditions on the source terms *)

  Lemma pre_ok e :
    unique_bindings e -> Disjoint _ (bound_var e) (occurs_free e) ->
    (forall z, bound_var e z -> (z < n0)%positive /\ ~ name_in_fundefs fds z) ->
    (forall z, occurs_free e z -> (z < n0)%positive) ->
    ap_pre fds B2 e.
  Proof.
    intros Hu Hd Hb Hf. split; [ exact Hu | split; [ exact Hd | split ] ].
    - constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (bound_var e) z, H2 : Ensembles.In _ (name_in_fundefs _) z |- _ =>
        destruct (Hb z H1) as [Hlt Hn]; apply B2_names in H2; destruct H2 as [H2 | H2];
        [ apply HN_fresh in H2; unfold rng in H2; lia | contradiction ] end.
    - constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (occurs_free e) z, H2 : Ensembles.In _ (_ \\ _) z |- _ =>
        apply Hf in H1; destruct H2 as [H2 Hn]; apply B2_names in H2; destruct H2 as [H2 | H2];
        [ apply HN_fresh in H2; unfold rng in H2; lia | contradiction ] end.
  Qed.

  Lemma ub_parts :
    unique_bindings main /\ unique_bindings_fundefs fds /\ Disjoint _ (bound_var main) (bound_var_fundefs fds).
  Proof. destruct Hws as [Hu _]. inv Hu. auto. Qed.

  Lemma pre_main : ap_pre fds B2 main.
  Proof.
    destruct ub_parts as (Hum & Huf & Hdm). destruct Hws as [_ Hdis].
    assert (Hbn : forall z, bound_var main z -> ~ name_in_fundefs fds z).
    { intros z Hz Hc. eapply Hdm. constructor; [ exact Hz | now apply name_in_fundefs_bound_var_fundefs ]. }
    apply pre_ok.
    - exact Hum.
    - constructor. intros z Hz. inv Hz. eapply Hdis. constructor; [ now apply Bound_Efun2 |].
      apply Free_Efun1; [ now apply Hbn | assumption ].
    - intros z Hz. split; [ apply old_bound; now apply Bound_Efun2 | now apply Hbn ].
    - intros z Hz. destruct (Decidable_name_in_fundefs fds) as [Hdec]. destruct (Hdec z) as [Hn | Hn];
        [ now apply old_name | apply old_free; now apply Free_Efun1 ].
  Qed.

  Lemma pre_body g t xs e :
    find_def g fds = Some (t, xs, e) ->
    ap_pre fds B2 e /\ Disjoint _ (FromList xs) (name_in_fundefs B2).
  Proof.
    intros Hfd. apply find_def_correct in Hfd.
    destruct ub_parts as (Hum & Huf & Hdm). destruct Hws as [_ Hdis].
    destruct (unique_bindings_fun_in_fundefs _ _ _ _ _ Hfd Huf) as (Hue & Hng & Hxg & Hdn & Hxn & Hbx & Hndx).
    assert (Hsub := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hfd).
    assert (Hbe : forall z, bound_var e z -> bound_var (Efun fds main) z).
    { intros z Hz. apply Bound_Efun1. apply Hsub. right. now right. }
    assert (Hxe : forall z, List.In z xs -> bound_var (Efun fds main) z).
    { intros z Hz. apply Bound_Efun1. apply Hsub. right. now left. }
    assert (Hfe : forall z, occurs_free e z ->
                       List.In z xs \/ name_in_fundefs fds z \/ occurs_free (Efun fds main) z).
    { intros z Hz. apply (occurs_free_in_fun _ _ _ _ _ Hfd) in Hz. inv Hz; [ now left |].
      match goal with H1 : Ensembles.In _ (_ :|: _) z |- _ => inv H1 end;
        [ right; now left | right; right; now apply Free_Efun2 ]. }
    split.
    - apply pre_ok.
      + exact Hue.
      + constructor. intros z Hz. inv Hz.
        match goal with H1 : Ensembles.In _ (bound_var e) z, H2 : Ensembles.In _ (occurs_free e) z |- _ =>
          destruct (Hfe z H2) as [Hx | [Hx | Hx]];
          [ eapply Hbx; constructor; [ exact H1 | exact Hx ]
          | eapply Hdn; constructor; [ exact H1 | exact Hx ]
          | eapply Hdis; constructor; [ apply Hbe; exact H1 | exact Hx ] ] end.
      + intros z Hz. split; [ apply old_bound; now apply Hbe |].
        intros Hc. eapply Hdn. constructor; [ exact Hz | exact Hc ].
      + intros z Hz. destruct (Hfe z Hz) as [Hx | [Hx | Hx]];
          [ apply old_bound; now apply Hxe | now apply old_name | now apply old_free ].
    - constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (FromList xs) z, H2 : Ensembles.In _ (name_in_fundefs _) z |- _ =>
        apply B2_names in H2; destruct H2 as [H2 | H2];
        [ apply HN_fresh in H2; assert (Hlt := old_bound z (Hxe z H1)); unfold rng in H2; lia
        | eapply Hxn; constructor; [ exact H1 | exact H2 ] ] end.
  Qed.

  Lemma Hw_sem g g2 :
    M.get g w = Some g2 ->
    exists t ht env2 a2 b2 y cd en xs body h hxs hbody,
      find_def g2 B2 = Some (t3, [env2; a2; b2],
                             R (Eletapp y g t [env2; a2]
                                        (Eproj cd clo_tag 0%N y
                                               (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2]))))) /\
      find_def g fds = Some (t, xs, body) /\ curry_target clo_tag body = Some h /\
      find_def h fds = Some (ht, hxs, hbody) /\
      NoDup [env2; a2; b2; y; cd; en] /\
      (forall z, List.In z [env2; a2; b2; y; cd; en] -> ~ name_in_fundefs B2 z).
  Proof.
    intros Hg. pose proof le01 as H01. destruct Hnew as (Hle & Hblk & Hcl & Hw).
    destruct (Hw _ _ Hg) as (t & ht & env2 & a2 & b2 & y & cd & en & xs & body & h & hxs & hbody
                             & Hf2 & Hin & Hcur & Hfh & Hnd).
    exists t, ht, env2, a2, b2, y, cd, en, xs, body, h, hxs, hbody.
    split; [ apply find_new; exact Hf2 |].
    split; [ apply find_def_complete; [ apply unique_bindings_fundefs_unique_functions; apply ub_parts | exact Hin ] |].
    split; [ exact Hcur |]. split; [ exact Hfh |]. split; [ exact Hnd |].
    intros z Hz Hc.
    assert (Hin2 := find_def_correct _ _ _ _ _ Hf2).
    destruct (unique_bindings_fun_in_fundefs _ _ _ _ _ Hin2 (proj1 Hblk)) as (_ & _ & _ & Hdn & Hxn & _).
    assert (Hz' : List.In z [env2; a2; b2] \/ bound_var (entry_body clo_tag g t ht env2 a2 b2 y cd en) z).
    { unfold entry_body. simpl in Hz. destruct Hz as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];
        [ left; simpl; tauto | left; simpl; tauto | left; simpl; tauto | right | right | right ]; eauto 6. }
    assert (Hbz : bound_var_fundefs new z).
    { apply (fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hin2). right.
      destruct Hz' as [Hz' | Hz']; [ now left | now right ]. }
    assert (Hr := proj2 Hblk z Hbz).
    apply B2_names in Hc. destruct Hc as [[Hc | [Hc | [Hc | [Hc | Hc]]]] | Hc].
    - apply (blk_name _ _ _ _ Hd1) in Hc. unfold rng in *. lia.
    - apply (blk_name _ _ _ _ Hd2) in Hc. unfold rng in *. lia.
    - apply (blk_name _ _ _ _ Hd3) in Hc. unfold rng in *. lia.
    - apply (blk_name _ _ _ _ Hd4) in Hc. unfold rng in *. lia.
    - destruct Hz' as [Hz' | Hz']; [ eapply Hxn | eapply Hdn ]; constructor; eassumption.
    - apply old_name in Hc. unfold rng in *. lia.
  Qed.

  (** ** The names of the target *)

  Lemma B2_fv z : occurs_free_fundefs B2 z -> occurs_free_fundefs fds z.
  Proof.
    intros Hz. destruct (fv_fundefs_inv _ _ Hz) as (f & t & xs & e & Hin & Hfv & Hxs & Hn).
    assert (HnHN : ~ HN z) by (intros Hc; apply Hn; apply B2_names; now left).
    assert (Hnf : ~ name_in_fundefs fds z) by (intros Hc; apply Hn; apply B2_names; now right).
    apply app_fun_in in Hin. destruct Hin as [Hin | Hin].
    { destruct (Hd1c _ _ _ _ Hin z Hfv) as [Hc | Hc]; [ contradiction | inv Hc ]. }
    apply app_fun_in in Hin. destruct Hin as [Hin | Hin].
    { destruct (Hd2c _ _ _ _ Hin z Hfv) as [Hc | (t' & n' & Hc)]; [ contradiction |].
      exfalso. apply HnHN. destruct (Hap1 _ _ _ Hc) as (? & ? & ? & ? & ? & ? & Hfd & _).
      left. eapply find_def_name_in_fundefs. exact Hfd. }
    apply app_fun_in in Hin. destruct Hin as [Hin | Hin].
    { destruct (Hd3c _ _ _ _ Hin z Hfv) as [Hc | Hc]; [ contradiction | inv Hc ]. }
    apply app_fun_in in Hin. destruct Hin as [Hin | Hin].
    { destruct (Hd4c _ _ _ _ Hin z Hfv) as [Hc | Hc]; [ contradiction | inv Hc ]. }
    apply app_fun_in in Hin. destruct Hin as [Hin | Hin].
    - apply rw_fun_in in Hin. destruct Hin as (e0 & -> & Hin).
      destruct (syn_e e0) as (_ & _ & Hf). assert (Hx := Hf z Hfv). inv Hx.
      + destruct Hnew as (_ & _ & Hcl & _).
        match goal with H1 : Ensembles.In _ (occurs_free e0) z |- _ =>
                        destruct (Hcl _ _ _ _ Hin z H1) as [Hc | Hc]; contradiction end.
      + exfalso. apply HnHN. assumption.
    - apply rw_fun_in in Hin. destruct Hin as (e0 & -> & Hin).
      destruct (syn_e e0) as (_ & _ & Hf). assert (Hx := Hf z Hfv). inv Hx.
      + match goal with H1 : Ensembles.In _ (occurs_free e0) z |- _ =>
                        apply (occurs_free_in_fun _ _ _ _ _ Hin) in H1; inv H1 end; [ contradiction |].
        match goal with H1 : Ensembles.In _ (_ :|: _) z |- _ => inv H1 end; [ contradiction | assumption ].
      + exfalso. apply HnHN. assumption.
  Qed.

  Definition BV : Ensemble var :=
    rng n1 n2 :|: (rng n2 n3 :|: (rng n3 n4 :|: (rng n4 n5 :|: (rng n0 n1 :|: bound_var_fundefs fds)))).

  Ltac dj Hof :=
    constructor; let z := fresh "z" in let Hz := fresh "Hz" in intros z Hz; inv Hz;
    repeat match goal with
           | H : Ensembles.In _ (_ :|: _) _ |- _ => inv H
           end;
    repeat match goal with
           | H : Ensembles.In _ (bound_var_fundefs fds) _ |- _ => apply Hof in H
           end;
    unfold Ensembles.In, rng in *; lia.

  Lemma B2_ub : unique_bindings_fundefs B2 /\ bound_var_fundefs B2 \subset BV.
  Proof.
    pose proof le01 as H01. destruct ub_parts as (Hum & Huf & Hdm).
    destruct new_blk as [Hun Hrn]. destruct (syn_B new) as (Hbn & Hunn & _).
    destruct (syn_B fds) as (Hbf & Huff & _).
    assert (Hof : forall z, bound_var_fundefs fds z -> (z < n0)%positive)
      by (intros z Hz; apply old_bound; now apply Bound_Efun1).
    assert (A4 : unique_bindings_fundefs X4 /\ bound_var_fundefs X4 \subset rng n0 n1 :|: bound_var_fundefs fds).
    { apply ub_app; [ now apply Hunn | intros z Hz; apply Hrn; now apply Hbn | now apply Huff | exact Hbf |].
      dj Hof. }
    assert (A3 : unique_bindings_fundefs X3 /\
                 bound_var_fundefs X3 \subset rng n4 n5 :|: (rng n0 n1 :|: bound_var_fundefs fds)).
    { apply ub_app; [ exact (proj1 Hd4) | exact (proj2 Hd4) | exact (proj1 A4) | exact (proj2 A4) |]. dj Hof. }
    assert (A2 : unique_bindings_fundefs X2 /\
                 bound_var_fundefs X2 \subset rng n3 n4 :|: (rng n4 n5 :|: (rng n0 n1 :|: bound_var_fundefs fds))).
    { apply ub_app; [ exact (proj1 Hd3) | exact (proj2 Hd3) | exact (proj1 A3) | exact (proj2 A3) |]. dj Hof. }
    assert (A1 : unique_bindings_fundefs X1 /\
                 bound_var_fundefs X1 \subset
                   rng n2 n3 :|: (rng n3 n4 :|: (rng n4 n5 :|: (rng n0 n1 :|: bound_var_fundefs fds)))).
    { apply ub_app; [ exact (proj1 Hd2) | exact (proj2 Hd2) | exact (proj1 A2) | exact (proj2 A2) |]. dj Hof. }
    unfold BV. apply ub_app; [ exact (proj1 Hd1) | exact (proj2 Hd1) | exact (proj1 A1) | exact (proj2 A1) |].
    dj Hof.
  Qed.

  Lemma out_ok :
    well_scoped (Efun B2 (R main)) /\
    occurs_free (Efun B2 (R main)) \subset occurs_free (Efun fds main) /\
    (forall z, bound_var (Efun B2 (R main)) z -> bound_var (Efun fds main) z \/ rng n0 n5 z).
  Proof.
    pose proof le01 as H01. destruct ub_parts as (Hum & Huf & Hdm). destruct Hws as [_ Hdis].
    destruct B2_ub as [HuB HbB]. destruct (syn_e main) as (Hbm & Hum' & Hfm).
    assert (Hbv : forall z, bound_var_fundefs B2 z -> bound_var_fundefs fds z \/ rng n0 n5 z).
    { intros z Hz. apply HbB in Hz. unfold BV in Hz.
      repeat match goal with H : Ensembles.In _ (_ :|: _) _ |- _ => inv H end;
        try (now left); right; unfold Ensembles.In, rng in *; lia. }
    assert (Hfv : occurs_free (Efun B2 (R main)) \subset occurs_free (Efun fds main)).
    { intros z Hz. inv Hz.
      - match goal with H1 : occurs_free (R main) z |- _ => assert (Hx := Hfm z H1) end. inv Hx.
        + apply Free_Efun1; [| assumption ].
          intros Hc. match goal with Hn : ~ name_in_fundefs _ z |- _ => apply Hn end. apply B2_names. now right.
        + exfalso. match goal with Hn : ~ name_in_fundefs _ z |- _ => apply Hn end. apply B2_names. now left.
      - apply Free_Efun2. now apply B2_fv. }
    assert (Hbd : forall z, bound_var (Efun B2 (R main)) z -> bound_var (Efun fds main) z \/ rng n0 n5 z).
    { intros z Hz. inv Hz.
      - match goal with H1 : bound_var_fundefs _ z |- _ => destruct (Hbv z H1) as [Hc | Hc] end;
          [ left; now apply Bound_Efun1 | now right ].
      - left. apply Bound_Efun2. now apply Hbm. }
    split; [| split; [ exact Hfv | exact Hbd ] ].
    split.
    - constructor; [ now apply Hum' | exact HuB |].
      constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (bound_var (R main)) z, H2 : Ensembles.In _ (bound_var_fundefs _) z |- _ =>
        apply Hbm in H1; destruct (Hbv z H2) as [Hc | Hc];
        [ eapply Hdm; constructor; [ exact H1 | exact Hc ]
        | assert (Hlt := old_bound z (Bound_Efun2 _ _ _ H1)); unfold rng in Hc; lia ] end.
    - constructor. intros z Hz. inv Hz.
      match goal with H1 : Ensembles.In _ (bound_var (Efun _ _)) z, H2 : Ensembles.In _ (occurs_free (Efun _ _)) z |- _ =>
        apply Hfv in H2; destruct (Hbd z H1) as [Hc | Hc];
        [ eapply Hdis; constructor; [ exact Hc | exact H2 ]
        | assert (Hlt := old_free z H2); unfold rng in Hc; lia ] end.
  Qed.

  (** ** The two programs are related *)

  Lemma blocks_sem K rho1 rho2 :
    (forall z, occurs_free (Efun fds main) z -> ap_var_env K rho1 rho2 z z) ->
    binding_in_map (occurs_free (Efun fds main)) rho1 ->
    ap_exp K (main, def_funs fds fds rho1 rho1) (R main, def_funs B2 B2 rho2 rho2).
  Proof.
    intros Hvar Hbind.
    assert (Hfree : forall z, (occurs_free_fundefs fds :|: (occurs_free main \\ name_in_fundefs fds)) z ->
                         occurs_free (Efun fds main) z).
    { intros z Hz. inv Hz; [ now apply Free_Efun2 |].
      match goal with H1 : Ensembles.In _ (_ \\ _) z |- _ => destruct H1 as [H1 Hn] end. now apply Free_Efun1. }
    eapply ap_top with (B1 := fds) (w := w) (ap1 := ap1) (ap2 := ap2) (sel0 := s0) (sel1 := s1) (ts := ts).
    - exact Hext.
    - exact Hclo.
    - exact Hneq.
    - exact Hcc.
    - intros g Hg. apply B2_names. now right.
    - exact Hnd1.
    - intros t n h Hin. destruct (Hap1 _ _ _ Hin) as (f0 & args0 & cd & en & cd' & en' & Hfd & Hrest).
      exists f0, args0, cd, en, cd', en'. split; [ now apply find_d1 | exact Hrest ].
    - intros ta tb h Hin. destruct (Hap2 _ _ _ Hin) as (f0 & a0 & b0 & cd & en & y & cd2 & en2 & h1 & Hfd & Hrest).
      exists f0, a0, b0, cd, en, y, cd2, en2, h1. split; [ now apply find_d2 | exact Hrest ].
    - destruct Hsel0 as (f0 & x & x' & Hfd). exists f0, x, x'. now apply find_d3.
    - destruct Hsel1 as (f0 & x & x' & Hfd). exists f0, x, x'. now apply find_d4.
    - intros g t xs e Hfd. now apply find_fds.
    - exact pre_body.
    - exact Hw_sem.
    - intros t n h Hin Hc. destruct (Hap1 _ _ _ Hin) as (? & ? & ? & ? & ? & ? & Hfd & _).
      apply find_def_name_in_fundefs in Hfd. apply (blk_name _ _ _ _ Hd1) in Hfd. apply old_name in Hc.
      pose proof le01. unfold rng in *. lia.
    - exact pre_main.
    - intros z Hz. apply Hvar. now apply Hfree.
    - intros z Hz. apply Hbind. now apply Hfree.
  Qed.

End Blocks.


(** * The pass *)

Section Top.

  Context (cenv cenv' : ctor_env) (clo_tag c2 : ctor_tag) (t3 ts : fun_tag).

  Notation ap_val := (apply_rel.ap_val cenv cenv' clo_tag c2 t3).
  Notation ap_exp := (ap_exp' cenv cenv' ap_val).
  Notation ap_exp_a := (apply_rel.ap_exp_a cenv cenv' clo_tag c2 t3).
  Notation ap_var_env := (apply_rel.ap_var_env cenv cenv' clo_tag c2 t3).

  Context (Hext : forall c i, M.get c cenv = Some i -> M.get c cenv' = Some i)
          (Hclo : M.get clo_tag cenv = None)
          (Hneq : clo_tag <> c2)
          (Hcc : exists i1 i2, M.get clo_tag cenv' = Some i1 /\ M.get c2 cenv' = Some i2 /\
                          ctor_ind_tag i1 = ctor_ind_tag i2).

  Lemma all_pairs_In {A B} (l : list A) (l' : list B) x y :
    List.In (x, y) (all_pairs l l') -> List.In x l /\ List.In y l'.
  Proof.
    induction l as [| a l IH]; simpl; intros Hin; [ destruct Hin |].
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - apply in_map_iff in Hin. destruct Hin as (y' & Heq & Hin). inv Heq. split; [ now left | assumption ].
    - destruct (IH Hin). split; [ now right | assumption ].
  Qed.

  Lemma bind_eq {A B} (m : St A) (f : A -> St B) c a c' : m c = (a, c') -> bind m f c = f a c'.
  Proof. unfold bind. intros ->. reflexivity. Qed.

  Lemma max_var_lt e n :
    (forall z, bound_var e z \/ occurs_free e z -> (z < n)%positive) -> (max_var e 1 < n)%positive.
  Proof. intros H. apply H. destruct (max_var_subset e); [ now left | now right ]. Qed.

  Lemma apply_prog_spec tags fds main (c : comp_data) :
    well_scoped (Efun fds main) -> (max_var (Efun fds main) 1 < next_var c)%positive ->
    exists B2 main' c',
      apply_prog clo_tag c2 t3 ts tags fds main c = (Efun B2 main', c') /\
      well_scoped (Efun B2 main') /\
      occurs_free (Efun B2 main') \subset occurs_free (Efun fds main) /\
      (max_var (Efun B2 main') 1 < next_var c')%positive /\
      (forall z, bound_var (Efun B2 main') z -> bound_var (Efun fds main) z \/ rng (next_var c) (next_var c') z) /\
      (next_var c <= next_var c')%positive /\
      forall K rho1 rho2,
        (forall z, occurs_free (Efun fds main) z -> ap_var_env K rho1 rho2 z z) ->
        binding_in_map (occurs_free (Efun fds main)) rho1 ->
        ap_exp K (main, def_funs fds fds rho1 rho1) (main', def_funs B2 B2 rho2 rho2).
  Proof.
    intros Hws Hmax.
    assert (Hold : forall z, bound_var (Efun fds main) z \/ occurs_free (Efun fds main) z ->
                        (z < next_var c)%positive).
    { intros z [Hz | Hz];
        [ apply (bound_var_leq_max_var _ _ 1%positive) in Hz
        | apply (occurs_free_leq_max_var _ _ 1%positive) in Hz ]; lia. }
    (* the steps of the pass *)
    assert (H0 := register_tags_next clo_tag c2 t3 ts c).
    destruct (register_tags clo_tag c2 t3 ts c) as [[] c0] eqn:Hreg. simpl in H0.
    destruct (entries_spec clo_tag t3 tags fds c0) as (w & new & c1 & Hent & Hnew). rewrite H0 in Hnew.
    destruct (make_apply1_spec clo_tag c2 (site_tags_fds clo_tag new tags) c1)
      as (ap1 & d1 & c2' & Hm1 & H12 & Hd1 & Hd1c & Hnd1 & Hap1).
    set (one := List.filter (fun p : fun_tag * (nat * var) => Nat.eqb (fst (snd p)) 1) ap1) in *.
    assert (Hone : forall q, List.In q one -> List.In q ap1 /\ fst (snd q) = 1).
    { intros q Hq. apply filter_In in Hq. destruct Hq as [Hq Heq]. split; [ exact Hq | now apply Nat.eqb_eq ]. }
    destruct (make_apply2_spec clo_tag c2 t3 (all_pairs one one) c2')
      as (ap2 & d2 & c3 & Hm2 & H23 & Hd2 & Hd2c & Hap2).
    { intros p q Hin. apply all_pairs_In in Hin. destruct Hin as [_ Hq]. apply Hone in Hq. destruct Hq as [Hq _].
      destruct q as [tb [nb hb]]. destruct (Hap1 _ _ _ Hq) as (? & ? & ? & ? & ? & ? & Hfd & _).
      apply find_def_name_in_fundefs in Hfd. apply (blk_name _ _ _ _ Hd1) in Hfd. destruct Hfd. assumption. }
    destruct (fresh_spec "sel"%bs c3) as [Hs0 Hs0n].
    destruct (fresh "sel"%bs c3) as [s0 c4] eqn:Hf0. simpl in Hs0, Hs0n. subst s0.
    destruct (sel_def_spec clo_tag c2 ts 0%N (next_var c3) c4) as [Hd3 Hd3n].
    destruct (sel_def clo_tag c2 ts 0%N (next_var c3) c4) as [d3 c5] eqn:Hsd0. simpl in Hd3, Hd3n.
    destruct (fresh_spec "sel"%bs c5) as [Hs1 Hs1n].
    destruct (fresh "sel"%bs c5) as [s1 c6] eqn:Hf1. simpl in Hs1, Hs1n. subst s1.
    destruct (sel_def_spec clo_tag c2 ts 1%N (next_var c5) c6) as [Hd4 Hd4n].
    destruct (sel_def clo_tag c2 ts 1%N (next_var c5) c6) as [d4 c7] eqn:Hsd1. simpl in Hd4, Hd4n.
    eexists _, _, c7. split.
    { unfold apply_prog.
      rewrite (bind_eq _ _ _ _ _ Hreg). rewrite (bind_eq _ _ _ _ _ Hent). cbv beta iota.
      rewrite (bind_eq _ _ _ _ _ Hm1). cbv beta iota zeta. fold one.
      rewrite (bind_eq _ _ _ _ _ Hm2). cbv beta iota.
      rewrite (bind_eq _ _ _ _ _ Hf0). rewrite (bind_eq _ _ _ _ _ Hsd0).
      rewrite (bind_eq _ _ _ _ _ Hf1). rewrite (bind_eq _ _ _ _ _ Hsd1). reflexivity. }
    (* the facts about the blocks *)
    assert (H34 : (next_var c3 <= next_var c5)%positive) by lia.
    assert (H45 : (next_var c5 <= next_var c7)%positive) by lia.
    assert (Hb3 : blk (next_var c3) (next_var c5) d3 /\ closed_blk (Empty_set _) d3).
    { subst d3. apply sel_blk; unfold rng; lia. }
    assert (Hb4 : blk (next_var c5) (next_var c7) d4 /\ closed_blk (Empty_set _) d4).
    { subst d4. apply sel_blk; unfold rng; lia. }
    destruct Hb3 as [Hb3 Hb3c]. destruct Hb4 as [Hb4 Hb4c].
    assert (Hsel0 : exists f0 x x', find_def (next_var c3) d3 = Some (ts, [f0], sel_body clo_tag c2 0%N f0 x x')).
    { subst d3. do 3 eexists. apply find_def_head. }
    assert (Hsel1 : exists f0 x x', find_def (next_var c5) d4 = Some (ts, [f0], sel_body clo_tag c2 1%N f0 x x')).
    { subst d4. do 3 eexists. apply find_def_head. }
    assert (Hd2c' : closed_blk (fun z => exists t n, List.In (t, (n, z)) ap1) d2).
    { eapply closed_blk_mon; [ exact Hd2c |]. intros z (p & q & Hin & ->).
      apply all_pairs_In in Hin. destruct Hin as [_ Hq]. apply Hone in Hq. destruct Hq as [Hq _].
      destruct q as [tb [nb hb]]. exists tb, nb. exact Hq. }
    assert (Hap2' : forall ta tb h, List.In (ta, tb, h) ap2 ->
              exists f0 a0 b0 cd en y cd2 en2 h1,
                find_def h d2 = Some (t3, [f0; a0; b0], apply2_body clo_tag c2 t3 ta tb f0 a0 b0 cd en y cd2 en2 h1) /\
                NoDup [f0; a0; b0; cd; en; y] /\ NoDup [f0; a0; b0; cd2; en2] /\
                List.In (tb, (1, h1)) ap1 /\ ~ List.In h1 [f0; a0; b0; cd; en; y]).
    { intros ta tb h Hin.
      destruct (Hap2 _ _ _ Hin) as (f0 & a0 & b0 & cd & en & y & cd2 & en2 & x & n1 & h1 & Hfd & Hn1 & Hn2 & Hp & Hni).
      exists f0, a0, b0, cd, en, y, cd2, en2, h1.
      split; [ exact Hfd | split; [ exact Hn1 | split; [ exact Hn2 | split; [| exact Hni ] ] ] ].
      apply all_pairs_In in Hp. destruct Hp as [_ Hq]. apply Hone in Hq. destruct Hq as [Hq Heq].
      simpl in Heq. subst n1. exact Hq. }
    clear Hd3 Hd4 Hreg Hent Hm1 Hm2 Hf0 Hf1 Hsd0 Hsd1 Hap2 Hd2c.
    edestruct (out_ok clo_tag c2 t3 ts Hneq fds main (next_var c) (next_var c1) (next_var c2') (next_var c3)
                      (next_var c5) (next_var c7) w new ap1 d1 ap2 d2 d3 d4 (next_var c3) (next_var c5))
      as (Hwso & Hfvo & Hbvo); try eassumption.
    split; [ exact Hwso |]. split; [ exact Hfvo |]. split.
    - apply max_var_lt. intros z [Hz | Hz].
      + destruct (Hbvo z Hz) as [Hb | Hb].
        * assert (Hlt := Hold z (or_introl Hb)). destruct Hnew as [Hle _]. lia.
        * unfold rng in Hb. lia.
      + apply Hfvo in Hz. assert (Hlt := Hold z (or_intror Hz)). destruct Hnew as [Hle _]. lia.
    - split; [ exact Hbvo |]. split; [ destruct Hnew as [Hle _]; lia |].
      intros K rho1 rho2 Hvar Hbind.
      eapply (blocks_sem cenv cenv' clo_tag c2 t3 ts Hext Hclo Hneq Hcc fds main (next_var c) (next_var c1)
                         (next_var c2') (next_var c3) (next_var c5) (next_var c7));
        try eassumption.
  Qed.

  (* What the pass guarantees: scoping, fresh names, and the two programs are related *)
  Definition apply_spec (e : exp) (c : comp_data) (r : exp * comp_data) : Prop :=
    well_scoped (fst r) /\
    occurs_free (fst r) \subset occurs_free e /\
    (max_var (fst r) 1 < next_var (snd r))%positive /\
    (forall z, bound_var (fst r) z -> bound_var e z \/ rng (next_var c) (next_var (snd r)) z) /\
    (next_var c <= next_var (snd r))%positive /\
    forall k rho1 rho2,
      (forall z, occurs_free e z -> ap_var_env k rho1 rho2 z z) ->
      binding_in_map (occurs_free e) rho1 ->
      ap_exp k (e, rho1) (fst r, rho2).

  (* A program that is not a block of functions *)
  Lemma apply_prog_nil tags e (c : comp_data) :
    well_scoped e -> (max_var e 1 < next_var c)%positive ->
    apply_spec e c (apply_prog clo_tag c2 t3 ts tags Fnil e c).
  Proof.
    intros Hws Hmax.
    assert (Hfv : forall z, occurs_free (Efun Fnil e) z <-> occurs_free e z).
    { intros z. split; intros Hz.
      - inv Hz; [ assumption |]. match goal with H1 : occurs_free_fundefs Fnil z |- _ => inv H1 end.
      - apply Free_Efun1; [ intros Hc; inv Hc | exact Hz ]. }
    assert (Hws' : well_scoped (Efun Fnil e)).
    { destruct Hws as [Hu Hd]. split.
      - constructor; [ exact Hu | constructor |]. constructor. intros z Hz. inv Hz.
        match goal with H1 : Ensembles.In _ (bound_var_fundefs Fnil) z |- _ => inv H1 end.
      - constructor. intros z Hz. inv Hz.
        match goal with H1 : Ensembles.In _ (bound_var (Efun Fnil e)) z |- _ => inv H1 end.
        + match goal with H1 : bound_var_fundefs Fnil z |- _ => inv H1 end.
        + eapply Hd. constructor; [ eassumption |]. now apply Hfv. }
    destruct (apply_prog_spec tags Fnil e c Hws' Hmax)
      as (B2 & main' & c' & Heq & Hws2 & Hfv2 & Hmax2 & Hbv2 & Hle2 & Hsem).
    rewrite Heq. split; [ exact Hws2 |].
    split; [| split; [ exact Hmax2 | split; [| split; [ exact Hle2 |] ] ] ].
    - intros z Hz. apply Hfv. now apply Hfv2.
    - intros z Hz. destruct (Hbv2 z Hz) as [Hb | Hb]; [ left | right; exact Hb ].
      inv Hb; [ exfalso; match goal with H1 : context [bound_var_fundefs Fnil] |- _ => inv H1 end
              | assumption ].
    - intros k rho1 rho2 Hvar Hbind. cbn [fst].
      apply ap_exp_a_0. eapply ap_exp_a_weaken with (n := 0 + 1); [| lia ]. apply a_tgt_fun. apply ap_exp_a_0.
      apply (Hsem k rho1 rho2).
      + intros z Hz. apply Hvar. now apply Hfv.
      + intros z Hz. apply Hbind. now apply Hfv.
  Qed.

  Theorem apply_n_correct_top e (c : comp_data) :
    well_scoped e -> (max_var e 1 < next_var c)%positive ->
    apply_spec e c (apply_n clo_tag c2 t3 ts e c).
  Proof.
    intros Hws Hmax. unfold apply_n. destruct e; try (now apply apply_prog_nil).
    destruct (apply_prog_spec (site_tags clo_tag (Efun f e) []) f e c Hws Hmax)
      as (B2 & main' & c' & Heq & Hws2 & Hfv2 & Hmax2 & Hbv2 & Hle2 & Hsem).
    rewrite Heq. split; [ exact Hws2 |]. split; [ exact Hfv2 |]. split; [ exact Hmax2 |].
    split; [ exact Hbv2 |]. split; [ exact Hle2 |].
    intros k rho1 rho2 Hvar Hbind. cbn [fst]. apply ap_exp_fun_compat. intros Hlt.
    apply Hsem; [| exact Hbind ].
    intros z Hz. eapply ap_var_env_mono; [ apply Hvar; exact Hz | lia ].
  Qed.

End Top.
