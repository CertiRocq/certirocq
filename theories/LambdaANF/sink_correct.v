(* Correctness of [sink] *)

From Stdlib Require Import Lists.List NArith.BinNat PArith.BinPos micromega.Lia
     Sets.Ensembles Relations.Relations Arith Bool.Bool Logic.Classical_Prop.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.Ensembles_util
        LambdaANF.List_util LambdaANF.tactics LambdaANF.map_util LambdaANF.set_util
        LambdaANF.functions LambdaANF.term_util LambdaANF.algebra
        LambdaANF.logical_relations LambdaANF.bounds LambdaANF.div_bound
        LambdaANF.merge_dup_funs LambdaANF.merge_dup_funs_correct
        LambdaANF.case_inline LambdaANF.case_inline_correct.
Require Import LambdaANF.eta_rec.

Import ListNotations.

Close Scope Z_scope.
Local Open Scope alg_scope.


(** * The height of a value *)

Fixpoint vheight (v : val) : nat :=
  match v with
  | Vconstr _ vs =>
    S ((fix go (l : list val) : nat :=
          match l with
          | [] => 0
          | v :: l' => Nat.max (vheight v) (go l')
          end) vs)
  | _ => 0
  end.

(* A field is lower than its constructor *)
Lemma vheight_nthN c vs n v : nthN vs n = Some v -> vheight v < vheight (Vconstr c vs).
Proof.
  intros H. apply nthN_In in H. cbn [vheight].
  induction vs as [| w vs IH]; [ destruct H |].
  destruct H as [-> | H]; [ lia | specialize (IH H); lia ].
Qed.

Lemma mem_In x l : mem x l = true -> List.In x l.
Proof.
  unfold mem. intros H. apply existsb_exists in H. destruct H as [y [Hin Heq]].
  apply Pos.eqb_eq in Heq. now subst.
Qed.

Lemma get_list_nth {A} (rho : M.t A) ys vs p y :
  get_list ys rho = Some vs -> nth_error ys p = Some y -> M.get y rho = nth_error vs p.
Proof.
  revert vs p. induction ys as [| y0 ys IH]; intros vs p Hg Hn; [ destruct p; discriminate |].
  simpl in Hg. destruct (M.get y0 rho) as [v |] eqn:Hy; [| discriminate ].
  destruct (get_list ys rho) as [vs' |] eqn:Hys; [| discriminate ]. inv Hg.
  destruct p; simpl in *; [ inv Hn; assumption | eauto ].
Qed.

Lemma find_dec_spec f e : forall rest i,
    find_dec f i e rest = true ->
    exists j x, nth_error rest j = Some x /\ dec_spine f (i + j) x [] e = true.
Proof.
  induction rest as [| x rest IH]; simpl; intros i H; [ discriminate |].
  apply orb_prop in H. destruct H as [H | H].
  - exists 0, x. split; [ reflexivity |]. now rewrite Nat.add_0_r.
  - destruct (IH _ H) as (j & y & Hn & Hd). exists (S j), y. split; [ exact Hn |].
    now rewrite Nat.add_succ_r.
Qed.


(** * A function that only calls itself on a strict part of a parameter does not run forever *)

Section Bounded.

  Context (cenv : ctor_env).

  Notation bsf := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation bs := (@bstep cenv nat fuel_res (nat * nat) trace_res).
  Notation div := (@diverge cenv nat fuel_res (nat * nat) trace_res).

  (* [a] is the value of the parameter [x]. The variables of [subs] hold lower values. *)
  Lemma spine_not_div rhoc B f t xs body i x a :
    find_def f B = Some (t, xs, body) ->
    nth_error xs i = Some x ->
    (forall vs rho' a', set_lists xs vs (def_funs B B rhoc rhoc) = Some rho' ->
                   nth_error vs i = Some a' -> vheight a' < vheight a -> ~ div rho' body) ->
    forall e rho subs,
      dec_spine f i x subs e = true ->
      M.get f rho = Some (Vfun rhoc B f) ->
      M.get x rho = Some a ->
      (forall z, List.In z subs -> exists v, M.get z rho = Some v /\ vheight v < vheight a) ->
      ~ bound_var e f -> ~ bound_var e x -> (forall z, List.In z subs -> ~ bound_var e z) ->
      unique_bindings e ->
      ~ div rho e.
  Proof.
    intros Hfd Hx IH e.
    (* the argument of a recursive call is lower *)
    assert (Hcall : forall rho subs g ys vs rho'',
               Pos.eqb g f = true -> mem (nth i ys g) subs = true ->
               (forall z, List.In z subs -> exists v, M.get z rho = Some v /\ vheight v < vheight a) ->
               get_list ys rho = Some vs ->
               set_lists xs vs (def_funs B B rhoc rhoc) = Some rho'' ->
               ~ div rho'' body).
    { intros rho subs g ys vs rho'' Hg Hm Hsubs Hl Hs.
      assert (Hlen1 := set_lists_length_eq _ _ _ _ Hs).
      assert (Hlen2 := get_list_length_eq _ _ _ Hl).
      assert (Hi : i < length ys).
      { assert (Hix : i < length xs) by (apply nth_error_Some; congruence).
        eapply Nat.lt_le_trans; [ exact Hix |].
        apply Nat.eq_le_incl. exact (eq_trans Hlen1 (eq_sym Hlen2)). }
      destruct (nth_error ys i) as [yi |] eqn:Hyi; [| apply nth_error_None in Hyi; lia ].
      rewrite (nth_error_nth _ _ g Hyi) in Hm. apply mem_In in Hm.
      destruct (Hsubs yi Hm) as (vi & Hgi & Hlt).
      rewrite (get_list_nth _ _ _ _ _ Hl Hyi) in Hgi.
      eapply IH; eassumption. }
    induction e using exp_ind'; intros rho subs Hdec Hf Hxa Hsubs Hbf Hbx Hbs Hub Hd.
    - (* Econstr *)
      simpl in Hdec. destruct (div_run cenv _ _ Hd 0) as [tr Hb]. inv Hb. inv Hub.
      eapply IHe; [ exact Hdec | | | | | | | assumption | eapply div_constr; eassumption ].
      + rewrite M.gso; [ exact Hf |]. intros Heq. apply Hbf. rewrite Heq. now constructor.
      + rewrite M.gso; [ exact Hxa |]. intros Heq. apply Hbx. rewrite Heq. now constructor.
      + intros z Hz. rewrite M.gso; [ now apply Hsubs |].
        intros Heq. eapply Hbs; [ exact Hz |]. rewrite Heq. now constructor.
      + intros Hc. apply Hbf. now constructor.
      + intros Hc. apply Hbx. now constructor.
      + intros z Hz Hc. eapply Hbs; [ exact Hz | now constructor ].
    - (* Ecase [] *)
      destruct (div_run cenv _ _ Hd 0) as [tr Hb]. inv Hb.
      match goal with H : find_tag_nth [] _ _ _ |- _ => inv H end.
    - (* Ecase *)
      simpl in Hdec. apply andb_prop in Hdec. destruct Hdec as [Hd1 Hd2].
      destruct (div_run cenv _ _ Hd 0) as [tr Hb]. inv Hb. inv Hub.
      match goal with H : find_tag_nth _ _ _ _ |- _ => assert (Hfind := H); inv H end.
      + eapply IHe; [ exact Hd1 | exact Hf | exact Hxa | exact Hsubs | | | | assumption
                      | eapply div_case; eassumption ].
        * intros Hc. apply Hbf. apply bound_var_Ecase_cons. now left.
        * intros Hc. apply Hbx. apply bound_var_Ecase_cons. now left.
        * intros z Hz Hc. eapply Hbs; [ exact Hz |]. apply bound_var_Ecase_cons. now left.
      + eapply IHe0; [ exact Hd2 | exact Hf | exact Hxa | exact Hsubs | | | | assumption
                       | eapply div_case_tl; [ exact Hd | eassumption | congruence ] ].
        * intros Hc. apply Hbf. apply bound_var_Ecase_cons. now right.
        * intros Hc. apply Hbx. apply bound_var_Ecase_cons. now right.
        * intros z Hz Hc. eapply Hbs; [ exact Hz |]. apply bound_var_Ecase_cons. now right.
    - (* Eproj *)
      simpl in Hdec. destruct (div_run cenv _ _ Hd 0) as [tr Hb]. inv Hb. inv Hub.
      match goal with Hg : M.get v0 rho = Some (Vconstr _ ?vs), Hn : nthN ?vs _ = Some ?w |- _ =>
                      rename Hg into Hgw; rename Hn into Hnw; rename w into fv; rename vs into fvs end.
      assert (Hvf : v <> f) by (intros Heq; apply Hbf; rewrite <- Heq; now constructor).
      assert (Hvx : v <> x) by (intros Heq; apply Hbx; rewrite <- Heq; now constructor).
      assert (Hvs : forall z, List.In z subs -> z <> v).
      { intros z Hz Heq. eapply Hbs; [ exact Hz |]. rewrite Heq. now constructor. }
      eapply IHe; [ exact Hdec | | | | | | | assumption | eapply div_proj; eassumption ].
      + rewrite M.gso; [ exact Hf | congruence ].
      + rewrite M.gso; [ exact Hxa | congruence ].
      + intros z Hz. destruct (Pos.eqb v0 x || mem v0 subs) eqn:Hw.
        * destruct Hz as [<- | Hz].
          -- rewrite M.gss. eexists. split; [ reflexivity |].
             apply orb_prop in Hw. destruct Hw as [Hw | Hw].
             ++ apply Pos.eqb_eq in Hw. subst v0. rewrite Hxa in Hgw. inv Hgw.
                eapply vheight_nthN. eassumption.
             ++ apply mem_In in Hw. destruct (Hsubs _ Hw) as (vw & Hgvw & Hlt).
                rewrite Hgvw in Hgw. inv Hgw.
                eapply Nat.lt_trans; [ eapply vheight_nthN; eassumption | exact Hlt ].
          -- rewrite M.gso; [ now apply Hsubs | now apply Hvs ].
        * rewrite M.gso; [ now apply Hsubs | now apply Hvs ].
      + intros Hc. apply Hbf. now constructor.
      + intros Hc. apply Hbx. now constructor.
      + intros z Hz. destruct (Pos.eqb v0 x || mem v0 subs).
        * destruct Hz as [<- | Hz]; [ assumption |]. intros Hc. eapply Hbs; [ exact Hz | now constructor ].
        * intros Hc. eapply Hbs; [ exact Hz | now constructor ].
    - (* Eletapp *)
      simpl in Hdec. apply andb_prop in Hdec. destruct Hdec as [Hdec Hdk].
      apply andb_prop in Hdec. destruct Hdec as [Hgf Hm].
      destruct (div_run cenv _ _ Hd 0) as [tr Hb].
      destruct (bs_letapp cenv _ _ _ _ _ _ _ _ _ Hb)
        as (rho' & fl & f' & vs & xs' & eb & rho'' & Hg & Hl & Hfd' & Hs & _).
      assert (Heqf := Hgf). apply Pos.eqb_eq in Heqf. subst f0.
      rewrite Hf in Hg. injection Hg as E1 E2 E3. subst rho' fl f'.
      rewrite Hfd in Hfd'. injection Hfd' as E1 E2 E3. subst ft xs' eb.
      assert (Hnd : ~ div rho'' body) by (eapply Hcall; eassumption).
      destruct (letapp_callee_returns cenv _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hf Hl Hfd Hs Hnd)
        as (c1 & v1 & tr1 & Hb1).
      assert (Hdk' := div_letapp_k cenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hf Hl Hfd Hs Hb1).
      inv Hub.
      eapply IHe; [ exact Hdk | | | | | | | assumption | exact Hdk' ].
      + rewrite M.gso; [ exact Hf |]. intros Heq. apply Hbf. rewrite Heq. now constructor.
      + rewrite M.gso; [ exact Hxa |]. intros Heq. apply Hbx. rewrite Heq. now constructor.
      + intros z Hz. rewrite M.gso; [ now apply Hsubs |].
        intros Heq. eapply Hbs; [ exact Hz |]. rewrite Heq. now constructor.
      + intros Hc. apply Hbf. now constructor.
      + intros Hc. apply Hbx. now constructor.
      + intros z Hz Hc. eapply Hbs; [ exact Hz | now constructor ].
    - (* Efun *)
      simpl in Hdec. apply div_fun in Hd. inv Hub.
      assert (Hnn : forall z, ~ bound_var (Efun f2 e) z -> ~ name_in_fundefs f2 z).
      { intros z Hz Hc. apply Hz. constructor. now apply name_in_fundefs_bound_var_fundefs. }
      eapply IHe; [ exact Hdec | | | | | | | assumption | exact Hd ].
      + rewrite def_funs_neq; [ exact Hf | now apply Hnn ].
      + rewrite def_funs_neq; [ exact Hxa | now apply Hnn ].
      + intros z Hz. rewrite def_funs_neq; [ now apply Hsubs | apply Hnn; now apply Hbs ].
      + intros Hc. apply Hbf. now eapply Bound_Efun2.
      + intros Hc. apply Hbx. now eapply Bound_Efun2.
      + intros z Hz Hc. eapply Hbs; [ exact Hz | now eapply Bound_Efun2 ].
    - (* Eapp *)
      simpl in Hdec. apply andb_prop in Hdec. destruct Hdec as [Hgf Hm].
      destruct (div_run cenv _ _ Hd 0) as [tr Hb].
      destruct (bs_app cenv _ _ _ _ _ _ _ Hb)
        as (rho' & fl & f' & vs & xs' & eb & rho'' & Hg & Hl & Hfd' & Hs & _).
      assert (Heqf := Hgf). apply Pos.eqb_eq in Heqf. subst v.
      rewrite Hf in Hg. injection Hg as E1 E2 E3. subst rho' fl f'.
      rewrite Hfd in Hfd'. injection Hfd' as E1 E2 E3. subst t0 xs' eb.
      eapply (Hcall rho subs f l vs rho''); try eassumption.
      eapply div_app; eassumption.
    - (* Eprim_val *)
      simpl in Hdec. apply div_prim_val in Hd. inv Hub.
      eapply IHe; [ exact Hdec | | | | | | | assumption | exact Hd ].
      + rewrite M.gso; [ exact Hf |]. intros Heq. apply Hbf. rewrite Heq. now constructor.
      + rewrite M.gso; [ exact Hxa |]. intros Heq. apply Hbx. rewrite Heq. now constructor.
      + intros z Hz. rewrite M.gso; [ now apply Hsubs |].
        intros Heq. eapply Hbs; [ exact Hz |]. rewrite Heq. now constructor.
      + intros Hc. apply Hbf. now constructor.
      + intros Hc. apply Hbx. now constructor.
      + intros z Hz Hc. eapply Hbs; [ exact Hz | now constructor ].
    - (* Eprim *)
      simpl in Hdec. discriminate.
    - (* Ehalt *)
      destruct (div_run cenv _ _ Hd 0) as [tr Hb]. inv Hb.
  Qed.

  Lemma bounded_not_div rhoc B f t xs body :
    find_def f B = Some (t, xs, body) ->
    unique_bindings_fundefs B ->
    bounded_fun f xs body = true ->
    forall vs rho', set_lists xs vs (def_funs B B rhoc rhoc) = Some rho' -> ~ div rho' body.
  Proof.
    intros Hfd Hub Hb. unfold bounded_fun in Hb.
    destruct (find_dec_spec _ _ _ _ Hb) as (i & x & Hx & Hdec). simpl in Hdec.
    assert (Hin := find_def_correct _ _ _ _ _ Hfd).
    destruct (unique_bindings_fun_in_fundefs _ _ _ _ _ Hin Hub)
      as (Hube & Hnf & Hnxf & Hdn & Hdxn & Hdx & Hnd).
    assert (Hmain : forall n vs rho' a, set_lists xs vs (def_funs B B rhoc rhoc) = Some rho' ->
                               nth_error vs i = Some a -> vheight a < n -> ~ div rho' body).
    { induction n as [| n IHn]; intros vs rho' a Hs Ha Hlt; [ lia |].
      eapply (spine_not_div rhoc B f t xs body i x a Hfd Hx) with (subs := []).
      - intros vs' rho'' a' Hs' Ha' Hlt'. eapply IHn; [ exact Hs' | exact Ha' | lia ].
      - exact Hdec.
      - erewrite <- set_lists_not_In; [| exact Hs | exact Hnxf ].
        apply def_funs_eq. eapply find_def_name_in_fundefs. eassumption.
      - eapply set_lists_nth_error; [ exact Hnd | exact Hs | exact Hx | exact Ha ].
      - intros z [].
      - exact Hnf.
      - intros Hc. eapply Hdx. constructor; [ exact Hc |]. eapply nth_error_In. exact Hx.
      - intros z [].
      - exact Hube. }
    intros vs rho' Hs.
    assert (Hlen := set_lists_length_eq _ _ _ _ Hs).
    destruct (nth_error vs i) as [a |] eqn:Ha.
    - eapply (Hmain (S (vheight a))); [ exact Hs | exact Ha | lia ].
    - exfalso. apply nth_error_None in Ha.
      assert (Hix : i < length xs) by (apply nth_error_Some; congruence).
      apply (Nat.lt_irrefl i). eapply Nat.lt_le_trans; [ exact Hix |].
      eapply Nat.le_trans; [ apply Nat.eq_le_incl; exact Hlen | exact Ha ].
  Qed.

End Bounded.


(** * The pass: names *)

(* The functions and arguments of the delayed calls *)
Definition dvars (d : M.t delayed) : Ensemble var :=
  fun z => exists y f ft zs, M.get y d = Some (f, ft, zs) /\ (z = f \/ List.In z zs).

Lemma Dom_set (d : M.t delayed) x b z : Dom_map (M.set x b d) z -> z = x \/ Dom_map d z.
Proof.
  intros [w Hw]. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now left |].
  rewrite M.gso in Hw by assumption. right. eexists. eassumption.
Qed.

Lemma Dom_set_r (d : M.t delayed) x b z : Dom_map d z -> Dom_map (M.set x b d) z.
Proof.
  intros [w Hw]. destruct (Pos.eq_dec z x) as [-> | Hneq].
  - eexists. now rewrite M.gss.
  - eexists. rewrite M.gso by assumption. eassumption.
Qed.

Lemma Dom_set_eq (d : M.t delayed) x b : Dom_map (M.set x b d) x.
Proof. eexists. now rewrite M.gss. Qed.

Lemma dvars_set (d : M.t delayed) x g ft ys z :
  dvars (M.set x (g, ft, ys) d) z -> z = g \/ List.In z ys \/ dvars d z.
Proof.
  intros (y & f & ft' & zs & Hy & Hz). destruct (Pos.eq_dec y x) as [-> | Hneq].
  - rewrite M.gss in Hy. inv Hy. destruct Hz; auto.
  - rewrite M.gso in Hy by assumption. right. right. do 4 eexists. split; eassumption.
Qed.

Lemma sink_names B d : name_in_fundefs (sink_fds d B) <--> name_in_fundefs B.
Proof. induction B; simpl; [ rewrite IHB; reflexivity | reflexivity ]. Qed.

Lemma sink_names_l B d z : name_in_fundefs (sink_fds d B) z -> name_in_fundefs B z.
Proof. intros H. now apply sink_names in H. Qed.

Lemma sink_names_r B d z : name_in_fundefs B z -> name_in_fundefs (sink_fds d B) z.
Proof. intros H. now apply sink_names. Qed.

Lemma sink_find_def B d f :
  find_def f (sink_fds d B) =
  match find_def f B with
  | Some (t, xs, e) => Some (t, xs, sink (if bounded_fun f xs e then Some f else None) d e)
  | None => None
  end.
Proof.
  induction B; simpl; [| reflexivity ].
  destruct (M.elt_eq f v); [ subst; reflexivity | assumption ].
Qed.

(* The three cases of a call whose result is bound *)
Lemma sink_Eletapp self d x g ft ys k :
  (exists f ft' zs, M.get g d = Some (f, ft', zs) /\
     sink self d (Eletapp x g ft ys k) = Eletapp g f ft' zs (Eletapp x g ft ys (sink self d k))) \/
  (M.get g d = None /\ self = Some g /\ occ x k = 1 /\ only_called x k = true /\
     sink self d (Eletapp x g ft ys k) = sink self (M.set x (g, ft, ys) d) k) \/
  (M.get g d = None /\ sink self d (Eletapp x g ft ys k) = Eletapp x g ft ys (sink self d k)).
Proof.
  cbn [sink]. unfold delayed. destruct (M.get g d) as [[[f ft'] zs] |] eqn:Hg.
  - left. do 3 eexists. split; reflexivity.
  - destruct (is_self self g && Nat.eqb (occ x k) 1 && Nat.eqb (top_occ x k) 0 && only_called x k) eqn:Hc.
    + right. left. apply andb_prop in Hc. destruct Hc as [Hc Hoc].
      apply andb_prop in Hc. destruct Hc as [Hc Htop]. apply andb_prop in Hc. destruct Hc as [Hs Hocc].
      apply Nat.eqb_eq in Hocc. unfold is_self in Hs. destruct self as [s |]; [| discriminate ].
      apply Pos.eqb_eq in Hs. subst. auto.
    + right. right. auto.
Qed.

Lemma sink_Eapp self d g ft ys :
  (exists f ft' zs, M.get g d = Some (f, ft', zs) /\
     sink self d (Eapp g ft ys) = Eletapp g f ft' zs (Eapp g ft ys)) \/
  (M.get g d = None /\ sink self d (Eapp g ft ys) = Eapp g ft ys).
Proof.
  cbn [sink]. unfold delayed. destruct (M.get g d) as [[[f ft'] zs] |] eqn:Hg.
  - left. do 3 eexists. split; reflexivity.
  - right. auto.
Qed.

Lemma only_called_Ecase_cons y x c e l :
  only_called y (Ecase x ((c, e) :: l)) = only_called y e && only_called y (Ecase x l).
Proof. simpl. destruct (negb (Pos.eqb x y)); destruct (only_called y e); reflexivity. Qed.

Lemma only_called_self x l : only_called x (Ecase x l) = false.
Proof. simpl. now rewrite Pos.eqb_refl. Qed.

(* A variable that is only called is not an argument *)
Lemma occ_list_eqb y ys z : Nat.eqb (occ_list y ys) 0 = true -> List.In z ys -> z <> y.
Proof.
  intros H Hin ->. apply Nat.eqb_eq in H. eapply occ_list_zero; eassumption.
Qed.


(** ** Bound variables *)

Lemma sink_bv :
  (forall e self d z, bound_var (sink self d e) z -> bound_var e z \/ (Dom_map d z /\ 0 < occ z e)) /\
  (forall B d z, bound_var_fundefs (sink_fds d B) z ->
            bound_var_fundefs B z \/ (Dom_map d z /\ 0 < occ_fds z B)).
Proof.
  apply exp_def_mutual_ind.
  - (* Econstr *)
    intros x t ys e IHe self d z Hz. cbn [sink] in Hz. inv Hz; [ left; now constructor |].
    match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
      [ left; now constructor | right; split; [ assumption | simpl; lia ] ].
  - (* Ecase [] *)
    intros x self d z Hz. now left.
  - (* Ecase *)
    intros x l c e IHe IHl self d z Hz. cbn [sink List.map fst snd] in Hz.
    apply bound_var_Ecase_cons in Hz. inv Hz.
    + match goal with H : Ensembles.In _ (bound_var (sink _ _ _)) _ |- _ =>
                      apply IHe in H; destruct H as [H | [? ?]] end.
      * left. apply bound_var_Ecase_cons. now left.
      * right. split; [ assumption | rewrite occ_Ecase_cons; lia ].
    + match goal with H : Ensembles.In _ (bound_var (Ecase _ _)) _ |- _ =>
                      apply (IHl self d) in H; destruct H as [H | [? ?]] end.
      * left. apply bound_var_Ecase_cons. now right.
      * right. split; [ assumption | rewrite occ_Ecase_cons; lia ].
  - (* Eproj *)
    intros x t n y e IHe self d z Hz. cbn [sink] in Hz. inv Hz; [ left; now constructor |].
    match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
      [ left; now constructor | right; split; [ assumption | simpl; lia ] ].
  - (* Eletapp *)
    intros x g ft ys e IHe self d z Hz.
    destruct (sink_Eletapp self d x g ft ys e)
      as [(f & ft' & zs & Hg & Heq) | [(Hg & Hs & Hocc & Hoc & Heq) | (Hg & Heq)]];
      rewrite Heq in Hz; clear Heq.
    + inv Hz.
      * right. split; [ eexists; eassumption |]. simpl. rewrite occ_list_cons, occ_list_self. lia.
      * match goal with H : bound_var (Eletapp _ _ _ _ (sink _ _ _)) _ |- _ => inv H end;
          [ left; now constructor |].
        match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
          [ left; now constructor | right; split; [ assumption | simpl; lia ] ].
    + apply IHe in Hz. destruct Hz as [Hz | [Hd Ho]]; [ left; now constructor |].
      apply Dom_set in Hd. destruct Hd as [-> | Hd]; [ left; now constructor |].
      right. split; [ assumption | simpl; lia ].
    + inv Hz; [ left; now constructor |].
      match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
        [ left; now constructor | right; split; [ assumption | simpl; lia ] ].
  - (* Efun *)
    intros B IHB e IHe self d z Hz. cbn [sink] in Hz. inv Hz.
    + match goal with H : bound_var_fundefs (sink_fds _ _) _ |- _ => apply IHB in H; destruct H as [H | [? ?]] end;
        [ left; now constructor | right; split; [ assumption | simpl; lia ] ].
    + match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
        [ left; now eapply Bound_Efun2 | right; split; [ assumption | simpl; lia ] ].
  - (* Eapp *)
    intros g ft ys self d z Hz.
    destruct (sink_Eapp self d g ft ys) as [(f & ft' & zs & Hg & Heq) | (Hg & Heq)];
      rewrite Heq in Hz; clear Heq; [| now left ].
    inv Hz.
    + right. split; [ eexists; eassumption |]. simpl. rewrite occ_list_cons, occ_list_self. lia.
    + match goal with H : bound_var (Eapp _ _ _) _ |- _ => inv H end.
  - (* Eprim_val *)
    intros x p e IHe self d z Hz. cbn [sink] in Hz. inv Hz; [ left; now constructor |].
    match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
      [ left; now constructor | right; split; [ assumption | simpl; lia ] ].
  - (* Eprim *)
    intros x p ys e IHe self d z Hz. cbn [sink] in Hz. inv Hz; [ left; now constructor |].
    match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
      [ left; now constructor | right; split; [ assumption | simpl; lia ] ].
  - (* Ehalt *)
    intros x self d z Hz. now left.
  - (* Fcons *)
    intros f t xs e IHe B IHB d z Hz. cbn [sink_fds] in Hz. inv Hz.
    + left. now constructor.
    + match goal with H : bound_var_fundefs (sink_fds _ _) _ |- _ => apply IHB in H; destruct H as [H | [? ?]] end;
        [ left; now eapply Bound_Fcons2 | right; split; [ assumption | simpl; lia ] ].
    + match goal with H : bound_var (sink _ _ _) _ |- _ => apply IHe in H; destruct H as [H | [? ?]] end;
        [ left; now eapply Bound_Fcons3 | right; split; [ assumption | simpl; lia ] ].
  - (* Fnil *)
    intros d z Hz. now left.
Qed.

Lemma sink_bv_exp e self d z :
  bound_var (sink self d e) z -> bound_var e z \/ (Dom_map d z /\ 0 < occ z e).
Proof. apply sink_bv. Qed.

Lemma sink_bv_fds B d z :
  bound_var_fundefs (sink_fds d B) z -> bound_var_fundefs B z \/ (Dom_map d z /\ 0 < occ_fds z B).
Proof. apply sink_bv. Qed.

(* A variable that the result does not bind *)
Lemma sink_nbv e self d z :
  ~ bound_var e z -> (Dom_map d z -> occ z e = 0) -> ~ bound_var (sink self d e) z.
Proof.
  intros Hb Hd Hc. apply sink_bv_exp in Hc. destruct Hc as [Hc | [Hc Ho]]; [ contradiction |].
  specialize (Hd Hc). lia.
Qed.

Lemma sink_nbv_fds B d z :
  ~ bound_var_fundefs B z -> (Dom_map d z -> occ_fds z B = 0) -> ~ bound_var_fundefs (sink_fds d B) z.
Proof.
  intros Hb Hd Hc. apply sink_bv_fds in Hc. destruct Hc as [Hc | [Hc Ho]]; [ contradiction |].
  specialize (Hd Hc). lia.
Qed.


(** ** Unique bindings *)

(* Two parts of a term in which a delayed call is used at most once in total *)
Lemma sink_disjoint (S1 S2 : Ensemble var) (n1 n2 : var -> nat) (d : M.t delayed)
      (T1 T2 : Ensemble var) :
  (forall z, T1 z -> S1 z \/ (Dom_map d z /\ 0 < n1 z)) ->
  (forall z, T2 z -> S2 z \/ (Dom_map d z /\ 0 < n2 z)) ->
  Disjoint _ S1 S2 ->
  Disjoint _ (S1 :|: S2) (Dom_map d) ->
  (forall y, Dom_map d y -> n1 y + n2 y <= 1) ->
  Disjoint _ T1 T2.
Proof.
  intros H1 H2 Hd Hdd Hn. constructor. intros z Hz. destruct Hz as [z Ha Hb].
  apply H1 in Ha. apply H2 in Hb. destruct Ha as [Ha | [Ha Ha']]; destruct Hb as [Hb | [Hb Hb']].
  - eapply Hd. constructor; eassumption.
  - eapply Hdd. constructor; [ left; eassumption | eassumption ].
  - eapply Hdd. constructor; [ right; eassumption | eassumption ].
  - specialize (Hn z Ha). lia.
Qed.

Lemma sink_ub :
  (forall e self d, unique_bindings e -> Disjoint _ (bound_var e) (Dom_map d) ->
               (forall y, Dom_map d y -> occ y e <= 1) -> unique_bindings (sink self d e)) /\
  (forall B d, unique_bindings_fundefs B -> Disjoint _ (bound_var_fundefs B) (Dom_map d) ->
          (forall y, Dom_map d y -> occ_fds y B <= 1) -> unique_bindings_fundefs (sink_fds d B)).
Proof.
  apply exp_def_mutual_ind.
  - (* Econstr *)
    intros x t ys e IHe self d Hub Hdis Hocc. inv Hub. cbn [sink]. constructor.
    + apply sink_nbv; [ assumption |]. intros Hd. exfalso. eapply Hdis. constructor; [| exact Hd ]. now constructor.
    + apply IHe; [ assumption | |].
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now constructor.
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
  - (* Ecase [] *)
    intros x self d Hub Hdis Hocc. cbn [sink List.map]. constructor.
  - (* Ecase *)
    intros x l c e IHe IHl self d Hub Hdis Hocc. inv Hub.
    assert (Hl : unique_bindings (sink self d (Ecase x l))).
    { apply IHl; [ assumption | |].
      - eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. apply bound_var_Ecase_cons. now right.
      - intros y Hy. specialize (Hocc y Hy). rewrite occ_Ecase_cons in Hocc. lia. }
    cbn [sink List.map fst snd] in *. constructor.
    + exact Hl.
    + apply IHe; [ assumption | |].
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. apply bound_var_Ecase_cons. now left.
      * intros y Hy. specialize (Hocc y Hy). rewrite occ_Ecase_cons in Hocc. lia.
    + eapply (sink_disjoint (bound_var e) (bound_var (Ecase x l)) (fun z => occ z e)
                            (fun z => occ z (Ecase x l)) d).
      * intros z Hz. now apply sink_bv_exp in Hz.
      * intros z Hz. now apply (sink_bv_exp (Ecase x l) self d) in Hz.
      * assumption.
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now apply bound_var_Ecase_cons.
      * intros y Hy. specialize (Hocc y Hy). rewrite occ_Ecase_cons in Hocc. exact Hocc.
  - (* Eproj *)
    intros x t n y e IHe self d Hub Hdis Hocc. inv Hub. cbn [sink]. constructor.
    + apply sink_nbv; [ assumption |]. intros Hd. exfalso. eapply Hdis. constructor; [| exact Hd ]. now constructor.
    + apply IHe; [ assumption | |].
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now constructor.
      * intros y0 Hy. specialize (Hocc y0 Hy). simpl in Hocc. lia.
  - (* Eletapp *)
    intros x g ft ys e IHe self d Hub Hdis Hocc. inv Hub.
    assert (Hxd : ~ Dom_map d x).
    { intros Hd. eapply Hdis. constructor; [| exact Hd ]. now constructor. }
    assert (Hdk : Disjoint _ (bound_var e) (Dom_map d)).
    { eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now constructor. }
    assert (Hok : forall y, Dom_map d y -> occ y e <= 1).
    { intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia. }
    destruct (sink_Eletapp self d x g ft ys e)
      as [(f & ft' & zs & Hg & Heq) | [(Hg & Hs & Hocc1 & Hoc & Heq) | (Hg & Heq)]];
      rewrite Heq; clear Heq.
    + assert (Hgd : Dom_map d g) by (eexists; eassumption).
      assert (Hge : occ g e = 0).
      { specialize (Hocc g Hgd). simpl in Hocc. rewrite occ_list_cons, occ_list_self in Hocc. lia. }
      constructor.
      * intros Hc. inv Hc; [ contradiction |].
        match goal with H : bound_var (sink _ _ _) _ |- _ => apply sink_bv_exp in H; destruct H as [H | [_ H]] end.
        -- eapply Hdk. constructor; eassumption.
        -- lia.
      * constructor; [| now apply IHe ].
        apply sink_nbv; [ assumption |]. intros Hd. contradiction.
    + apply IHe; [ assumption | |].
      * constructor. intros z Hz. inv Hz.
        match goal with H : Ensembles.In _ (Dom_map (M.set _ _ _)) _ |- _ => apply Dom_set in H; destruct H as [-> | H] end.
        -- contradiction.
        -- eapply Hdk. constructor; eassumption.
      * intros y Hy. apply Dom_set in Hy. destruct Hy as [-> | Hy]; [ lia | now apply Hok ].
    + constructor; [| now apply IHe ].
      apply sink_nbv; [ assumption |]. intros Hd. contradiction.
  - (* Efun *)
    intros B IHB e IHe self d Hub Hdis Hocc. inv Hub. cbn [sink]. constructor.
    + apply IHe; [ assumption | |].
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now eapply Bound_Efun2.
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
    + apply IHB; [ assumption | |].
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now constructor.
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
    + eapply (sink_disjoint (bound_var e) (bound_var_fundefs B) (fun z => occ z e)
                            (fun z => occ_fds z B) d).
      * intros z Hz. now apply sink_bv_exp in Hz.
      * intros z Hz. now apply sink_bv_fds in Hz.
      * assumption.
      * eapply Disjoint_Included_l; [| exact Hdis ].
        intros z Hz. inv Hz; [ now eapply Bound_Efun2 | now constructor ].
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
  - (* Eapp *)
    intros g ft ys self d Hub Hdis Hocc.
    destruct (sink_Eapp self d g ft ys) as [(f & ft' & zs & Hg & Heq) | (Hg & Heq)];
      rewrite Heq; clear Heq; [| constructor ].
    constructor; [| constructor ]. intros Hc. inv Hc.
  - (* Eprim_val *)
    intros x p e IHe self d Hub Hdis Hocc. inv Hub. cbn [sink]. constructor.
    + apply sink_nbv; [ assumption |]. intros Hd. exfalso. eapply Hdis. constructor; [| exact Hd ]. now constructor.
    + apply IHe; [ assumption | |].
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now constructor.
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
  - (* Eprim *)
    intros x p ys e IHe self d Hub Hdis Hocc. inv Hub. cbn [sink]. constructor.
    + apply sink_nbv; [ assumption |]. intros Hd. exfalso. eapply Hdis. constructor; [| exact Hd ]. now constructor.
    + apply IHe; [ assumption | |].
      * eapply Disjoint_Included_l; [| exact Hdis ]. intros z Hz. now constructor.
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
  - (* Ehalt *)
    intros x self d Hub Hdis Hocc. cbn [sink]. constructor.
  - (* Fcons *)
    intros f t xs e IHe B IHB d Hub Hdis Hocc. inv Hub. cbn [sink_fds].
    assert (Hnd : forall z, bound_var_fundefs (Fcons f t xs e B) z -> ~ Dom_map d z).
    { intros z Hz Hd. eapply Hdis. constructor; eassumption. }
    constructor.
    + apply sink_nbv; [ assumption |]. intros Hd. exfalso. eapply Hnd; [| exact Hd ]. constructor. now left.
    + apply sink_nbv_fds; [ assumption |]. intros Hd. exfalso. eapply Hnd; [| exact Hd ]. constructor. now left.
    + constructor. intros z Hz. inv Hz.
      match goal with H : Ensembles.In _ (bound_var (sink _ _ _)) _ |- _ => apply sink_bv_exp in H; destruct H as [H | [H _]] end.
      * match goal with Hd : Disjoint _ (bound_var e) (FromList xs) |- _ => eapply Hd; constructor; eassumption end.
      * eapply Hnd; [| eassumption ]. constructor. now right.
    + constructor. intros z Hz. inv Hz.
      match goal with H : Ensembles.In _ (bound_var_fundefs (sink_fds _ _)) _ |- _ => apply sink_bv_fds in H; destruct H as [H | [H _]] end.
      * match goal with Hd : Disjoint _ (bound_var_fundefs B) (FromList xs) |- _ => eapply Hd; constructor; eassumption end.
      * eapply Hnd; [| eassumption ]. constructor. now right.
    + eapply (sink_disjoint (bound_var e) (bound_var_fundefs B) (fun z => occ z e)
                            (fun z => occ_fds z B) d).
      * intros z Hz. now apply sink_bv_exp in Hz.
      * intros z Hz. now apply sink_bv_fds in Hz.
      * assumption.
      * constructor. intros z Hz. inv Hz.
        eapply Hnd; [| eassumption ].
        match goal with H : Ensembles.In _ (_ :|: _) z |- _ => inv H end;
          [ now eapply Bound_Fcons3 | now eapply Bound_Fcons2 ].
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
    + assumption.
    + assumption.
    + apply IHe; [ assumption | |].
      * constructor. intros z Hz. inv Hz. eapply Hnd; [| eassumption ]. now eapply Bound_Fcons3.
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
    + apply IHB; [ assumption | |].
      * constructor. intros z Hz. inv Hz. eapply Hnd; [| eassumption ]. now eapply Bound_Fcons2.
      * intros y Hy. specialize (Hocc y Hy). simpl in Hocc. lia.
  - (* Fnil *)
    intros d Hub Hdis Hocc. cbn [sink_fds]. constructor.
Qed.


(** ** Free variables *)

Lemma sink_fv :
  (forall e self d, (forall y, Dom_map d y -> only_called y e = true) ->
      forall z, occurs_free (sink self d e) z -> (occurs_free e z /\ ~ Dom_map d z) \/ dvars d z) /\
  (forall B d, (forall y, Dom_map d y -> only_called_fds y B = true) ->
      forall z, occurs_free_fundefs (sink_fds d B) z ->
           (occurs_free_fundefs B z /\ ~ Dom_map d z) \/ dvars d z).
Proof.
  apply exp_def_mutual_ind.
  - (* Econstr *)
    intros x t ys e IHe self d Hoc z Hz. cbn [sink] in Hz.
    assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
    { intros w Hw Hd. specialize (Hoc w Hd). simpl in Hoc. apply andb_prop in Hoc.
      eapply occ_list_eqb; [ exact (proj1 Hoc) | exact Hw | reflexivity ]. }
    assert (Hk : forall y, Dom_map d y -> only_called y e = true).
    { intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    inv Hz.
    + left. split; [ now constructor | now apply Hys ].
    + match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hk) in H; destruct H as [[H Hd] | H] end;
        [ left; split; [ now eapply Free_Econstr2 | assumption ] | now right ].
  - (* Ecase [] *)
    intros x self d Hoc z Hz. cbn [sink List.map] in Hz. inv Hz.
    left. split; [ now constructor |]. intros Hd. specialize (Hoc _ Hd). rewrite only_called_self in Hoc. discriminate.
  - (* Ecase *)
    intros x l c e IHe IHl self d Hoc z Hz.
    assert (Hke : forall y, Dom_map d y -> only_called y e = true).
    { intros y Hy. specialize (Hoc y Hy). rewrite only_called_Ecase_cons in Hoc. apply andb_prop in Hoc. tauto. }
    assert (Hkl : forall y, Dom_map d y -> only_called y (Ecase x l) = true).
    { intros y Hy. specialize (Hoc y Hy). rewrite only_called_Ecase_cons in Hoc. apply andb_prop in Hoc. tauto. }
    specialize (IHl self d Hkl z). cbn [sink List.map fst snd] in *. inv Hz.
    + left. split; [ now constructor |]. intros Hd. specialize (Hoc _ Hd). rewrite only_called_self in Hoc. discriminate.
    + match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hke) in H; destruct H as [[H Hd] | H] end;
        [ left; split; [ now eapply Free_Ecase2 | assumption ] | now right ].
    + match goal with H : occurs_free (Ecase _ _) _ |- _ => apply IHl in H; destruct H as [[H Hd] | H] end;
        [ left; split; [ now eapply Free_Ecase3 | assumption ] | now right ].
  - (* Eproj *)
    intros x t n y e IHe self d Hoc z Hz. cbn [sink] in Hz.
    assert (Hk : forall y, Dom_map d y -> only_called y e = true).
    { intros y0 Hy. specialize (Hoc y0 Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    inv Hz.
    + left. split; [ now constructor |]. intros Hd. specialize (Hoc _ Hd). simpl in Hoc.
      rewrite Pos.eqb_refl in Hoc. discriminate.
    + match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hk) in H; destruct H as [[H Hd] | H] end;
        [ left; split; [ now eapply Free_Eproj2 | assumption ] | now right ].
  - (* Eletapp *)
    intros x g ft ys e IHe self d Hoc z Hz.
    assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
    { intros w Hw Hd. specialize (Hoc w Hd). simpl in Hoc. apply andb_prop in Hoc.
      eapply occ_list_eqb; [ exact (proj1 Hoc) | exact Hw | reflexivity ]. }
    assert (Hk : forall y, Dom_map d y -> only_called y e = true).
    { intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    destruct (sink_Eletapp self d x g ft ys e)
      as [(f & ft' & zs & Hg & Heq) | [(Hg & Hs & Hocc1 & Hoc1 & Heq) | (Hg & Heq)]];
      rewrite Heq in Hz; clear Heq.
    + inv Hz.
      * right. do 4 eexists. split; [ exact Hg |].
        match goal with H : List.In z (f :: zs) |- _ => destruct H as [<- | H]; [ now left | now right ] end.
      * match goal with H : occurs_free (Eletapp _ _ _ _ (sink _ _ _)) _ |- _ => inv H end.
        -- match goal with H : List.In z (g :: ys) |- _ => destruct H as [<- | H]; [ congruence |] end.
           left. split; [ constructor; now right | now apply Hys ].
        -- match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hk) in H; destruct H as [[H Hd] | H] end;
             [ left; split; [ now eapply Free_Eletapp2 | assumption ] | now right ].
    + assert (Hk' : forall y, Dom_map (M.set x (g, ft, ys) d) y -> only_called y e = true).
      { intros y Hy. apply Dom_set in Hy. destruct Hy as [-> | Hy]; [ assumption | now apply Hk ]. }
      apply (IHe _ _ Hk') in Hz. destruct Hz as [[Hz Hd] | Hz].
      * left. split.
        -- eapply Free_Eletapp2; [| exact Hz ]. intros <-. apply Hd. apply Dom_set_eq.
        -- intros Hc. apply Hd. now apply Dom_set_r.
      * apply dvars_set in Hz. destruct Hz as [-> | [Hz | Hz]].
        -- left. split; [ constructor; now left |]. intros [b Hb]. unfold delayed in *. congruence.
        -- left. split; [ constructor; now right | now apply Hys ].
        -- now right.
    + inv Hz.
      * match goal with H : List.In z (g :: ys) |- _ => destruct H as [<- | H] end.
        -- left. split; [ constructor; now left |]. intros [b Hb]. unfold delayed in *. congruence.
        -- left. split; [ constructor; now right | now apply Hys ].
      * match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hk) in H; destruct H as [[H Hd] | H] end;
          [ left; split; [ now eapply Free_Eletapp2 | assumption ] | now right ].
  - (* Efun *)
    intros B IHB e IHe self d Hoc z Hz. cbn [sink] in Hz.
    assert (Hk : forall y, Dom_map d y -> only_called y e = true).
    { intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    assert (HkB : forall y, Dom_map d y -> only_called_fds y B = true).
    { intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    inv Hz.
    + match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hk) in H; destruct H as [[H Hd] | H] end;
        [| now right ].
      left. split; [| assumption ]. eapply Free_Efun1; [| eassumption ].
      intros Hn. match goal with Hn' : ~ name_in_fundefs _ _ |- _ => apply Hn' end. now apply sink_names_r.
    + match goal with H : occurs_free_fundefs (sink_fds _ _) _ |- _ => apply (IHB _ HkB) in H; destruct H as [[H Hd] | H] end;
        [ left; split; [ now eapply Free_Efun2 | assumption ] | now right ].
  - (* Eapp *)
    intros g ft ys self d Hoc z Hz.
    assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
    { intros w Hw Hd. specialize (Hoc w Hd). simpl in Hoc.
      eapply occ_list_eqb; [ exact Hoc | exact Hw | reflexivity ]. }
    destruct (sink_Eapp self d g ft ys) as [(f & ft' & zs & Hg & Heq) | (Hg & Heq)];
      rewrite Heq in Hz; clear Heq.
    + inv Hz.
      * right. do 4 eexists. split; [ exact Hg |].
        match goal with H : List.In z (f :: zs) |- _ => destruct H as [<- | H]; [ now left | now right ] end.
      * match goal with H : occurs_free (Eapp _ _ _) _ |- _ => inv H end; [ congruence |].
        left. split; [ now constructor | now apply Hys ].
    + inv Hz.
      * left. split; [ now constructor |]. intros [b Hb]. unfold delayed in *. congruence.
      * left. split; [ now constructor | now apply Hys ].
  - (* Eprim_val *)
    intros x p e IHe self d Hoc z Hz. cbn [sink] in Hz. inv Hz.
    match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hoc) in H; destruct H as [[H Hd] | H] end;
      [ left; split; [ now eapply Free_Eprim_val | assumption ] | now right ].
  - (* Eprim *)
    intros x p ys e IHe self d Hoc z Hz. cbn [sink] in Hz.
    assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
    { intros w Hw Hd. specialize (Hoc w Hd). simpl in Hoc. apply andb_prop in Hoc.
      eapply occ_list_eqb; [ exact (proj1 Hoc) | exact Hw | reflexivity ]. }
    assert (Hk : forall y, Dom_map d y -> only_called y e = true).
    { intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    inv Hz.
    + left. split; [ now constructor | now apply Hys ].
    + match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hk) in H; destruct H as [[H Hd] | H] end;
        [ left; split; [ now eapply Free_Eprim2 | assumption ] | now right ].
  - (* Ehalt *)
    intros x self d Hoc z Hz. cbn [sink] in Hz. inv Hz.
    left. split; [ now constructor |]. intros Hd. specialize (Hoc _ Hd). simpl in Hoc.
    rewrite Pos.eqb_refl in Hoc. discriminate.
  - (* Fcons *)
    intros f t xs e IHe B IHB d Hoc z Hz. cbn [sink_fds] in Hz.
    assert (Hk : forall y, Dom_map d y -> only_called y e = true).
    { intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    assert (HkB : forall y, Dom_map d y -> only_called_fds y B = true).
    { intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto. }
    inv Hz.
    + match goal with H : occurs_free (sink _ _ _) _ |- _ => apply (IHe _ _ Hk) in H; destruct H as [[H Hd] | H] end;
        [| now right ].
      left. split; [| assumption ]. eapply Free_Fcons1; try eassumption.
      intros Hn. match goal with Hn' : ~ name_in_fundefs _ _ |- _ => apply Hn' end. now apply sink_names_r.
    + match goal with H : occurs_free_fundefs (sink_fds _ _) _ |- _ => apply (IHB _ HkB) in H; destruct H as [[H Hd] | H] end;
        [ left; split; [ now eapply Free_Fcons2 | assumption ] | now right ].
  - (* Fnil *)
    intros d Hoc z Hz. cbn [sink_fds] in Hz. inv Hz.
Qed.


(** * Conditions on the names of a term *)

(* The binders of [e] are fresh for its free variables and for the delayed calls. The
   results of the delayed calls are only called. *)
Definition sk_pre (self : option var) (d : M.t delayed) (e : exp) : Prop :=
  unique_bindings e /\
  Disjoint _ (bound_var e) (occurs_free e) /\
  Disjoint _ (bound_var e) (Dom_map d :|: dvars d) /\
  (forall y, Dom_map d y -> only_called y e = true) /\
  Disjoint _ (Dom_map d) (dvars d) /\
  (forall f, self = Some f -> ~ bound_var e f).

Definition sk_pre_fds (d : M.t delayed) (B : fundefs) : Prop :=
  unique_bindings_fundefs B /\
  Disjoint _ (bound_var_fundefs B) (occurs_free_fundefs B) /\
  Disjoint _ (bound_var_fundefs B) (Dom_map d :|: dvars d) /\
  (forall y, Dom_map d y -> only_called_fds y B = true) /\
  Disjoint _ (Dom_map d) (dvars d).

Lemma sk_pre_bound self d e x :
  sk_pre self d e -> bound_var e x -> ~ occurs_free e x /\ ~ Dom_map d x /\ ~ dvars d x.
Proof.
  intros (_ & Hd1 & Hd2 & _) Hb. repeat split; intros Hc.
  - eapply Hd1. constructor; eassumption.
  - eapply Hd2. constructor; [ eassumption | now left ].
  - eapply Hd2. constructor; [ eassumption | now right ].
Qed.

Lemma sk_pre_oc self d e y : sk_pre self d e -> Dom_map d y -> only_called y e = true.
Proof. intros (_ & _ & _ & Hoc & _) Hy. now apply Hoc. Qed.

Lemma sk_pre_self self d e f : sk_pre self d e -> self = Some f -> ~ bound_var e f.
Proof. intros (_ & _ & _ & _ & _ & Hs) Hf. now apply Hs. Qed.

Lemma sk_pre_dd self d e z : sk_pre self d e -> Dom_map d z -> ~ dvars d z.
Proof. intros (_ & _ & _ & _ & Hdd & _) Hz Hc. eapply Hdd. constructor; eassumption. Qed.

(* A subterm whose new free variables are not bound in it *)
Lemma sk_pre_sub self d e e0 (X : Ensemble var) :
  sk_pre self d e ->
  unique_bindings e0 ->
  bound_var e0 \subset bound_var e ->
  occurs_free e0 \subset occurs_free e :|: X ->
  Disjoint _ X (bound_var e0) ->
  (forall y, Dom_map d y -> only_called y e0 = true) ->
  sk_pre self d e0.
Proof.
  intros (_ & Hd1 & Hd2 & _ & Hdd & Hs) Hub Hbv Hfv HX Hoc.
  split; [ assumption | split; [| split; [| split; [ assumption | split; [ assumption |] ] ] ] ].
  - constructor. intros z Hz. inv Hz.
    match goal with Hf : Ensembles.In _ (occurs_free e0) _ |- _ => apply Hfv in Hf; inv Hf end.
    + eapply Hd1. constructor; [ apply Hbv; eassumption | eassumption ].
    + eapply HX. constructor; eassumption.
  - eapply Disjoint_Included_l; eassumption.
  - intros f Hf Hc. eapply Hs; [ exact Hf | now apply Hbv ].
Qed.

Lemma sk_pre_k_constr self d x t ys k : sk_pre self d (Econstr x t ys k) -> sk_pre self d k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
  - intros y Hy. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hy). simpl in Hoc. apply andb_prop in Hoc. tauto.
Qed.

Lemma sk_pre_k_proj self d x t n y k : sk_pre self d (Eproj x t n y k) -> sk_pre self d k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
  - intros y0 Hy. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hy). simpl in Hoc. apply andb_prop in Hoc. tauto.
Qed.

Lemma sk_pre_k_letapp self d x f t ys k : sk_pre self d (Eletapp x f t ys k) -> sk_pre self d k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
  - intros y Hy. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hy). simpl in Hoc. apply andb_prop in Hoc. tauto.
Qed.

Lemma sk_pre_k_prim_val self d x p k : sk_pre self d (Eprim_val x p k) -> sk_pre self d k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now constructor ].
  - eapply Disjoint_Singleton_l. assumption.
  - intros y Hy. exact (sk_pre_oc _ _ _ _ Hpre Hy).
Qed.

Lemma sk_pre_case_hd self d x c e l : sk_pre self d (Ecase x ((c, e) :: l)) -> sk_pre self d e.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := Empty_set _); [ eassumption | assumption | | | | ].
  - intros z Hz. apply bound_var_Ecase_cons. now left.
  - intros z Hz. left. now eapply Free_Ecase2.
  - eapply Disjoint_Empty_set_l.
  - intros y Hy. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hy). rewrite only_called_Ecase_cons in Hoc.
    apply andb_prop in Hoc. tauto.
Qed.

Lemma sk_pre_case_tl self d x c e l : sk_pre self d (Ecase x ((c, e) :: l)) -> sk_pre self d (Ecase x l).
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := Empty_set _); [ eassumption | assumption | | | | ].
  - intros z Hz. apply bound_var_Ecase_cons. now right.
  - intros z Hz. left. now eapply Free_Ecase3.
  - eapply Disjoint_Empty_set_l.
  - intros y Hy. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hy). rewrite only_called_Ecase_cons in Hoc.
    apply andb_prop in Hoc. tauto.
Qed.

Lemma sk_pre_fun_k self d B k : sk_pre self d (Efun B k) -> sk_pre self d k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := name_in_fundefs B); [ eassumption | assumption | | | | ].
  - intros z Hz. now eapply Bound_Efun2.
  - intros z Hz. destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn];
      [ now right | left; now eapply Free_Efun1 ].
  - constructor. intros z Hz. inv Hz.
    match goal with Hd : Disjoint _ (bound_var k) (bound_var_fundefs B) |- _ =>
                    eapply Hd; constructor; [ eassumption | now eapply name_in_fundefs_bound_var_fundefs ] end.
  - intros y Hy. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hy). simpl in Hoc. apply andb_prop in Hoc. tauto.
Qed.

Lemma sk_pre_fun_B self d B k : sk_pre self d (Efun B k) -> sk_pre_fds d B.
Proof.
  intros (Hub & Hd1 & Hd2 & Hoc & Hdd & _). inv Hub.
  split; [ assumption | split; [| split; [| split; [| assumption ] ] ] ].
  - eapply Disjoint_Included; [ | | exact Hd1 ]; intros z Hz; [ now eapply Free_Efun2 | now constructor ].
  - eapply Disjoint_Included_l; [| exact Hd2 ]. intros z Hz. now constructor.
  - intros y Hy. specialize (Hoc y Hy). simpl in Hoc. apply andb_prop in Hoc. tauto.
Qed.

Lemma only_called_fds_fun y B f t xs e :
  only_called_fds y B = true -> fun_in_fundefs B (f, t, xs, e) -> only_called y e = true.
Proof.
  induction B; simpl; intros Hoc Hin; [| now inv Hin ].
  apply andb_prop in Hoc. destruct Hoc as [H1 H2].
  inv Hin; [| now apply IHB ].
  match goal with H : Ensembles.In _ [set _] _ |- _ => inv H end. assumption.
Qed.

(* The body of a function of the block *)
Lemma sk_pre_fds_fun self d B f t xs e :
  sk_pre_fds d B -> fun_in_fundefs B (f, t, xs, e) -> (forall g, self = Some g -> g = f) ->
  sk_pre self d e.
Proof.
  intros (Hub & Hd1 & Hd2 & Hoc & Hdd) Hin Hs.
  destruct (unique_bindings_fun_in_fundefs _ _ _ _ _ Hin Hub) as (Hube & Hnf & _).
  split; [ assumption | split; [| split; [| split; [| split; [ assumption |] ] ] ] ].
  - eapply fun_in_fundefs_Disjoint_bound_Var_occurs_free; eassumption.
  - eapply Disjoint_Included_l; [| exact Hd2 ]. intros z Hz.
    eapply fun_in_fundefs_bound_var_fundefs; [ eassumption |]. right. now right.
  - intros y Hy. eapply only_called_fds_fun; [ now apply Hoc | eassumption ].
  - intros g Hg. rewrite (Hs g Hg). exact Hnf.
Qed.

(* The call that binds [x] is delayed *)
Lemma sk_pre_delay self d x g ft ys k :
  sk_pre self d (Eletapp x g ft ys k) -> M.get g d = None -> only_called x k = true ->
  sk_pre self (M.set x (g, ft, ys) d) k.
Proof.
  intros Hpre Hg Hocx. assert (Hpre' := sk_pre_k_letapp _ _ _ _ _ _ _ Hpre).
  assert (Hub := proj1 Hpre). inv Hub.
  destruct (sk_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (Hxf & Hxd & Hxv).
  assert (Hgx : g <> x) by (intros ->; apply Hxf; constructor; now left).
  assert (Hysx : ~ List.In x ys) by (intros Hc; apply Hxf; constructor; now right).
  assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
  { intros w Hw Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). simpl in Hoc. apply andb_prop in Hoc.
    eapply occ_list_eqb; [ exact (proj1 Hoc) | exact Hw | reflexivity ]. }
  assert (Hgd : ~ Dom_map d g) by (intros [b Hb]; unfold delayed in *; congruence).
  destruct Hpre' as (Hub' & Hd1 & Hd2 & Hoc & Hdd & Hs).
  split; [ assumption | split; [ assumption | split; [| split; [| split; [| assumption ] ] ] ] ].
  - constructor. intros z Hz. inv Hz.
    destruct (sk_pre_bound _ _ _ z Hpre ltac:(now constructor)) as (Hzf & Hzd & Hzv).
    match goal with H : Ensembles.In _ (_ :|: _) z |- _ => inv H end.
    + match goal with H : Ensembles.In _ (Dom_map _) z |- _ => apply Dom_set in H; destruct H as [-> | H] end;
        contradiction.
    + match goal with H : Ensembles.In _ (dvars _) z |- _ => apply dvars_set in H; destruct H as [-> | [H | H]] end.
      * apply Hzf. constructor. now left.
      * apply Hzf. constructor. now right.
      * contradiction.
  - intros y Hy. apply Dom_set in Hy. destruct Hy as [-> | Hy]; [ assumption | now apply Hoc ].
  - constructor. intros z Hz. inv Hz.
    match goal with H : Ensembles.In _ (Dom_map _) z |- _ => apply Dom_set in H; destruct H as [-> | H] end;
      match goal with H : Ensembles.In _ (dvars _) _ |- _ => apply dvars_set in H; destruct H as [-> | [H | H]] end.
    + congruence.
    + contradiction.
    + contradiction.
    + contradiction.
    + eapply Hys; eassumption.
    + eapply Hdd. constructor; eassumption.
Qed.

Lemma sk_pre_k_prim self d x p ys k : sk_pre self d (Eprim x p ys k) -> sk_pre self d k.
Proof.
  intros Hpre. assert (Hub := proj1 Hpre). inv Hub.
  eapply sk_pre_sub with (X := [set x]); [ eassumption | assumption | | | | ].
  - intros z Hz. now constructor.
  - intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right | left; now eapply Free_Eprim2 ].
  - eapply Disjoint_Singleton_l. assumption.
  - intros y Hy. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hy). simpl in Hoc. apply andb_prop in Hoc. tauto.
Qed.


(** * Semantics *)

Section SinkSem.

  Context (cenv : ctor_env).

  Notation bsf := (@bstep_fuel cenv nat fuel_res (nat * nat) trace_res).
  Notation bs := (@bstep cenv nat fuel_res (nat * nat) trace_res).
  Notation div := (@diverge cenv nat fuel_res (nat * nat) trace_res).
  Notation P := (div_bound cenv).

  (** ** The relation between the environments *)

  (* The delayed call [f zs] returns, in the target, a value related to the value of [y] *)
  Definition pend_ok (k : nat) (rho1 rho2 : env) (y f : var) (ft : fun_tag) (zs : list var) : Prop :=
    exists v1 v2 rhoc B f0 vs xs eb rhoc' c tr,
      M.get y rho1 = Some v1 /\
      M.get f rho2 = Some (Vfun rhoc B f0) /\ get_list zs rho2 = Some vs /\
      find_def f0 B = Some (ft, xs, eb) /\
      set_lists xs vs (def_funs B B rhoc rhoc) = Some rhoc' /\
      bsf rhoc' eb c (Res v2) tr /\
      preord_val cenv P k v1 v2.

  (* The enclosing function does not run forever *)
  Definition self_ok (self : option var) (rho1 : env) : Prop :=
    forall f, self = Some f ->
      exists rhoc B t xs body,
        M.get f rho1 = Some (Vfun rhoc B f) /\ find_def f B = Some (t, xs, body) /\
        forall vs rho', set_lists xs vs (def_funs B B rhoc rhoc) = Some rho' -> ~ div rho' body.

  Definition senv_ok (k : nat) (self : option var) (d : M.t delayed) (S : Ensemble var)
             (rho1 rho2 : env) : Prop :=
    (forall z, S z -> ~ Dom_map d z -> preord_var_env cenv P k rho1 rho2 z z) /\
    (forall y f ft zs, M.get y d = Some (f, ft, zs) -> pend_ok k rho1 rho2 y f ft zs) /\
    self_ok self rho1.

  Lemma get_list_ext (rho rho' : env) zs :
    (forall z, List.In z zs -> M.get z rho' = M.get z rho) -> get_list zs rho' = get_list zs rho.
  Proof.
    induction zs as [| z zs IH]; simpl; intros H; [ reflexivity |].
    rewrite (H z) by now left. rewrite IH; [ reflexivity |]. intros w Hw. apply H. now right.
  Qed.

  Lemma pend_ok_mono k m rho1 rho2 y f ft zs :
    pend_ok k rho1 rho2 y f ft zs -> m <= k -> pend_ok m rho1 rho2 y f ft zs.
  Proof.
    intros (v1 & v2 & rhoc & B & f0 & vs & xs & eb & rhoc' & c & tr & H1 & H2 & H3 & H4 & H5 & H6 & H7) Hle.
    exists v1, v2, rhoc, B, f0, vs, xs, eb, rhoc', c, tr. repeat (split; [ assumption |]).
    eapply preord_val_monotonic; eassumption.
  Qed.

  Lemma pend_ok_env k rho1 rho2 rho1' rho2' y f ft zs :
    pend_ok k rho1 rho2 y f ft zs ->
    M.get y rho1' = M.get y rho1 -> M.get f rho2' = M.get f rho2 ->
    (forall z, List.In z zs -> M.get z rho2' = M.get z rho2) ->
    pend_ok k rho1' rho2' y f ft zs.
  Proof.
    intros (v1 & v2 & rhoc & B & f0 & vs & xs & eb & rhoc' & c & tr & H1 & H2 & H3 & H4 & H5 & H6 & H7) E1 E2 E3.
    exists v1, v2, rhoc, B, f0, vs, xs, eb, rhoc', c, tr.
    split; [ congruence |]. split; [ congruence |]. split; [ rewrite (get_list_ext _ _ _ E3); assumption |].
    repeat (split; [ assumption |]). assumption.
  Qed.

  Lemma self_ok_env self rho1 rho1' :
    self_ok self rho1 -> (forall f, self = Some f -> M.get f rho1' = M.get f rho1) -> self_ok self rho1'.
  Proof.
    intros H E f Hf. destruct (H f Hf) as (rhoc & B & t & xs & body & H1 & H2 & H3).
    exists rhoc, B, t, xs, body. split; [ rewrite (E f Hf); assumption | split; assumption ].
  Qed.

  Lemma senv_ok_mono k m self d S rho1 rho2 :
    senv_ok k self d S rho1 rho2 -> m <= k -> senv_ok m self d S rho1 rho2.
  Proof.
    intros (Ha & Hb & Hc) Hle. split; [| split; [| assumption ] ].
    - intros z Hz Hzd. eapply preord_var_env_monotonic; [ now eapply Ha | assumption ].
    - intros y f ft zs Hy. eapply pend_ok_mono; [ now eapply Hb | assumption ].
  Qed.

  Lemma senv_ok_antimon k self d (S S' : Ensemble var) rho1 rho2 :
    senv_ok k self d S rho1 rho2 -> S' \subset S -> senv_ok k self d S' rho1 rho2.
  Proof.
    intros (Ha & Hb & Hc) HS. split; [| split; assumption ].
    intros z Hz Hzd. apply Ha; [ now apply HS | assumption ].
  Qed.

  (* Both sides bind [x] *)
  Lemma senv_ok_set k self d (S S' : Ensemble var) rho1 rho2 x v1 v2 :
    senv_ok k self d S rho1 rho2 ->
    preord_val cenv P k v1 v2 ->
    ~ Dom_map d x -> ~ dvars d x -> (forall f, self = Some f -> f <> x) ->
    (forall z, S' z -> z <> x -> S z) ->
    senv_ok k self d S' (M.set x v1 rho1) (M.set x v2 rho2).
  Proof.
    intros (Ha & Hb & Hc) Hv Hxd Hxv Hxs HS. split; [| split ].
    - intros z Hz Hzd. destruct (Pos.eq_dec z x) as [-> | Hneq].
      + now apply preord_var_env_extend_eq.
      + apply preord_var_env_extend_neq; [ | assumption | assumption ].
        apply Ha; [ now apply HS | assumption ].
    - intros y f ft zs Hy. eapply pend_ok_env; [ now eapply Hb | | | ].
      + rewrite M.gso; [ reflexivity |]. intros ->. apply Hxd. eexists; eassumption.
      + rewrite M.gso; [ reflexivity |]. intros ->. apply Hxv. do 4 eexists. split; [ eassumption | now left ].
      + intros z Hz. rewrite M.gso; [ reflexivity |]. intros ->. apply Hxv.
        do 4 eexists. split; [ eassumption | now right ].
    - eapply self_ok_env; [ exact Hc |]. intros f Hf. rewrite M.gso; [ reflexivity |]. now apply Hxs.
  Qed.

  (* The target binds the result of a delayed call *)
  Lemma senv_ok_tgt k self d S rho1 rho2 g v2 :
    senv_ok k self d S rho1 rho2 -> Dom_map d g -> ~ dvars d g ->
    senv_ok k self d S rho1 (M.set g v2 rho2).
  Proof.
    intros (Ha & Hb & Hc) Hgd Hgv. split; [| split; [| exact Hc ] ].
    - intros z Hz Hzd. eapply preord_var_env_get_eq; [ now apply Ha | reflexivity |].
      rewrite M.gso; [ reflexivity |]. intros ->. contradiction.
    - intros y f ft zs Hy. eapply pend_ok_env; [ now eapply Hb | reflexivity | | ].
      + rewrite M.gso; [ reflexivity |]. intros ->. apply Hgv. do 4 eexists. split; [ eassumption | now left ].
      + intros z Hz. rewrite M.gso; [ reflexivity |]. intros ->. apply Hgv.
        do 4 eexists. split; [ eassumption | now right ].
  Qed.

  Lemma senv_ok_args k self d (S : Ensemble var) rho1 rho2 ys :
    senv_ok k self d S rho1 rho2 ->
    (forall y, List.In y ys -> S y) -> (forall y, List.In y ys -> ~ Dom_map d y) ->
    Forall2 (preord_var_env cenv P k rho1 rho2) ys ys.
  Proof.
    intros (Ha & _) H1 H2. induction ys; constructor.
    - apply Ha; [ apply H1 | apply H2 ]; now left.
    - apply IHys; intros y Hy; [ apply H1 | apply H2 ]; now right.
  Qed.

  Lemma fun_fv B f t xs e z :
    fun_in_fundefs B (f, t, xs, e) -> occurs_free e z -> ~ List.In z xs -> ~ name_in_fundefs B z ->
    occurs_free_fundefs B z.
  Proof.
    intros Hin Hz Hx Hn. apply (occurs_free_in_fun _ _ _ _ _ Hin) in Hz.
    destruct Hz as [z Hz | z Hz]; [ contradiction |].
    destruct Hz as [z Hz | z Hz]; [ contradiction | assumption ].
  Qed.

  (** ** The main lemma *)

  Definition sk_rel (k : nat) (e : exp) : Prop :=
    forall self d rho1 rho2,
      sk_pre self d e ->
      senv_ok k self d (occurs_free e) rho1 rho2 ->
      preord_exp cenv P P k (e, rho1) (sink self d e, rho2).

  (* The functions of a block *)
  Lemma sk_rel_funs k self d B rho1 rho2 :
    (forall m, m < k -> forall e, sk_rel m e) ->
    sk_pre_fds d B ->
    senv_ok k self d (occurs_free_fundefs B) rho1 rho2 ->
    forall j, j <= k -> forall f, name_in_fundefs B f ->
      preord_val cenv P j (Vfun rho1 B f) (Vfun rho2 (sink_fds d B) f).
  Proof.
    intros IHk Hpre Henv.
    assert (Hbd : forall w, bound_var_fundefs B w -> ~ Dom_map d w).
    { intros w Hw Hc. destruct Hpre as (_ & _ & Hd & _). eapply Hd. constructor; [ eassumption | now left ]. }
    assert (Hbv : forall w, bound_var_fundefs B w -> ~ dvars d w).
    { intros w Hw Hc. destruct Hpre as (_ & _ & Hd & _). eapply Hd. constructor; [ eassumption | now right ]. }
    assert (Hnames : forall w, name_in_fundefs B w -> bound_var_fundefs B w).
    { intros w Hw. now apply name_in_fundefs_bound_var_fundefs. }
    induction j as [j IHj] using lt_wf_rec1. intros Hle f Hf.
    rewrite preord_val_eq. intros vs1 vs2 i t xs1 e1 rho1' Hlen Hfd Hset.
    symmetry in Hset.
    destruct (set_lists_length (def_funs B B rho1 rho1)
                               (def_funs (sink_fds d B) (sink_fds d B) rho2 rho2)
                               rho1' xs1 vs1 vs2 Hlen Hset) as [rho2' Hset'].
    exists xs1, (sink (if bounded_fun f xs1 e1 then Some f else None) d e1), rho2'.
    split; [ rewrite sink_find_def, Hfd; reflexivity |]. split; [ now symmetry |].
    intros Hlt Hall.
    assert (Hin := find_def_correct _ _ _ _ _ Hfd).
    assert (Hxs : forall w, List.In w xs1 -> bound_var_fundefs B w).
    { intros w Hw. eapply fun_in_fundefs_bound_var_fundefs; [ exact Hin |]. right. now left. }
    destruct (unique_bindings_fun_in_fundefs _ _ _ _ _ Hin (proj1 Hpre)) as (_ & _ & Hnxf & _).
    (* a variable that is not bound by the block *)
    assert (Hg1 : forall w, ~ bound_var_fundefs B w -> M.get w rho1' = M.get w rho1).
    { intros w Hw. rewrite <- (set_lists_not_In _ _ _ _ _ Hset) by (intros Hc; apply Hw; now apply Hxs).
      apply def_funs_neq. intros Hc. apply Hw. now apply Hnames. }
    assert (Hg2 : forall w, ~ bound_var_fundefs B w -> M.get w rho2' = M.get w rho2).
    { intros w Hw. rewrite <- (set_lists_not_In _ _ _ _ _ Hset') by (intros Hc; apply Hw; now apply Hxs).
      apply def_funs_neq. intros Hc. apply Hw. apply Hnames. eapply sink_names_l. exact Hc. }
    eapply (IHk i ltac:(lia)).
    - eapply sk_pre_fds_fun; [ exact Hpre | exact Hin |].
      intros g Hg. destruct (bounded_fun f xs1 e1); [ now inv Hg | discriminate ].
    - split; [| split ].
      + intros z Hz Hzd. destruct (in_dec Pos.eq_dec z xs1) as [Hzin | Hznin].
        * (* a parameter *)
          intros v1 Hgv1.
          destruct (set_lists_Forall2_get _ _ _ _ _ _ _ _ z Hall Hset Hset' Hzin)
            as (v1' & v2' & Hg1' & Hg2' & Hv).
          rewrite Hg1' in Hgv1. inv Hgv1. eauto.
        * destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
          -- (* a function of the block *)
             intros v1 Hgv1. rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin) in Hgv1.
             rewrite def_funs_eq in Hgv1 by assumption. inv Hgv1.
             rewrite <- (set_lists_not_In _ _ _ _ _ Hset' Hznin).
             rewrite def_funs_eq by (now apply sink_names_r).
             eexists. split; [ reflexivity |]. eapply IHj; [ exact Hlt | lia | assumption ].
          -- eapply preord_var_env_get_eq.
             ++ eapply preord_var_env_monotonic; [ apply (proj1 Henv) | lia ].
                ** eapply fun_fv; eassumption.
                ** exact Hzd.
             ++ rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hznin). now apply def_funs_neq.
             ++ rewrite <- (set_lists_not_In _ _ _ _ _ Hset' Hznin).
                apply def_funs_neq. intros Hc. apply Hn. eapply sink_names_l. exact Hc.
      + intros y f0 ft zs Hy.
        eapply pend_ok_env; [ eapply pend_ok_mono; [ now eapply (proj1 (proj2 Henv)) | lia ] | | | ].
        * apply Hg1. intros Hc. eapply Hbd; [ exact Hc | eexists; eassumption ].
        * apply Hg2. intros Hc. eapply Hbv; [ exact Hc |]. do 4 eexists. split; [ eassumption | now left ].
        * intros z Hz. apply Hg2. intros Hc. eapply Hbv; [ exact Hc |].
          do 4 eexists. split; [ eassumption | now right ].
      + intros g Hg. destruct (bounded_fun f xs1 e1) eqn:Hbf; [| discriminate ]. inv Hg.
        exists rho1, B, t, xs1, e1. split; [| split; [ exact Hfd |] ].
        * rewrite <- (set_lists_not_In _ _ _ _ _ Hset Hnxf). now apply def_funs_eq.
        * eapply bounded_not_div; [ exact Hfd | exact (proj1 Hpre) | exact Hbf ].
  Qed.

  Lemma sk_rel_all : forall k e, sk_rel k e.
  Proof.
    induction k as [k IHk] using lt_wf_rec1.
    assert (Hmain : (forall e, sk_rel k e) /\ (forall B : fundefs, True)); [| apply Hmain ].
    apply exp_def_mutual_ind; try (intros; exact I).
    - (* Econstr *)
      intros x t ys e IHe self d rho1 rho2 Hpre Henv. cbn [sink].
      destruct (sk_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxd & Hxv).
      assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
      { intros w Hw Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). simpl in Hoc. apply andb_prop in Hoc.
        eapply occ_list_eqb; [ exact (proj1 Hoc) | exact Hw | reflexivity ]. }
      eapply preord_exp_constr_compat.
      + eapply div_bound_constr.
      + eapply div_bound_OOT.
      + eapply senv_ok_args; [ eassumption | intros y Hy; now constructor | exact Hys ].
      + intros m vs1 vs2 Hlt Hall.
        eapply (IHk m Hlt); [ eapply sk_pre_k_constr; eassumption |].
        eapply senv_ok_set; [ eapply senv_ok_mono; [ eassumption | lia ] | | assumption | assumption | | ].
        * rewrite preord_val_eq. split; [ reflexivity | assumption ].
        * intros f Hf Heq. subst. eapply sk_pre_self; [ exact Hpre | reflexivity | now constructor ].
        * intros z Hz Hn. eapply Free_Econstr2; [ congruence | assumption ].
    - (* Ecase [] *)
      intros x self d rho1 rho2 Hpre Henv. cbn [sink List.map].
      eapply preord_exp_case_nil_compat. eapply div_bound_OOT.
    - (* Ecase *)
      intros x l c e IHe IHl self d rho1 rho2 Hpre Henv.
      specialize (IHl self d rho1 rho2 (sk_pre_case_tl _ _ _ _ _ _ Hpre)).
      assert (Hxd : ~ Dom_map d x).
      { intros Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). rewrite only_called_self in Hoc. discriminate. }
      cbn [sink List.map fst snd] in *.
      eapply preord_exp_case_cons_compat.
      + eapply div_bound_case_hd.
      + eapply div_bound_case_tl.
      + eapply div_bound_OOT.
      + clear. induction l as [| [c0 e0] l IHl]; simpl; constructor; auto.
      + apply (proj1 Henv); [ now constructor | exact Hxd ].
      + intros m Hlt. eapply (IHk m Hlt); [ eapply sk_pre_case_hd; eassumption |].
        eapply senv_ok_antimon; [ eapply senv_ok_mono; [ eassumption | lia ] |].
        intros z Hz. now eapply Free_Ecase2.
      + eapply IHl. eapply senv_ok_antimon; [ eassumption |]. intros z Hz. now eapply Free_Ecase3.
    - (* Eproj *)
      intros x t n y e IHe self d rho1 rho2 Hpre Henv. cbn [sink].
      destruct (sk_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxd & Hxv).
      assert (Hyd : ~ Dom_map d y).
      { intros Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). simpl in Hoc.
        rewrite Pos.eqb_refl in Hoc. discriminate. }
      eapply preord_exp_proj_compat.
      + eapply div_bound_proj.
      + eapply div_bound_OOT.
      + apply (proj1 Henv); [ now constructor | exact Hyd ].
      + intros m v1 v2 Hlt Hv.
        eapply (IHk m Hlt); [ eapply sk_pre_k_proj; eassumption |].
        eapply senv_ok_set; [ eapply senv_ok_mono; [ eassumption | lia ] | exact Hv | assumption | assumption | | ].
        * intros f Hf Heq. subst. eapply sk_pre_self; [ exact Hpre | reflexivity | now constructor ].
        * intros z Hz Hn. eapply Free_Eproj2; [ congruence | assumption ].
    - (* Eletapp *)
      intros x g ft ys e IHe self d rho1 rho2 Hpre Henv.
      destruct (sk_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (Hxf & Hxd & Hxv).
      assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
      { intros w Hw Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). simpl in Hoc. apply andb_prop in Hoc.
        eapply occ_list_eqb; [ exact (proj1 Hoc) | exact Hw | reflexivity ]. }
      assert (Hsx : forall f, self = Some f -> f <> x).
      { intros f Hf Heq. subst. eapply sk_pre_self; [ exact Hpre | reflexivity | now constructor ]. }
      (* the rest of the term, after both sides have bound [x] *)
      assert (Hk : forall rho2' m v1 v2,
                 m < k -> senv_ok k self d (occurs_free (Eletapp x g ft ys e)) rho1 rho2' ->
                 preord_val cenv P m v1 v2 ->
                 preord_exp cenv P P m (e, M.set x v1 rho1) (sink self d e, M.set x v2 rho2')).
      { intros rho2' m v1 v2 Hlt Henv' Hv.
        eapply (IHk m Hlt); [ eapply sk_pre_k_letapp; eassumption |].
        eapply senv_ok_set; [ eapply senv_ok_mono; [ eassumption | lia ] | exact Hv | assumption | assumption
                              | exact Hsx | ].
        intros z Hz Hn. eapply Free_Eletapp2; [ congruence | assumption ]. }
      destruct (sink_Eletapp self d x g ft ys e)
        as [(f & ft' & zs & Hg & Heq) | [(Hg & Hs & Hocc1 & Hoc & Heq) | (Hg & Heq)]];
        rewrite Heq; clear Heq.
      + (* the result of a delayed call is called *)
        assert (Hgd : Dom_map d g) by (eexists; eassumption).
        destruct (proj1 (proj2 Henv) g f ft' zs Hg)
          as (v1 & v2 & rhoc & B & f0 & vs & xs & eb & rhoc' & c & tr & Hy1 & Hf2 & Hl2 & Hfd & Hs & Hrun & Hv).
        eapply preord_exp_letapp_r; [ exact Hf2 | exact Hl2 | exact Hfd | exact Hs | exact Hrun |].
        assert (Henv' : senv_ok k self d (occurs_free (Eletapp x g ft ys e)) rho1 (M.set g v2 rho2)).
        { eapply senv_ok_tgt; [ exact Henv | exact Hgd | eapply sk_pre_dd; eassumption ]. }
        eapply preord_exp_letapp_compat.
        * eapply div_bound_letapp.
        * eapply div_bound_letapp_OOT.
        * eapply div_bound_OOT.
        * intros w Hw. rewrite Hy1 in Hw. inv Hw. exists v2. split; [ now rewrite M.gss | exact Hv ].
        * eapply senv_ok_args; [ exact Henv' | intros y Hy; constructor; now right | exact Hys ].
        * intros m r1 r2 Hlt Hr. now eapply Hk.
      + (* the call is delayed *)
        assert (Hpre' := sk_pre_delay _ _ _ _ _ _ _ Hpre Hg Hoc).
        destruct Henv as (Ha & Hb & Hc).
        destruct (Hc g Hs) as (rhoc & B & t0 & xs & body & Hgf & Hfd & Hnd).
        assert (Hgd : ~ Dom_map d g) by (intros [b Hb']; unfold delayed in *; congruence).
        assert (Hgx : g <> x) by (now apply Hsx).
        intros r cin cout Hle Hrun.
        destruct (bsf_inv cenv _ _ _ _ _ Hrun) as [[Hlt ->] | (cin0 & cout0 & -> & Hbs)].
        * destruct (bsf_oot0 cenv rho2 (sink self (M.set x (g, ft, ys) d) e)) as [tr Htr].
          exists OOT, 0, tr. split; [ exact Htr | split; [| exact I ] ]. now apply div_bound_oot0.
        * change (cin0 + 1 <= k) in Hle.
          destruct (bs_letapp cenv _ _ _ _ _ _ _ _ _ Hbs)
            as (rho' & fl & f' & vs & xs' & eb & rho'' & Hg1 & Hl & Hfd' & Hs' & Hcase).
          rewrite Hgf in Hg1. injection Hg1 as E1 E2 E3. subst rho' fl f'.
          rewrite Hfd in Hfd'. injection Hfd' as E1 E2 E3. subst t0 xs' eb.
          destruct Hcase as [(v1 & c1 & c2 & tr1 & tr2 & Heq & Hb1 & Hb2) | [-> Hoot]].
          -- (* the call returns *)
             subst cin0.
             (* the target can make the same call *)
             destruct (Ha g ltac:(constructor; now left) Hgd _ Hgf) as (vg2 & Hg2 & Hvg).
             assert (Hall : Forall2 (preord_var_env cenv P k rho1 rho2) ys ys).
             { eapply (senv_ok_args k self d (occurs_free (Eletapp x g ft ys e)));
                 [ | intros y Hy; constructor; now right | exact Hys ].
               split; [ exact Ha | split; [ exact Hb | exact Hc ] ]. }
             edestruct preord_var_env_get_list as (vs2 & Hl2 & Hvs); [ exact Hall | exact Hl |].
             rewrite preord_val_eq in Hvg. destruct vg2 as [? ? | rhoc2 B2 g2 | ? | ?]; try contradiction.
             edestruct (Hvg vs vs2 (k - 1) ft xs body rho'') as (xs2 & e2 & rho2c & Hfd2 & Hs2 & Hbody);
               [ eapply Forall2_length; exact Hvs | exact Hfd | symmetry; exact Hs' |].
             assert (Hvs' : Forall2 (preord_val cenv P (k - 1)) vs vs2).
             { eapply Forall2_monotonic; [| exact Hvs ].
               intros a b Hab. eapply preord_val_monotonic; [ exact Hab | lia ]. }
             assert (Hc1 : c1 <= k - 1) by lia.
             destruct (Hbody ltac:(lia) Hvs' (Res v1) c1 tr1 Hc1 Hb1) as (r2 & c1' & tr1' & Hrun2 & _ & Hres2).
             destruct r2 as [| v2]; [ destruct Hres2 |].
             assert (Hv12 : preord_val cenv P (k - 1 - c1) v1 v2) by exact Hres2.
             assert (Hrel : preord_exp cenv P P (k - 1 - c1) (e, M.set x v1 rho1)
                                       (sink self (M.set x (g, ft, ys) d) e, rho2)).
             { eapply (IHk (k - 1 - c1) ltac:(lia)); [ exact Hpre' |].
               split; [| split ].
               - intros z Hz Hzd.
                 assert (Hzx : z <> x) by (intros ->; apply Hzd; apply Dom_set_eq).
                 eapply preord_var_env_get_eq.
                 + eapply preord_var_env_monotonic; [ apply Ha | lia ].
                   * eapply Free_Eletapp2; [ congruence | exact Hz ].
                   * intros Hd. apply Hzd. now apply Dom_set_r.
                 + now rewrite M.gso.
                 + reflexivity.
               - intros y f1 ft1 zs1 Hy. destruct (Pos.eq_dec y x) as [-> | Hyx].
                 + rewrite M.gss in Hy. injection Hy as E1 E2 E3. subst f1 ft1 zs1.
                   exists v1, v2. do 9 eexists.
                   split; [ now rewrite M.gss |]. split; [ exact Hg2 |]. split; [ exact Hl2 |].
                   split; [ exact Hfd2 |]. split; [ symmetry; exact Hs2 |]. split; [ exact Hrun2 | exact Hv12 ].
                 + rewrite M.gso in Hy by assumption.
                   eapply pend_ok_env;
                     [ eapply pend_ok_mono; [ now eapply Hb | lia ] | | reflexivity | reflexivity ].
                   now rewrite M.gso.
               - eapply self_ok_env; [ exact Hc |]. intros f1 Hf1. rewrite M.gso; [ reflexivity |].
                 now apply Hsx. }
             assert (Hle2 : c2 <= k - 1 - c1) by lia.
             destruct (Hrel r c2 tr2 Hle2 Hb2) as (r2 & cin2 & cout2 & Hrun2' & HP2 & Hres2').
             exists r2, cin2, cout2. split; [ exact Hrun2' | split ].
             ++ eapply div_bound_letapp_l; [ exact Hgf | exact Hl | exact Hfd | exact Hs' | exact Hb1 | exact HP2 ].
             ++ eapply preord_res_monotonic; [ exact Hres2' |].
                change (k - (c1 + c2 + 1) <= k - 1 - c1 - c2). lia.
          -- (* the call runs out of fuel *)
             destruct (bsf_oot0 cenv rho2 (sink self (M.set x (g, ft, ys) d) e)) as [tr Htr].
             exists OOT, 0, tr. split; [ exact Htr | split; [| exact I ] ].
             eapply div_bound_letapp_oot_l; [ exact Hgf | exact Hl | exact Hfd | exact Hs' | | eauto ].
             eapply Hnd. exact Hs'.
      + (* the call is kept *)
        assert (Hgd : ~ Dom_map d g) by (intros [b Hb']; unfold delayed in *; congruence).
        eapply preord_exp_letapp_compat.
        * eapply div_bound_letapp.
        * eapply div_bound_letapp_OOT.
        * eapply div_bound_OOT.
        * apply (proj1 Henv); [ constructor; now left | exact Hgd ].
        * eapply senv_ok_args; [ exact Henv | intros y Hy; constructor; now right | exact Hys ].
        * intros m r1 r2 Hlt Hr. now eapply Hk.
    - (* Efun *)
      intros B _ e IHe self d rho1 rho2 Hpre Henv. cbn [sink].
      assert (HpreB := sk_pre_fun_B _ _ _ _ Hpre).
      assert (Hbd : forall w, bound_var_fundefs B w -> ~ Dom_map d w).
      { intros w Hw. now destruct (sk_pre_bound _ _ _ w Hpre ltac:(now constructor)) as (_ & H1 & H2). }
      assert (Hbv : forall w, bound_var_fundefs B w -> ~ dvars d w).
      { intros w Hw. now destruct (sk_pre_bound _ _ _ w Hpre ltac:(now constructor)) as (_ & H1 & H2). }
      assert (Hnames : forall w, name_in_fundefs B w -> bound_var_fundefs B w).
      { intros w Hw. now apply name_in_fundefs_bound_var_fundefs. }
      assert (Hclo : forall j, j <= k -> forall f, name_in_fundefs B f ->
                 preord_val cenv P j (Vfun rho1 B f) (Vfun rho2 (sink_fds d B) f)).
      { eapply sk_rel_funs; [ exact IHk | exact HpreB |].
        eapply senv_ok_antimon; [ exact Henv |]. intros z Hz. now eapply Free_Efun2. }
      eapply preord_exp_fun_compat; [ eapply div_bound_OOT | eapply div_bound_fun |].
      eapply preord_exp_monotonic with (k := k); [| lia ].
      eapply IHe; [ eapply sk_pre_fun_k; eassumption |].
      split; [| split ].
      + intros z Hz Hzd. destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
        * intros v1 Hg1. rewrite def_funs_eq in Hg1 by assumption. inv Hg1.
          rewrite def_funs_eq by (now apply sink_names_r).
          eexists. split; [ reflexivity |]. apply Hclo; [ lia | assumption ].
        * eapply preord_var_env_get_eq.
          -- apply (proj1 Henv); [ now eapply Free_Efun1 | exact Hzd ].
          -- now apply def_funs_neq.
          -- apply def_funs_neq. intros Hc. apply Hn. eapply sink_names_l. exact Hc.
      + intros y f ft zs Hy.
        eapply pend_ok_env; [ now eapply (proj1 (proj2 Henv)) | | | ].
        * apply def_funs_neq. intros Hc. eapply Hbd; [ apply Hnames; exact Hc | eexists; eassumption ].
        * apply def_funs_neq. intros Hc. apply sink_names_l in Hc.
          eapply Hbv; [ apply Hnames; exact Hc |]. do 4 eexists. split; [ eassumption | now left ].
        * intros z Hz. apply def_funs_neq. intros Hc. apply sink_names_l in Hc.
          eapply Hbv; [ apply Hnames; exact Hc |]. do 4 eexists. split; [ eassumption | now right ].
      + eapply self_ok_env; [ exact (proj2 (proj2 Henv)) |]. intros f Hf.
        apply def_funs_neq. intros Hc. eapply sk_pre_self; [ exact Hpre | exact Hf |].
        constructor. now apply Hnames.
    - (* Eapp *)
      intros g ft ys self d rho1 rho2 Hpre Henv.
      assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
      { intros w Hw Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). simpl in Hoc.
        eapply occ_list_eqb; [ exact Hoc | exact Hw | reflexivity ]. }
      destruct (sink_Eapp self d g ft ys) as [(f & ft' & zs & Hg & Heq) | (Hg & Heq)]; rewrite Heq; clear Heq.
      + (* the result of a delayed call is called *)
        assert (Hgd : Dom_map d g) by (eexists; eassumption).
        destruct (proj1 (proj2 Henv) g f ft' zs Hg)
          as (v1 & v2 & rhoc & B & f0 & vs & xs & eb & rhoc' & c & tr & Hy1 & Hf2 & Hl2 & Hfd & Hs & Hrun & Hv).
        eapply preord_exp_letapp_r; [ exact Hf2 | exact Hl2 | exact Hfd | exact Hs | exact Hrun |].
        assert (Henv' : senv_ok k self d (occurs_free (Eapp g ft ys)) rho1 (M.set g v2 rho2)).
        { eapply senv_ok_tgt; [ exact Henv | exact Hgd | eapply sk_pre_dd; eassumption ]. }
        eapply preord_exp_app_compat.
        * eapply div_bound_app.
        * eapply div_bound_OOT.
        * intros w Hw. rewrite Hy1 in Hw. inv Hw. exists v2. split; [ now rewrite M.gss | exact Hv ].
        * eapply senv_ok_args; [ exact Henv' | intros y Hy; now constructor | exact Hys ].
      + assert (Hgd : ~ Dom_map d g) by (intros [b Hb']; unfold delayed in *; congruence).
        eapply preord_exp_app_compat.
        * eapply div_bound_app.
        * eapply div_bound_OOT.
        * apply (proj1 Henv); [ now constructor | exact Hgd ].
        * eapply senv_ok_args; [ exact Henv | intros y Hy; now constructor | exact Hys ].
    - (* Eprim_val *)
      intros x p e IHe self d rho1 rho2 Hpre Henv. cbn [sink].
      destruct (sk_pre_bound _ _ _ x Hpre ltac:(now constructor)) as (_ & Hxd & Hxv).
      eapply preord_exp_prim_val_compat.
      + eapply div_bound_primval.
      + eapply div_bound_OOT.
      + intros m Hlt. eapply (IHk m Hlt); [ eapply sk_pre_k_prim_val; eassumption |].
        eapply senv_ok_set; [ eapply senv_ok_mono; [ eassumption | lia ] | | assumption | assumption | | ].
        * rewrite preord_val_eq. reflexivity.
        * intros f Hf Heq. subst. eapply sk_pre_self; [ exact Hpre | reflexivity | now constructor ].
        * intros z Hz Hn. eapply Free_Eprim_val; [ congruence | assumption ].
    - (* Eprim *)
      intros x p ys e IHe self d rho1 rho2 Hpre Henv. cbn [sink].
      assert (Hys : forall w, List.In w ys -> ~ Dom_map d w).
      { intros w Hw Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). simpl in Hoc. apply andb_prop in Hoc.
        eapply occ_list_eqb; [ exact (proj1 Hoc) | exact Hw | reflexivity ]. }
      eapply preord_exp_prim_compat.
      + eapply div_bound_OOT.
      + eapply senv_ok_args; [ eassumption | intros y Hy; now constructor | exact Hys ].
    - (* Ehalt *)
      intros x self d rho1 rho2 Hpre Henv. cbn [sink].
      assert (Hxd : ~ Dom_map d x).
      { intros Hd. assert (Hoc := sk_pre_oc _ _ _ _ Hpre Hd). simpl in Hoc.
        rewrite Pos.eqb_refl in Hoc. discriminate. }
      eapply preord_exp_halt_compat.
      + eapply div_bound_OOT.
      + eapply div_bound_base.
      + apply (proj1 Henv); [ now constructor | exact Hxd ].
  Qed.

End SinkSem.


(** * The top-level theorem *)

Lemma Dom_empty_delayed z : ~ Dom_map (M.empty delayed) z.
Proof. intros [b Hb]. rewrite M.gempty in Hb. discriminate. Qed.

Lemma dvars_empty z : ~ dvars (M.empty delayed) z.
Proof. intros (y & f & ft & zs & Hy & _). rewrite M.gempty in Hy. discriminate. Qed.

Ltac empty_dom :=
  exfalso;
  match goal with
  | H : Ensembles.In _ (Dom_map (M.empty delayed)) ?z |- _ => exact (Dom_empty_delayed z H)
  | H : Dom_map (M.empty delayed) ?z |- _ => exact (Dom_empty_delayed z H)
  | H : Ensembles.In _ (dvars (M.empty delayed)) ?z |- _ => exact (dvars_empty z H)
  | H : dvars (M.empty delayed) ?z |- _ => exact (dvars_empty z H)
  end.

Theorem sink_correct_top cenv e :
  well_scoped e ->
  well_scoped (sink None (M.empty _) e) /\
  occurs_free (sink None (M.empty _) e) \subset occurs_free e /\
  bound_var (sink None (M.empty _) e) \subset bound_var e /\
  (forall k rho1 rho2,
      preord_env_P cenv (div_bound cenv) (occurs_free e) k rho1 rho2 ->
      binding_in_map (occurs_free e) rho1 ->
      preord_exp cenv (div_bound cenv) (div_bound cenv) k (e, rho1) (sink None (M.empty _) e, rho2)).
Proof.
  intros [Hub Hdis].
  assert (Hpre : sk_pre None (M.empty delayed) e).
  { split; [ assumption | split; [ assumption | split; [| split; [| split ] ] ] ].
    - constructor. intros z Hz. inv Hz.
      match goal with H : Ensembles.In _ (_ :|: _) z |- _ => inv H end; empty_dom.
    - intros y Hy. empty_dom.
    - constructor. intros z Hz. inv Hz. empty_dom.
    - intros f Hf. discriminate. }
  assert (Hfv : occurs_free (sink None (M.empty _) e) \subset occurs_free e).
  { intros z Hz.
    assert (Hoc : forall y, Dom_map (M.empty delayed) y -> only_called y e = true).
    { intros y Hy. empty_dom. }
    destruct (proj1 sink_fv e None (M.empty delayed) Hoc z Hz) as [[Hf _] | Hd]; [ exact Hf |].
    empty_dom. }
  assert (Hbv : bound_var (sink None (M.empty _) e) \subset bound_var e).
  { intros z Hz. apply sink_bv_exp in Hz. destruct Hz as [Hz | [Hz _]]; [ assumption |]. empty_dom. }
  split; [| split; [ exact Hfv | split; [ exact Hbv |] ] ].
  - split.
    + apply sink_ub; [ assumption | |].
      * constructor. intros z Hz. inv Hz. empty_dom.
      * intros y Hy. empty_dom.
    + eapply Disjoint_Included; [ exact Hfv | exact Hbv | exact Hdis ].
  - intros k rho1 rho2 Henv Hbind. eapply sk_rel_all; [ exact Hpre |].
    split; [| split ].
    + intros z Hz _. now apply Henv.
    + intros y f ft zs Hy. rewrite M.gempty in Hy. discriminate.
    + intros f Hf. discriminate.
Qed.
