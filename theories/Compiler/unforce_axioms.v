(** Correctness of [unforce_axioms], which drops the [iBox] argument of calls to constants
    without body (axioms and constants implemented in C). *)
From Stdlib Require Import List ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils MRSquash.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Erasure Require Import EPrimitive EAst EAstUtils EInduction ELiftSubst ECSubst
  EGlobalEnv EWellformed EWcbvEval.
From MetaRocq.Erasure Require EProgram.
From CertiRocq.Compiler Require Import metarocq_pipeline.
Import ListNotations.

Definition unforce_decl extracted Σ0 (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl {| cst_body := option_map (unforce_axioms extracted Σ0) cb.(cst_body) |}
  | InductiveDecl idecl => InductiveDecl idecl
  end.

Lemma unforce_axioms_env_map extracted Σ :
  unforce_axioms_env extracted Σ = map (on_snd (unforce_decl extracted Σ)) Σ.
Proof. apply: map_ext => -[kn []] //. Qed.

Section Unforce.
  Context (extracted : list kername) (Σ0 : global_context).
  Notation uf := (unforce_axioms extracted Σ0).
  Notation envu Σ := (map (on_snd (unforce_decl extracted Σ0)) Σ).

  (** The heads that [unforce_axioms] removes the [iBox] argument from *)
  Definition unforced t := match t with tConst kn => unforce extracted Σ0 kn | _ => false end.

  (** The invariant: the argument of an unforced constant is closed, so substitution does not
      turn it into [iBox]. *)
  Fixpoint ucl (t : term) : bool :=
    match t with
    | tApp (tConst kn) arg => (unforce extracted Σ0 kn ==> closedn 0 arg) && ucl arg
    | tApp fn arg => ucl fn && ucl arg
    | tLambda _ b | tProj _ b | tLazy b | tForce b => ucl b
    | tLetIn _ d b => ucl d && ucl b
    | tConstruct _ _ args | tEvar _ args => forallb ucl args
    | tCase _ m brs => ucl m && forallb (fun br => ucl br.2) brs
    | tFix mfix _ | tCoFix mfix _ => forallb (fun d => ucl d.(dbody)) mfix
    | tPrim p => test_prim ucl p
    | tVar _ | tRel _ | tBox | tConst _ => true
    end.

  Lemma unforce_axioms_tApp f a :
    uf (tApp f a) = if unforced f && is_iBox a then f else tApp (uf f) (uf a).
  Proof. by case: f. Qed.

  Lemma ucl_tApp f a : ucl (tApp f a) = (unforced f ==> closedn 0 a) && ucl f && ucl a.
  Proof. case: f => //= *; by rewrite ?andbT. Qed.

  Lemma unforced_csubst a k t :
    ~~ unforced a -> unforced (csubst a k t) = unforced t.
  Proof. case: t => //= n. case: Nat.compare => //. by move/negbTE. Qed.

  Lemma closedn_unforce k t : closedn k t -> closedn k (uf t).
  Proof.
    induction t in k |- * using term_forall_list_ind => h; try rewrite unforce_axioms_tApp;
      cbn [unforce_axioms_gen closedn] in h |- *; rtoProp; rewrite ?length_map; intuition auto;
      try solve_all.
    - case: ifP => _ /=; first by []. rtoProp; auto.
    - case: p H => tg m. depelim m => h; depelim h; constructor => //=.
      case: p => -[ihd hd] hv. split; first exact: ihd. solve_all.
  Qed.

  Lemma unforce_axioms_csubst a k t :
    ~~ unforced a -> ucl t ->
    uf (csubst a k t) = csubst (uf a) k (uf t).
  Proof.
    move=> ha.
    induction t in k |- * using term_forall_list_ind => hu; cbn [csubst];
      try (rewrite ucl_tApp in hu; rewrite !unforce_axioms_tApp unforced_csubst //);
      cbn [ucl unforce_axioms_gen csubst] in hu |- *; rtoProp; try solve [f_equal; eauto].
    - by case: Nat.compare.
    - f_equal. rewrite !map_map. solve_all.
    - case hf: (unforced t1).
      + move: H H0 H1; rewrite hf /= => hcl _ _.
        rewrite (csubst_closed _ _ _ (closed_upwards _ hcl ltac:(lia))).
        case: t1 hf {IHt1} => //= kn _. case: is_iBox => //=.
        by rewrite (csubst_closed _ _ _ (closed_upwards _ (closedn_unforce _ _ hcl) ltac:(lia))).
      + cbn. f_equal; eauto.
    - f_equal. rewrite !map_map. solve_all.
    - f_equal; eauto. rewrite !map_map. solve_all.
    - f_equal. rewrite !map_map length_map. solve_all. rewrite /map_def /=. f_equal; eauto.
    - f_equal. rewrite !map_map length_map. solve_all. rewrite /map_def /=. f_equal; eauto.
    - f_equal. depelim X; try reflexivity.
      rewrite /map_prim /= /map_array_model /=. destruct p as [hd hv].
      move: hu; rewrite /test_prim /= /test_array_model /= => /andP [hd' hv'].
      rewrite hd //. do 3 f_equal. rewrite !map_map. solve_all.
  Qed.

  Lemma ucl_csubst a k t : ~~ unforced a -> ucl a -> ucl t -> ucl (csubst a k t).
  Proof.
    move=> ha hua.
    induction t in k |- * using term_forall_list_ind => hu; cbn [csubst];
      try (rewrite ucl_tApp in hu; rewrite ucl_tApp unforced_csubst //);
      cbn [ucl csubst] in hu |- *; rtoProp; intuition auto; try solve [solve_all].
    - by case: Nat.compare.
    - 
      case hf: (unforced t1) H => /= hcl; last by rtoProp; auto.
      rewrite (csubst_closed _ _ _ (closed_upwards _ hcl ltac:(lia))). rtoProp; auto.
    all: try solve [rewrite ?forallb_map; solve_all].
    - move: hu; rewrite /test_prim /map_prim. depelim X => //=.
      rewrite /test_array_model /= => /andP [hd hv]. case: p => IHd IHv.
      apply/andP; split; first exact: IHd. rewrite forallb_map. solve_all.
  Qed.

  Notation ok a := (~~ unforced a && ucl a).

  Lemma unforce_axioms_substl l t :
    All (fun a => ok a) l -> ucl t ->
    uf (substl l t) = substl (map uf l) (uf t) /\ ucl (substl l t).
  Proof.
    rewrite /substl. move=> h; elim: h t => //= a l0 /andP [ha hua] hl ih t hu.
    rewrite -unforce_axioms_csubst //. apply: ih. exact: ucl_csubst.
  Qed.

  Lemma unforced_mkApps f l : unforced (mkApps f l) = unforced f && (if l is [] then true else false).
  Proof.
    case: l f => [|x l] f /=; first by rewrite andbT.
    rewrite andbF. by elim/@rev_ind: l => //= y l _; rewrite mkApps_app.
  Qed.

  Lemma ucl_mkApps f l : ~~ unforced f -> ucl (mkApps f l) = ucl f && forallb ucl l.
  Proof.
    elim: l f => [|a l ih] f hf /=; first by rewrite andbT.
    rewrite ih // ucl_tApp (negbTE hf) /=. by rewrite andbA.
  Qed.

  Lemma unforce_axioms_mkApps f l :
    ~~ unforced f -> uf (mkApps f l) = mkApps (uf f) (map uf l).
  Proof.
    elim: l f => [|a l ih] f hf //=. by rewrite ih // unforce_axioms_tApp (negbTE hf).
  Qed.

  Lemma fix_subst_ok mfix : forallb (fun d => ucl d.(dbody)) mfix -> All (fun a => ok a) (fix_subst mfix).
  Proof. rewrite /fix_subst => h. elim: #|mfix| => //= n ih. constructor => //=. Qed.

  Lemma cofix_subst_ok mfix : forallb (fun d => ucl d.(dbody)) mfix -> All (fun a => ok a) (cofix_subst mfix).
  Proof. rewrite /cofix_subst => h. elim: #|mfix| => //= n ih. constructor => //=. Qed.

  Lemma unforce_axioms_fix_subst mfix :
    map uf (fix_subst mfix) = fix_subst (map (map_def uf) mfix).
  Proof. rewrite /fix_subst length_map. elim: #|mfix| => //= n ih. by rewrite ih. Qed.

  Lemma unforce_axioms_cofix_subst mfix :
    map uf (cofix_subst mfix) = cofix_subst (map (map_def uf) mfix).
  Proof. rewrite /cofix_subst length_map. elim: #|mfix| => //= n ih. by rewrite ih. Qed.

  Lemma unforce_axioms_cunfold_fix mfix idx narg fn :
    forallb (fun d => ucl d.(dbody)) mfix ->
    cunfold_fix mfix idx = Some (narg, fn) ->
    cunfold_fix (map (map_def uf) mfix) idx = Some (narg, uf fn) /\ ucl fn.
  Proof.
    rewrite /cunfold_fix nth_error_map => hm. case h: nth_error => [d|] //= [<- <-].
    have hd : ucl d.(dbody) by move/forallb_All: hm => /(nth_error_all h).
    have [-> ?] := unforce_axioms_substl _ _ (fix_subst_ok _ hm) hd.
    by rewrite unforce_axioms_fix_subst.
  Qed.

  Lemma unforce_axioms_cunfold_cofix mfix idx narg fn :
    forallb (fun d => ucl d.(dbody)) mfix ->
    cunfold_cofix mfix idx = Some (narg, fn) ->
    cunfold_cofix (map (map_def uf) mfix) idx = Some (narg, uf fn) /\ ucl fn.
  Proof.
    rewrite /cunfold_cofix nth_error_map => hm. case h: nth_error => [d|] //= [<- <-].
    have hd : ucl d.(dbody) by move/forallb_All: hm => /(nth_error_all h).
    have [-> ?] := unforce_axioms_substl _ _ (cofix_subst_ok _ hm) hd.
    by rewrite unforce_axioms_cofix_subst.
  Qed.

  Lemma unforce_axioms_iota_red pars args br :
    All (fun a => ok a) args -> ucl br.2 ->
    uf (iota_red pars args br) = iota_red pars (map uf args) (br.1, uf br.2) /\
    ucl (iota_red pars args br).
  Proof.
    move=> h hb. rewrite /iota_red -map_skipn -map_rev.
    apply: unforce_axioms_substl => //. apply: All_rev. by apply: All_skipn.
  Qed.

  Lemma lookup_env_unforce Σ kn :
    lookup_env (envu Σ) kn = option_map (unforce_decl extracted Σ0) (lookup_env Σ kn).
  Proof. elim: Σ => //= -[kn' d] Σ ih /=. by case: eqb. Qed.

  Lemma lookup_minductive_unforce Σ kn : lookup_minductive (envu Σ) kn = lookup_minductive Σ kn.
  Proof. rewrite /lookup_minductive lookup_env_unforce. by case: lookup_env => // -[]. Qed.

  Lemma lookup_inductive_unforce Σ ind : lookup_inductive (envu Σ) ind = lookup_inductive Σ ind.
  Proof. by rewrite /lookup_inductive lookup_minductive_unforce. Qed.

  Lemma lookup_constructor_unforce Σ ind c :
    lookup_constructor (envu Σ) ind c = lookup_constructor Σ ind c.
  Proof. by rewrite /lookup_constructor lookup_inductive_unforce. Qed.

  Lemma constructor_isprop_pars_decl_unforce Σ ind c :
    constructor_isprop_pars_decl (envu Σ) ind c = constructor_isprop_pars_decl Σ ind c.
  Proof. by rewrite /constructor_isprop_pars_decl lookup_constructor_unforce. Qed.

  Lemma inductive_isprop_and_pars_unforce Σ ind :
    inductive_isprop_and_pars (envu Σ) ind = inductive_isprop_and_pars Σ ind.
  Proof. by rewrite /inductive_isprop_and_pars lookup_inductive_unforce. Qed.

  Lemma is_coind_unforce Σ kn : is_coind (envu Σ) kn = is_coind Σ kn.
  Proof. by rewrite /is_coind /lookup_inductive_kind lookup_minductive_unforce. Qed.
End Unforce.

Lemma mkApps_tApp_not_unforced extracted Σ f a l : unforced extracted Σ (mkApps (tApp f a) l) = false.
Proof. by elim: l f a => //= x l ih f a; apply: ih. Qed.

Lemma value_not_unforced {wfl : WcbvFlags} extracted Σ Σ' v : value Σ v -> ~~ unforced extracted Σ' v.
Proof.
  destruct 1 as [t ha| |f args _ hargs _] => //=.
  - case: ha => [t' |p _] //. by case: t'.
  - case: args hargs => //= a l _. by rewrite mkApps_tApp_not_unforced.
Qed.

Lemma eval_not_unforced {wfl : WcbvFlags} extracted Σ Σ' t v : eval Σ t v -> ~~ unforced extracted Σ' v.
Proof. move/eval_to_value. exact: value_not_unforced. Qed.

Section Eval.
  Context {wfl : WcbvFlags} (extracted : list kername) (Σ : global_context).
  Notation uf := (unforce_axioms extracted Σ).
  Notation unforced := (unforced extracted Σ).
  Notation ucl := (ucl extracted Σ).
  Notation ok a := (~~ unforced a && ucl a).

  (** Extracted constants are axioms (cf. [strip_prim_bodies]) *)
  Hypothesis extracted_bodiless :
    forall kn decl, In kn extracted -> declared_constant Σ kn decl -> cst_body decl = None.
  Hypothesis ucl_env :
    forall kn decl b, declared_constant Σ kn decl -> cst_body decl = Some b -> ucl b.

  Lemma unforce_bodiless kn decl :
    unforce extracted Σ kn -> declared_constant Σ kn decl -> cst_body decl = None.
  Proof.
    rewrite /unforce_gen /declared_constant /lookup_constant => /orP [h|h] hd.
    - apply existsb_exists in h as [kn' [hin he]]. apply eqb_eq in he. subst kn'.
      exact: extracted_bodiless hin hd.
    - by rewrite hd /= in h; case: (cst_body decl) h.
  Qed.

  Lemma eval_unforced t v : eval Σ t v -> unforced t -> False.
  Proof.
    case: t => //= kn ev hu. depelim ev; last by [].
    by rewrite (unforce_bodiless _ _ hu isdecl) in e.
  Qed.

  Lemma eval_tApp_head f a v : eval Σ (tApp f a) v -> ∑ v', eval Σ f v'.
  Proof. move=> ev; depelim ev; try by eexists; eassumption. by []. Qed.

  Lemma eval_mkApps_unforced f l v : eval Σ (mkApps f l) v -> unforced f -> False.
  Proof.
    elim/@rev_ind: l v => [|a l ih] v; first exact: eval_unforced.
    rewrite mkApps_app /= => /eval_tApp_head [v' ev]. exact: ih ev.
  Qed.

  Lemma unforce_axioms_tApp_eval f a v : eval Σ f v -> uf (tApp f a) = tApp (uf f) (uf a).
  Proof.
    move=> ev. rewrite unforce_axioms_tApp. case h: unforced => //=.
    case: (eval_unforced _ _ ev h).
  Qed.

  Lemma eval_ok t v : eval Σ t v -> ucl v -> ok v.
  Proof. move=> ev ->. by rewrite (eval_not_unforced _ _ _ _ _ ev). Qed.

  Lemma values_ok l : All (value Σ) l -> forallb ucl l -> All (fun a => ok a) l.
  Proof.
    move=> h; elim: h => //= x l0 hx _ ih /andP [h1 h2]. constructor; last exact: ih.
    by rewrite (value_not_unforced _ _ _ _ hx).
  Qed.

  Notation envu := (map (on_snd (unforce_decl extracted Σ)) Σ).

  Lemma unforce_axioms_atom t : atom Σ t -> atom envu (uf t).
  Proof. case: t => //= ind c [] //=. by rewrite lookup_constructor_unforce. Qed.

  Lemma value_tConstruct_args ind c args : value Σ (tConstruct ind c args) -> All (value Σ) args.
  Proof.
    move=> h; depelim h.
    - depelim a. by case: args i.
    - assumption.
    - exfalso. clear -H n. induction args0 using rev_ind => //. by rewrite mkApps_app in H.
  Qed.

  Lemma eval_mkApps_construct_ok t ind c args :
    eval Σ t (mkApps (tConstruct ind c []) args) -> forallb ucl args -> All (fun a => ok a) args.
  Proof. move/eval_to_value/value_mkApps_values => h. exact: values_ok (h eq_refl). Qed.

  Lemma eval_construct_ok t ind c args :
    eval Σ t (tConstruct ind c args) -> forallb ucl args -> All (fun a => ok a) args.
  Proof. move/eval_to_value/value_tConstruct_args. exact: values_ok. Qed.

  Lemma repeat_box_ok n : All (fun a => ok a) (repeat tBox n).
  Proof. elim: n => //= n ih. by constructor. Qed.

  Lemma map_unforce_repeat_box n : map uf (repeat tBox n) = repeat tBox n.
  Proof. by elim: n => //= n ->. Qed.

  (** A head that evaluates is not an unforced constant *)
  Lemma eval_mkApps_tApp_not_unforced fn l a v :
    eval Σ (tApp (mkApps fn l) a) v -> ~~ unforced fn.
  Proof.
    move=> ev. apply/negP => hu.
    have ev' : eval Σ (mkApps fn (l ++ [a])) v by rewrite mkApps_app.
    exact: eval_mkApps_unforced ev' hu.
  Qed.

  Lemma eval_mkApps_not_unforced fn l v : eval Σ (mkApps fn l) v -> ~~ unforced fn.
  Proof. move=> ev. apply/negP => hu. exact: eval_mkApps_unforced ev hu. Qed.

  Lemma all2_over_eval {l l'} (a : All2_Set (eval Σ) l l') :
    All2_over a (fun t v _ => ucl t -> ucl v × eval envu (uf t) (uf v)) ->
    forallb ucl l -> forallb ucl l' × All2_Set (eval envu) (map uf l) (map uf l').
  Proof.
    move=> /(fst (All2_over_undep _ (fun t v => ucl t -> ucl v × eval envu (uf t) (uf v)))) h.
    elim: h => [|x y l0 l0' hxy _ ih] /=; first by split.
    move=> /andP [hx hl]. have [hy ey] := hxy hx. have [hl' el] := ih hl.
    split; [by rewrite hy hl' | by constructor].
  Qed.

  #[local] Ltac sp := repeat match goal with
    | ih : is_true (ucl ?t) -> _, h : is_true (ucl ?t) |- _ =>
        let u := fresh "u" in let e := fresh "e" in move: {ih} (ih h) => [u e]
    end.
  #[local] Ltac rw_app := repeat match goal with
    | h : eval Σ ?f _ |- context [uf (tApp ?f ?a)] => rewrite (unforce_axioms_tApp_eval f a _ h)
    end.
  #[local] Ltac nu := match goal with h : eval _ ?x ?y |- is_true (~~ unforced ?y) =>
    exact: (eval_not_unforced _ _ _ _ _ h) end.
  #[local] Ltac hm := match goal with h : is_true (forallb (fun d => ucl (dbody d)) _) |- _ => exact h end.
  #[local] Ltac rw_hyp := match goal with h : ?x = _ |- context [?x] => rewrite h end.

  (** [unforce_axioms] preserves evaluation, given that every unforced constant is bodiless
      and applied to closed arguments only *)
  Theorem unforce_axioms_eval t v : eval Σ t v -> ucl t -> ucl v * eval envu (uf t) (uf v).
  Proof.
    induction 1 => hu; rewrite ?ucl_tApp in hu; cbn [ucl] in hu; rtoProp; rw_app; sp.
    - split => //. exact: eval_box e0 e.
    - have na' : ~~ unforced a' by nu.
      have hb : ucl b by match goal with h : is_true (ucl (tLambda _ _)) |- _ => exact h end.
      have hs : ucl (csubst a' 0 b) by apply: ucl_csubst.
      move: IHeval3 => /(_ hs) [? e3].
      rewrite unforce_axioms_csubst // in e3. split => //. eapply eval_beta; tea.
    - have na' : ~~ unforced b0' by nu.
      have hs : ucl (csubst b0' 0 b1) by apply: ucl_csubst.
      move: IHeval2 => /(_ hs) [? e2].
      rewrite unforce_axioms_csubst // in e2. split => //. eapply eval_zeta; tea.
    - rewrite unforce_axioms_mkApps // in e0. rewrite ucl_mkApps // in u. rtoProp.
      have hok := eval_mkApps_construct_ok _ _ _ _ H H4.
      have hb : ucl br.2 by move/forallb_All: H2 => /(nth_error_all e2).
      have [hr hu'] := unforce_axioms_iota_red _ _ pars args br hok hb.
      move: IHeval2 => /(_ hu') [? e5]. split => //. cbn [unforce_axioms_gen] in e0 |- *.
      eapply eval_iota with (args := map uf args) (br := (br.1, uf br.2)); tea.
      + rewrite constructor_isprop_pars_decl_unforce; eassumption.
      + by rewrite nth_error_map; rw_hyp.
      + by rewrite length_map.
      + by rewrite -map_skipn length_map.
      + by rewrite -hr.
    - cbn [ucl unforce_axioms_gen] in u, e0. have hok := eval_construct_ok _ _ _ _ H u.
      have hb : ucl br.2 by move/forallb_All: H2 => /(nth_error_all e2).
      have [hr hu'] := unforce_axioms_iota_red _ _ pars args br hok hb.
      move: IHeval2 => /(_ hu') [? e5]. split => //. cbn [unforce_axioms_gen].
      eapply eval_iota_block with (args := map uf args) (br := (br.1, uf br.2)); tea.
      + rewrite constructor_isprop_pars_decl_unforce; eassumption.
      + by rewrite nth_error_map; rw_hyp.
      + by rewrite length_map.
      + by rewrite -map_skipn length_map.
      + by rewrite -hr.
    - subst brs. match goal with h : eval Σ (substl _ ?g) _ |- _ => rename g into fb end.
      have hf : ucl fb by move: H2 => /= /andP [].
      have [hr hu'] := unforce_axioms_substl _ _ _ fb (repeat_box_ok #|n|) hf.
      move: IHeval2 => /(_ hu') [? e2]. split => //. cbn [unforce_axioms_gen map].
      eapply eval_iota_sing; tea.
      + rewrite inductive_isprop_and_pars_unforce; eassumption.
      + reflexivity.
      + by rewrite -(map_unforce_repeat_box #|n|) -hr.
    - rewrite unforce_axioms_mkApps // in e0. rewrite ucl_mkApps // in u0. cbn [ucl] in u0. rtoProp.
      have [hc hfn] := unforce_axioms_cunfold_fix _ _ _ _ _ _ ltac:(hm) e1.
      have nfn := eval_mkApps_tApp_not_unforced _ _ _ _ H1.
      have hu' : ucl (tApp (mkApps fn argsv) av).
      { rewrite ucl_tApp unforced_mkApps (negbTE nfn) ucl_mkApps //. by rtoProp. }
      move: IHeval3 => /(_ hu') [? e3]. split => //.
      rewrite unforce_axioms_tApp unforced_mkApps (negbTE nfn) /= unforce_axioms_mkApps // in e3.
      eapply eval_fix; tea. by rewrite length_map.
    - rewrite unforce_axioms_mkApps // in e0. rewrite ucl_mkApps // in u0. cbn [ucl] in u0. rtoProp.
      have [hc hfn] := unforce_axioms_cunfold_fix _ _ _ _ _ _ ltac:(hm) e1.
      split.
      { rewrite ucl_tApp unforced_mkApps /= ucl_mkApps //=. by rtoProp. }
      rewrite unforce_axioms_tApp unforced_mkApps /= unforce_axioms_mkApps //=.
      eapply eval_fix_value; tea. by rewrite length_map.
    - cbn [ucl] in u0. have [hc hfn] := unforce_axioms_cunfold_fix _ _ _ _ _ _ u0 e0.
      have nfn := eval_mkApps_tApp_not_unforced fn [] _ _ H1.
      have hu' : ucl (tApp fn av) by rewrite ucl_tApp (negbTE nfn); rtoProp.
      move: IHeval3 => /(_ hu') [? e3]. split => //.
      rewrite unforce_axioms_tApp (negbTE nfn) /= in e3. eapply eval_fix'; tea.
    - rewrite unforce_axioms_mkApps // in e. rewrite ucl_mkApps // in u. cbn [ucl] in u. rtoProp.
      have [hc hfn] := unforce_axioms_cunfold_cofix _ _ _ _ _ _ ltac:(hm) e0.
      have nfn := eval_mkApps_not_unforced _ _ _ H0.
      move: IHeval2; rewrite ucl_mkApps // unforce_axioms_mkApps // => /(_ ltac:(by rtoProp)) [u2 e2].
      move: IHeval3 => /=; rewrite u2 H3 => /(_ isT) [? e3]. split => //.
      eapply eval_cofix_case; tea. by rewrite is_coind_unforce.
    - rewrite unforce_axioms_mkApps // in e. rewrite ucl_mkApps // in u. cbn [ucl] in u. rtoProp.
      have [hc hfn] := unforce_axioms_cunfold_cofix _ _ _ _ _ _ ltac:(hm) e0.
      have nfn := eval_mkApps_not_unforced _ _ _ H0.
      move: IHeval2; rewrite ucl_mkApps // unforce_axioms_mkApps // => /(_ ltac:(by rtoProp)) [u2 e2].
      move: IHeval3 => /=; rewrite u2 => /(_ isT) [? e3]. split => //.
      eapply eval_cofix_proj; tea. by rewrite is_coind_unforce.
    - rewrite unforce_axioms_mkApps // in e0. rewrite ucl_mkApps // in u0. cbn [ucl] in u0. rtoProp.
      split.
      { rewrite ucl_tApp unforced_mkApps /= ucl_mkApps //=. by rtoProp. }
      rewrite unforce_axioms_tApp unforced_mkApps /= unforce_axioms_mkApps //=.
      eapply eval_cofix_value; tea.
      + rewrite cofix_arity_map; eassumption.
      + by rewrite length_map.
    - move: IHeval => /(_ (ucl_env _ _ _ isdecl e)) [? e1]. split => //.
      eapply eval_delta with (decl := {| cst_body := option_map uf decl.(cst_body) |}); tea.
      + rewrite /declared_constant lookup_env_unforce.
        by rewrite /declared_constant in isdecl; rewrite isdecl.
      + by rw_hyp.
    - rewrite unforce_axioms_mkApps // in e0. rewrite ucl_mkApps // in u. rtoProp.
      have ha : ucl a.
      { match goal with h : is_true (forallb ucl args) |- _ => by move/forallb_All: h => /(nth_error_all e3) end. }
      move: IHeval2 => /(_ ha) [? e4]. split => //.
      eapply eval_proj with (args := map uf args); tea.
      + rewrite constructor_isprop_pars_decl_unforce; eassumption.
      + by rewrite length_map.
      + by rewrite nth_error_map; rw_hyp.
    - cbn [ucl unforce_axioms_gen] in u, e0.
      have ha : ucl a by move/forallb_All: u => /(nth_error_all e3).
      move: IHeval2 => /(_ ha) [? e4]. split => //.
      eapply eval_proj_block with (args := map uf args); tea.
      + rewrite constructor_isprop_pars_decl_unforce; eassumption.
      + by rewrite length_map.
      + by rewrite nth_error_map; rw_hyp.
    - split => //. eapply eval_proj_prop; tea. by rewrite inductive_isprop_and_pars_unforce.
    - rewrite unforce_axioms_mkApps // in e2. rewrite ucl_mkApps // in u0. rtoProp.
      split.
      { rewrite ucl_tApp unforced_mkApps /= ucl_mkApps //=. by rtoProp. }
      rewrite unforce_axioms_tApp unforced_mkApps /= unforce_axioms_mkApps //=.
      eapply eval_construct; tea.
      + rewrite lookup_constructor_unforce; eassumption.
      + by rewrite length_map.
    - have [hl el] := all2_over_eval a iha hu. split; first by cbn [ucl].
      cbn [unforce_axioms_gen]. eapply eval_construct_block; tea.
      + rewrite lookup_constructor_unforce; eassumption.
      + by rewrite length_map.
    - depelim X; cbn [ucl unforce_axioms_gen] in hu |- *.
      1-3: by split => //; constructor; constructor.
      move: hu => /= /andP [hd hv].
      have [hv' ev'] := all2_over_eval ev a hv. have [hd' ed'] := p hd.
      split; first by apply/andP.
      constructor. exact: (evalPrimArray _ (map uf v) (uf def) (map uf v') (uf def') ev' ed').
    - cbn [ucl unforce_axioms_gen] in u, e. move: IHeval2 => /(_ u) [? e2]. split => //.
      cbn [unforce_axioms_gen]. eapply eval_force; tea.
    - cbn [ucl] in u. have [hc hfn] := unforce_axioms_cunfold_fix _ _ _ _ _ _ u e.
      move: IHeval2 => /=; move: hfn => /= -> /(_ isT) [? e2]. split => //.
      cbn [unforce_axioms_gen]. eapply eval_force_fix; tea.
    - split => //. apply: eval_atom. exact: unforce_axioms_atom.
  Qed.
End Eval.

(** [unforce_axioms_program] looks constants up in a map of the environment: it computes
    [unforce_axioms] when the environment has no duplicate names. *)
Lemma unforce_axioms_gen_ext extracted f g t :
  (forall kn, f kn = g kn) -> unforce_axioms_gen extracted f t = unforce_axioms_gen extracted g t.
Proof.
  intros e. induction t using term_forall_list_ind; cbn [unforce_axioms_gen]; try reflexivity.
  all: try solve [f_equal; solve_all; eauto].
  - destruct t1; try solve [f_equal; eauto].
    rewrite /unforce_gen e IHt2. reflexivity.
Qed.

Lemma unforce_axioms_program_spec extracted (p : EProgram.eprogram) :
  EnvMap.EnvMap.fresh_globals p.1 ->
  unforce_axioms_program extracted p = (unforce_axioms_env extracted p.1, unforce_axioms extracted p.1 p.2).
Proof.
  intros hf.
  have e : forall kn, map_lookup_constant (EnvMap.EnvMap.of_global_env p.1) kn = lookup_constant p.1 kn.
  { intros kn. rewrite /map_lookup_constant /lookup_constant
      (EnvMap.EnvMap.lookup_spec p.1 _ hf (EnvMap.EnvMap.repr_global_env _)) //. }
  rewrite /unforce_axioms_program /unforce_axioms_env_gen (unforce_axioms_gen_ext _ _ _ p.2 e).
  f_equal. apply map_ext => -[kn []] //= cb. do 3 f_equal.
  destruct cst_body => //=. now rewrite (unforce_axioms_gen_ext _ _ _ _ e).
Qed.
