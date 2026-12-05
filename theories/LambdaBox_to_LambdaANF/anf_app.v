(* ANF conversion of a constant applied to a string input, as an open program. *)

From Stdlib Require Import ZArith.ZArith Lists.List micromega.Lia Arith
     Ensembles Relations.Relation_Definitions.
From Stdlib Require Strings.Byte.
From MetaRocq.Erasure Require Import EAst EAstUtils EGlobalEnv EWellformed EPrimitive.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Utils Require Import bytestring.
From compcert Require Import lib.Maps lib.Coqlib.
From CertiRocq.Common Require Import AstCommon compM.
From CertiRocq Require Import Pipeline_utils.
From CertiRocq.LambdaANF Require Import
  term eval ctx logical_relations algebra List_util Ensembles_util tactics identifiers bounds
  stemctx.
From CertiRocq.LambdaBox_to_LambdaANF Require Import
  common anf fuel_sem wf anf_convert_env anf_corresp anf_util anf_correct anf_global anf_toplevel.
From CertiRocq.Compiler Require Import string_value pipeline_correctness.

Import ListNotations.
Open Scope alg_scope.

Lemma bstep_fuel_halt cenv rho x v :
  M.get x rho = Some v -> bstep_fuel cenv rho (Ehalt x) 1%nat (Res v) tt.
Proof.
  intros H. exact (BStepf_run _ _ _ _ _ _ (BStept_halt _ _ _ _ H)).
Qed.

Lemma preord_val_string_refl cenv PG k tE tS tb s :
  preord_val cenv PG k (string_val tE tS tb s) (string_val tE tS tb s).
Proof.
  induction s as [|b s IH]; simpl; rewrite preord_val_eq; simpl.
  - split; [reflexivity|constructor].
  - split; [reflexivity|]. constructor; [|constructor; [exact IH|constructor]].
    rewrite preord_val_eq. simpl. split; [reflexivity|constructor].
Qed.

Lemma preord_val_string_eq cenv PG k tE tS tb s w :
  preord_val cenv PG k (string_val tE tS tb s) w -> w = string_val tE tS tb s.
Proof.
  revert w. induction s as [|b s IH]; intros w Hw; simpl in *;
    rewrite preord_val_eq in Hw; destruct w; simpl in Hw; try contradiction;
    destruct Hw as [-> Hvs].
  - inversion Hvs; reflexivity.
  - inversion Hvs as [|? vb ? ? Hb Hvs']; subst. inversion Hvs' as [|? vs' ? ? Hs Hnil]; subst.
    inversion Hnil; subst. rewrite (IH _ Hs). unfold byte_val in *.
    rewrite preord_val_eq in Hb. destruct vb; simpl in Hb; try contradiction.
    destruct Hb as [-> Hnil']. inversion Hnil'; reflexivity.
Qed.

Lemma substl_tLambda l na b :
  exists na' b', ECSubst.substl l (EAst.tLambda na b) = EAst.tLambda na' b'.
Proof.
  revert na b. induction l as [|u l IH]; intros na b; [now exists na, b|].
  unfold ECSubst.substl in *. simpl. apply IH.
Qed.

Lemma substl_tFix l mfix idx :
  exists mfix' idx', ECSubst.substl l (EAst.tFix mfix idx) = EAst.tFix mfix' idx'.
Proof.
  revert mfix idx. induction l as [|u l IH]; intros mfix idx; [now exists mfix, idx|].
  unfold ECSubst.substl in *. simpl. apply IH.
Qed.

Section AnfApp.

  Context (func_tag kon_tag default_tag default_itag : positive)
          (tgm : conId_map)
          (cmap : const_map)
          (cenv : ctor_env)
          (Σ : EAst.global_context).

  Context {efl : EEnvFlags}.
  Context (HnoAxioms : has_axioms = false).
  Context (dcon_to_tag_inj : inj_conIdMap tgm).
  Context (Htgm : registered_constructors tgm Σ).
  Context (cenv_tgm_coh : cenv_tgm_coherence cenv tgm).

  Let Hf_src := LambdaBox_resource_fuel.
  Let Ht_src := LambdaBox_resource_trace.
  Let anf_val_rel' := @anf_val_rel func_tag default_tag tgm cmap nat Hf_src Ht_src Σ.
  Let src_eval := @eval_env_fuel nat Hf_src Ht_src Σ.

  Context (Hglob_term :
    forall k decl body,
      declared_constant Σ k decl ->
      decl.(EAst.cst_body) = Some body ->
      exists src_v f t, src_eval [] body (Val src_v) f t).
  Context (Hglob_fuel_zero :
    forall k decl body src_v f t,
      declared_constant Σ k decl ->
      decl.(EAst.cst_body) = Some body ->
      src_eval [] body (Val src_v) f t ->
      f = 0).
  Context (Hglob_wf :
    forall k decl body,
      declared_constant Σ k decl ->
      decl.(EAst.cst_body) = Some body ->
      wellformed Σ 0 body = true).
  Context (prim_map : M.t primitive)
          (prims : list (primitive * positive)).
  Context (Hwf_glob : wf_glob Σ).
  Context (HnoVar : has_tVar = false)
          (HnoEvar : has_tEvar = false)
          (HnoCoFix : has_tCoFix = false)
          (HnoLazy : has_tLazy_Force = false)
          (Hblocks : cstr_as_blocks = true)
          (HnoArray : has_primarray = false).
  Context (no_prims : forall s, find_prim prims s = None).

  Context (tE tS : ctor_tag) (tb : nat -> ctor_tag) (Hst : string_tags tgm tE tS tb).

  Lemma byte_rel b : anf_val_rel' (Con_v (dcon_of_con byte_ind (Byte.to_nat b)) []) (byte_val tb b).
  Proof.
    eapply anf_rel_Con; [constructor|]. apply (st_byte _ _ _ _ Hst).
    pose proof (Byte.to_nat_bounded b). lia.
  Qed.

  Lemma eval_string_rel rho s v f t :
    src_eval rho (e_of_string s) (Val v) f t -> anf_val_rel' v (string_val tE tS tb s).
  Proof.
    revert v f t. induction s as [|b s IH]; intros v f t H; simpl in H;
      inversion H as [|? ? ? ? ? Hstep]; subst; inversion Hstep; subst.
    - match goal with H : eval_fuel_many _ _ _ _ _ _ |- _ => inversion H; subst end.
      eapply anf_rel_Con; [constructor|]. exact (st_empty _ _ _ _ Hst).
    - match goal with H : eval_fuel_many _ _ _ _ _ _ |- _ =>
        inversion H as [|? ? ? vb vs' ? ? ? ? Hb Hmany]; subst end.
      inversion Hmany as [|? ? ? vs'' ? ? ? ? ? Hs Hmany']; subst.
      inversion Hmany'; subst.
      eapply anf_rel_Con; [|exact (st_cons _ _ _ _ Hst)].
      constructor; [|constructor; [exact (IH _ _ _ Hs)|constructor]].
      unfold e_of_byte in Hb.
      inversion Hb as [|? ? ? ? ? Hstepb]; subst; inversion Hstepb; subst.
      match goal with H : eval_fuel_many _ _ _ _ _ _ |- _ => inversion H; subst end.
      exact (byte_rel b).
  Qed.

  Lemma fs_value_to_term_string s v :
    fs_value_to_term v = e_of_string s -> anf_val_rel' v (string_val tE tS tb s).
  Proof.
    revert v. induction s as [|b s IH]; intros v Hv;
      destruct v as [[ind c] vs | rho na bd | rho mfix idx | p]; simpl in Hv;
      try (destruct (substl_tLambda (map fs_value_to_term rho) na bd) as (? & ? & Heq);
           rewrite Heq in Hv; discriminate);
      try (destruct (substl_tFix (map fs_value_to_term rho) mfix idx) as (? & ? & Heq);
           rewrite Heq in Hv; discriminate);
      try discriminate.
    - injection Hv as -> Hc Hvs.
      destruct vs; [|discriminate].
      apply (f_equal N.of_nat) in Hc. rewrite Nnat.N2Nat.id in Hc. subst c.
      eapply anf_rel_Con; [constructor|]. exact (st_empty _ _ _ _ Hst).
    - injection Hv as -> Hc Hvs.
      apply (f_equal N.of_nat) in Hc. rewrite Nnat.N2Nat.id in Hc. subst c.
      destruct vs as [|vb [|vs' []]]; try discriminate.
      injection Hvs as Hb Hs.
      eapply anf_rel_Con; [|exact (st_cons _ _ _ _ Hst)].
      constructor; [|constructor; [exact (IH _ Hs)|constructor]].
      unfold e_of_byte in Hb.
      destruct vb as [[ind' c'] vbs | rho na bd | rho mfix idx | p]; simpl in Hb;
        try (destruct (substl_tLambda (map fs_value_to_term rho) na bd) as (? & ? & Heq);
             rewrite Heq in Hb; discriminate);
        try (destruct (substl_tFix (map fs_value_to_term rho) mfix idx) as (? & ? & Heq);
             rewrite Heq in Hb; discriminate);
        try discriminate.
      injection Hb as -> Hc' Hvbs. destruct vbs; [|discriminate].
      apply (f_equal N.of_nat) in Hc'. rewrite Nnat.N2Nat.id in Hc'. subst c'.
      exact (byte_rel b).
  Qed.

  (* [x] is the input. A thunk [f0] runs the globals [C_env] and returns the closure [h],
     whose body is the conversion of [e] with [tRel 0] named [y]; [h] is then applied to [x]. *)
  Definition app_prog (C_env C : exp_ctx) (r y h f0 k z x : var) : exp :=
    Efun (Fcons f0 func_tag []
            (C_env |[ Efun (Fcons h func_tag [y] (C |[ Ehalt r ]|) Fnil) (Ehalt h) ]|) Fnil)
         (Eletapp k f0 func_tag [] (Eletapp z k func_tag [x] (Ehalt z))).

  Theorem anf_open_string_correct e Sg Sg' S' C_env C r y h f0 k z x
          s_in s_out v_in v_out f t :
    wellformed Σ 1 e = true ->
    anf_cvt_rel_global func_tag default_tag tgm Sg (List.rev Σ) [] cmap C_env Sg' ->
    anf_cvt_rel func_tag default_tag tgm cmap Sg' e [y] S' C r ->
    ~ y \in Sg -> ~ y \in cmap_vars cmap -> ~ h \in cmap_vars cmap ->
    x <> f0 -> x <> k ->
    well_formed_val Σ v_in ->
    anf_val_rel' v_in (string_val tE tS tb s_in) ->
    src_eval [v_in] e (Val v_out) f t ->
    anf_val_rel' v_out (string_val tE tS tb s_out) ->
    exists c tr,
      bstep_fuel cenv (M.set x (string_val tE tS tb s_in) (M.empty val))
        (app_prog C_env C r y h f0 k z x) c (Res (string_val tE tS tb s_out)) tr.
  Proof.
    intros Hwf Hglob_cvt Hcvt Hy_Sg Hy_cm Hh_cm Hxf0 Hxk Hwf_in Hrel_in Heval Hrel_out.
    pose proof (@anf_cvt_rel_global_complete_top
                  func_tag default_tag tgm efl Σ Hwf_glob HnoAxioms
                  Sg cmap C_env Sg' Hglob_cvt) as Hcmap_complete.
    pose proof (@anf_cvt_rel_global_sound_top
                  func_tag default_tag tgm efl Σ Hwf_glob
                  Sg cmap C_env Sg' Hglob_cvt) as Hcmap_sound.
    pose proof (@anf_cvt_rel_global_nodup_keys_top
                  func_tag default_tag tgm efl Σ Hwf_glob HnoAxioms
                  Sg cmap C_env Sg' Hglob_cvt) as Hcmap_nodup_keys.
    pose proof (@global_ctx_cmap_eval_coherent_top
                  func_tag default_tag tgm cmap Σ efl HnoAxioms
                  Hglob_term Hglob_fuel_zero Hwf_glob HnoLazy
                  C_env Sg Sg' Hglob_cvt) as Hcmap_eval_coherent.
    pose (val_rel_exists :=
      @anf_val_rel_exists func_tag default_tag prim_map tgm prims cmap
        _ Σ nat Hf_src Ht_src
        Hglob_term Hwf_glob
        HnoVar HnoEvar HnoCoFix HnoLazy Hblocks HnoArray
        no_prims Hcmap_complete Hcmap_sound Hcmap_nodup_keys Hcmap_eval_coherent Htgm).
    set (w_in := string_val tE tS tb s_in).
    set (w_out := string_val tE tS tb s_out).
    set (body := C |[ Ehalt r ]|).
    set (Bh := Fcons h func_tag [y] body Fnil).
    set (e_k := Efun Bh (Ehalt h)).
    set (B0 := Fcons f0 func_tag [] (C_env |[ e_k ]|) Fnil).
    set (rho0 := M.set x w_in (M.empty val)).
    set (rho1 := def_funs B0 B0 rho0 rho0).
    destruct (@global_ctx_correct_top
                func_tag kon_tag default_tag default_itag
                tgm cmap cenv Σ efl HnoAxioms dcon_to_tag_inj Htgm cenv_tgm_coh
                Hglob_term Hglob_fuel_zero Hglob_wf
                prim_map prims Hwf_glob
                HnoVar HnoEvar HnoCoFix HnoLazy Hblocks HnoArray no_prims
                C_env Sg Sg' Hglob_cvt rho1)
      as [rho_g [F_glob [T_glob [Hglob_rho Hpre_glob]]]].
    set (rho_L := M.set y w_in (def_funs Bh Bh rho_g rho_g)).
    assert (HSg' : Sg' \subset Sg) by exact (anf_cvt_global_subset _ _ _ _ _ _ _ _ _ Hglob_cvt).
    assert (Hdis_y : Disjoint _ (FromList [y]) Sg').
    { constructor. intros z0 Hz. inversion Hz as [? Hz1 Hz2]; subst.
      destruct Hz1 as [Heq|Hf]; [subst; exact (Hy_Sg (HSg' _ Hz2))|destruct Hf]. }
    assert (Hdis_main : Disjoint _ (cmap_vars cmap) Sg').
    { eapply anf_cvt_global_disjoint_acc.
      - exact Hglob_cvt.
      - constructor. intros z0 Hc.
        inversion Hc as [? Hz _]; subst; clear Hc.
        destruct Hz as [k0 Hlk]. discriminate. }
    (* the body of [h] in the source-related environment *)
    pose proof (@anf_cvt_correct
                  func_tag default_tag default_itag
                  tgm cmap cenv Σ efl _
                  dcon_to_tag_inj cenv_tgm_coh Hcmap_eval_coherent
                  Hglob_term Hglob_fuel_zero Hglob_wf val_rel_exists
                  [v_in] e (Val v_out) f t Heval) as Hcorr.
    unfold anf_cvt_correct_exp in Hcorr.
    assert (Hpre_body :
      preord_exp cenv (anf_bound f t) eq_fuel 1
        (Ehalt r, M.set r w_out rho_L) (body, rho_L)).
    { eapply (Hcorr rho_L [y] C r Sg' S' 1%nat).
      - constructor; [exact Hwf_in|constructor].
      - exact Hwf.
      - intros i j z0 Hi Hj.
        destruct i as [|i]; destruct j as [|j]; simpl in *; try reflexivity;
          rewrite ?nth_error_nil in *; discriminate.
      - intros i z0 kn decl bd Hi Hlk.
        destruct i as [|i]; simpl in Hi.
        + injection Hi as <-. exfalso. apply Hy_cm. exists kn. exact Hlk.
        + rewrite nth_error_nil in Hi. discriminate.
      - exact Hdis_y.
      - exact Hdis_main.
      - constructor; [|constructor]. exists w_in. split; [unfold rho_L; apply M.gss|exact Hrel_in].
      - intros kn v Hdep Hlk.
        destruct (Hglob_rho kn v ltac:(intro Hn; rewrite Hlk in Hn; discriminate) Hlk)
          as (decl & bd & anf_v & Hd & Hb & Hget & Hr).
        exists decl, bd, anf_v. split; [exact Hd|split; [exact Hb|split; [|exact Hr]]].
        unfold rho_L. simpl def_funs.
        rewrite M.gso; [ rewrite M.gso; [ exact Hget | ] | ].
        + intros ->. apply Hh_cm. exists kn. exact Hlk.
        + intros ->. apply Hy_cm. exists kn. exact Hlk.
      - exact Hcvt.
      - rewrite occurs_free_Ehalt. eapply Disjoint_Singleton_l.
        intro Hin. inversion Hin; subst. match goal with Hnot : ~ _ \in [set _] |- _ => apply Hnot; constructor end.
      - reflexivity.
      - exact Hrel_out. }
    edestruct (Hpre_body (Res w_out) 1%nat tt) as (res_b & c_b & cout_b & Hb_eval & _ & Hres_b).
    { simpl. lia. }
    { apply bstep_fuel_halt. apply M.gss. }
    destruct res_b as [|w_b]; [contradiction|].
    simpl in Hres_b. apply preord_val_string_eq in Hres_b. subst w_b.
    (* the closure [h] in the global environment *)
    assert (He_k : bstep_fuel cenv rho_g e_k 2%nat (Res (Vfun rho_g Bh h)) tt).
    { refine (BStepf_run _ _ _ _ _ _ (BStept_fun _ _ _ _ _ _ _ (bstep_fuel_halt _ _ _ _ _))).
      simpl. apply M.gss. }
    assert (Hfree_body : forall z0, occurs_free body z0 ->
              z0 = y \/ z0 \in Sg' \/ z0 \in cmap_vars cmap).
    { intros z0 Hz. unfold body in Hz. eapply occurs_free_ctx_app in Hz.
      destruct Hz as [z0 Hctx | z0 Hhalt].
      - pose proof (@anf_cvt_occurs_free_ctx_exp func_tag default_tag tgm cmap Σ
                      Sg' e [y] S' C r Hcvt Hdis_y Hdis_main) as Hsub.
        apply Hsub in Hctx.
        destruct Hctx as [z0 Hl | z0 Hcm]; [destruct Hl as [z0 Hy | z0 Hs] | ].
        + destruct Hy as [Heq|Hf]; [left; auto|destruct Hf].
        + destruct Hs as [Hs _]. right; left; exact Hs.
        + right; right; exact Hcm.
      - destruct Hhalt as [Hhalt _]. inversion Hhalt; subst.
        destruct (@anf_cvt_result_in_consumed func_tag default_tag tgm cmap
                    Sg' e [y] S' C z0 Hcvt) as [Hin_vn | [Hin_s | Hin_cm]].
        + destruct Hin_vn as [Heq|Hf]; [left; auto|destruct Hf].
        + right; left; exact Hin_s.
        + right; right; exact Hin_cm. }
    assert (Hdis_k : Disjoint _ (occurs_free e_k) ((Sg \\ Sg') \\ cmap_vars cmap)).
    { constructor. intros z0 Hz. inversion Hz as [? Hfree Hin]; subst.
      assert (Hz' : occurs_free body z0 /\ z0 <> y).
      { unfold e_k, Bh in Hfree. inversion Hfree; subst.
        - exfalso.
          match goal with H : occurs_free (Ehalt _) _ |- _ => inversion H; subst end.
          match goal with H : ~ name_in_fundefs _ _ |- _ =>
            apply H; simpl; apply Union_introl; constructor end.
        - match goal with H : occurs_free_fundefs _ _ |- _ => inversion H; subst end.
          + split; [assumption|]. intro Heq; subst.
            match goal with H : ~ List.In _ _ |- _ => apply H; left; reflexivity end.
          + match goal with H : occurs_free_fundefs Fnil _ |- _ => inversion H end. }
      destruct Hz' as [Hfb Hny].
      destruct Hin as [Hin1 Hncm]. destruct Hin1 as [_ Hnsg'].
      destruct (Hfree_body z0 Hfb) as [Hy| [Hs|Hc]]; contradiction. }
    edestruct (Hpre_glob e_k (c_b + 3)%nat Hdis_k (Res (Vfun rho_g Bh h)) 2%nat tt)
      as (res_k & c_k & cout_k & Hk_eval & _ & Hres_k).
    { simpl. lia. }
    { exact He_k. }
    destruct res_k as [|w_k]; [contradiction|].
    simpl in Hres_k. rewrite preord_val_eq in Hres_k.
    destruct w_k as [| rho2 B2 h2 | |]; simpl in Hres_k; try contradiction.
    edestruct (Hres_k [w_in] [w_in] c_b func_tag [y] body rho_L)
      as (xs2 & e2 & rho2' & Hfd & Hset & Hpre_call).
    { reflexivity. }
    { simpl. destruct (M.elt_eq h h); congruence. }
    { reflexivity. }
    edestruct (Hpre_call ltac:(lia) ltac:(constructor; [apply preord_val_string_refl|constructor])
                 (Res w_out) c_b cout_b ltac:(simpl; lia) Hb_eval)
      as (res_c & c_c & cout_c & Hc_eval & _ & Hres_c).
    destruct res_c as [|w_c]; [contradiction|].
    simpl in Hres_c. apply preord_val_string_eq in Hres_c. subst w_c.
    do 2 eexists. unfold app_prog.
    eapply BStepf_run. eapply BStept_fun. eapply BStepf_run.
    eapply BStept_letapp.
    - simpl. apply M.gss.
    - reflexivity.
    - simpl. destruct (M.elt_eq f0 f0); [reflexivity|congruence].
    - reflexivity.
    - exact Hk_eval.
    - eapply BStepf_run. eapply BStept_letapp.
      + apply M.gss.
      + simpl. rewrite M.gso; [ rewrite M.gso; [ unfold rho0; rewrite M.gss; reflexivity | ] | ];
          congruence.
      + exact Hfd.
      + symmetry. exact Hset.
      + exact Hc_eval.
      + apply bstep_fuel_halt. apply M.gss.
  Qed.

  Lemma eval_const_env rho rho' kn res f t :
    src_eval rho (EAst.tConst kn) res f t -> src_eval rho' (EAst.tConst kn) res f t.
  Proof.
    intros H. inversion H as [? ? ? Hlt | ? ? ? ? ? Hstep]; subst.
    - now constructor.
    - inversion Hstep; subst. eapply eval_step. eapply eval_Const_step; eassumption.
  Qed.

  (* The closed source run [tApp (tConst kn) (e_of_string s)], with result [s_out]. *)
  Theorem anf_app_string_correct kn Sg Sg' S' C_env C r y h f0 k z x s s_out v f t :
    wellformed Σ 0 (EAst.tApp (EAst.tConst kn) (e_of_string s)) = true ->
    wellformed Σ 1 (EAst.tApp (EAst.tConst kn) (EAst.tRel 0)) = true ->
    anf_cvt_rel_global func_tag default_tag tgm Sg (List.rev Σ) [] cmap C_env Sg' ->
    anf_cvt_rel func_tag default_tag tgm cmap Sg'
      (EAst.tApp (EAst.tConst kn) (EAst.tRel 0)) [y] S' C r ->
    ~ y \in Sg -> ~ y \in cmap_vars cmap -> ~ h \in cmap_vars cmap ->
    x <> f0 -> x <> k ->
    src_eval [] (EAst.tApp (EAst.tConst kn) (e_of_string s)) (Val v) f t ->
    fs_value_to_term v = e_of_string s_out ->
    exists c tr,
      bstep_fuel cenv (M.set x (string_val tE tS tb s) (M.empty val))
        (app_prog C_env C r y h f0 k z x) c (Res (string_val tE tS tb s_out)) tr.
  Proof.
    intros Hwf0 Hwf1 Hglob_cvt Hcvt Hy_Sg Hy_cm Hh_cm Hxf0 Hxk Heval Hv.
    assert (Hws : wellformed Σ 0 (e_of_string s) = true).
    { revert Hwf0. cbn [wellformed]. intros Hw. apply andb_true_iff in Hw as [_ Hw]. exact Hw. }
    inversion Heval as [| ? ? ? ? ? Hstep]; subst. inversion Hstep; subst.
    - match goal with H2 : eval_env_fuel _ [] (e_of_string s) (Val ?v2) _ _ |- _ =>
        eapply (anf_open_string_correct (EAst.tApp (EAst.tConst kn) (EAst.tRel 0))
                 Sg Sg' S' C_env C r y h f0 k z x s s_out v2 v _ _
                 Hwf1 Hglob_cvt Hcvt Hy_Sg Hy_cm Hh_cm Hxf0 Hxk);
        [ eapply (eval_preserves_wf _); [exact Hglob_wf | constructor | exact Hws | exact H2]
        | exact (eval_string_rel _ _ _ _ _ H2)
        | eapply eval_step; eapply eval_App_step;
          [ eapply eval_const_env; eassumption
          | eapply eval_step; eapply eval_Rel_fuel; reflexivity
          | eassumption ]
        | exact (fs_value_to_term_string _ _ Hv) ]
      end.
    - match goal with H2 : eval_env_fuel _ [] (e_of_string s) (Val ?v2) _ _ |- _ =>
        eapply (anf_open_string_correct (EAst.tApp (EAst.tConst kn) (EAst.tRel 0))
                 Sg Sg' S' C_env C r y h f0 k z x s s_out v2 v _ _
                 Hwf1 Hglob_cvt Hcvt Hy_Sg Hy_cm Hh_cm Hxf0 Hxk);
        [ eapply (eval_preserves_wf _); [exact Hglob_wf | constructor | exact Hws | exact H2]
        | exact (eval_string_rel _ _ _ _ _ H2)
        | eapply eval_step; eapply eval_FixApp_step;
          [ eapply eval_const_env; eassumption
          | eassumption
          | reflexivity
          | eapply eval_step; eapply eval_Rel_fuel; reflexivity
          | eassumption ]
        | exact (fs_value_to_term_string _ _ Hv) ]
      end.
  Qed.

End AnfApp.
