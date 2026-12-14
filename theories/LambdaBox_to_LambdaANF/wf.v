(* Well-formedness predicates for source values and environments *)

(** Stdlib *)
From Stdlib Require Import Lists.List Arith Bool Lia.

(** MetaRocq *)
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed.
From MetaRocq.Common Require Import BasicAst Kernames.

(** CertiRocq *)
From CertiRocq.Common Require Import AstCommon.
From CertiRocq.LambdaBox_to_LambdaANF Require Import fuel_sem common.

Import ListNotations.


(** The source programs of the ANF translation contain no [tLazy]/[tForce]:
    they are implemented by [EImplementLazyForce] at the end of the MetaRocq
    pipeline. Hence every fixpoint body is a lambda. The class is resolved
    by [eq_refl] for concrete flags, or from a hypothesis in context. *)
Class NoLazyForce (efl : EEnvFlags) : Prop :=
  no_lazy_force : has_tLazy_Force = false.

#[export] Hint Extern 1 (NoLazyForce _) =>
  first [ exact eq_refl | assumption ] : typeclass_instances.


Section WF.

  Context {efl : EEnvFlags} {HnoLazy : NoLazyForce efl}.
  Context (Σ : global_context).

  (** A term is well-formed in an environment of size [n] *)
  Definition well_formed_in_env (t : EAst.term) (rho : env) :=
    wellformed Σ (List.length rho) t = true.

  (** Well-formedness of source values.
      Closure bodies must be well-formed w.r.t. their captured environment.
      Fix bodies must be lambdas, well-formed in an environment extended
      by all mutual functions. *)      
  Inductive well_formed_val : value -> Prop :=
  | Wf_Con :
      forall dc vs,
        Forall well_formed_val vs ->
        lookup_constructor Σ (fst dc) (BinNatDef.N.to_nat (snd dc)) <> None ->
        well_formed_val (Con_v dc vs)
  | Wf_Clos :
      forall vs na body,
        Forall well_formed_val vs ->
        wellformed Σ (S (List.length vs)) body = true ->
        well_formed_val (Clos_v vs na body)
  | Wf_ClosFix :
      forall vs mfix idx,
        Forall well_formed_val vs ->
        (idx < List.length mfix)%nat ->
        Forall (fun d =>
                  EAst.isLambda d.(EAst.dbody) = true /\
                  wellformed Σ (List.length mfix + List.length vs) d.(EAst.dbody) = true)
               mfix ->
        well_formed_val (ClosFix_v vs mfix idx)
  (* Integers, floats and strings *)
  | Wf_Prim :
      forall v, well_formed_val (Prim_v (prim_of_primitive_value v))
  (* Arrays, when the flags allow them, as in MetaRocq's [wellformed_val] *)
  | Wf_PrimArray :
      forall d vs,
        has_primarray = true ->
        well_formed_val d ->
        Forall well_formed_val vs ->
        well_formed_val (Prim_v (EPrimitive.prim_array
                                   {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})).

  Definition well_formed_env (rho : env) : Prop :=
    Forall well_formed_val rho.

  (** Inversion on arrays, without injecting dependent pairs *)
  Lemma well_formed_val_prim_array_inv d vs :
    well_formed_val (Prim_v (EPrimitive.prim_array
                               {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) ->
    has_primarray = true /\ well_formed_val d /\ Forall well_formed_val vs.
  Proof.
    intros H.
    remember (Prim_v (EPrimitive.prim_array
                        {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) as v eqn:He.
    destruct H; try discriminate He;
      apply (f_equal (fun v => match v with Prim_v q => q | _ => EPrimitive.prim_array
                        {| EPrimitive.array_default := d; EPrimitive.array_value := vs |} end)) in He;
      cbn in He.
    - symmetry in He. now apply prim_array_neq_prim_of_primitive_value in He.
    - apply prim_array_inj in He. injection He as -> ->. auto.
  Qed.


  (** ** Wellformed decomposition lemmas *)

  Lemma wellformed_tRel k n :
    wellformed Σ k (EAst.tRel n) = true ->
    (n < k)%nat.
  Proof.
    unfold wellformed. simpl. intro H.
    apply andb_true_iff in H as [_ H].
    apply Nat.ltb_lt in H. exact H.
  Qed.

  Lemma wellformed_tLambda n na body :
    wellformed Σ n (EAst.tLambda na body) = true ->
    wellformed Σ (S n) body = true.
  Proof.
    unfold wellformed. simpl. fold (@wellformed efl).
    intro H. apply andb_true_iff in H. exact (proj2 H).
  Qed.

  Lemma wellformed_tApp n e1 e2 :
    wellformed Σ n (EAst.tApp e1 e2) = true ->
    wellformed Σ n e1 = true /\ wellformed Σ n e2 = true.
  Proof.
    unfold wellformed. simpl. fold (@wellformed efl).
    intro H. apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [_ H1].
    split; assumption.
  Qed.

  Lemma wellformed_tLetIn n na b t' :
    wellformed Σ n (EAst.tLetIn na b t') = true ->
    wellformed Σ n b = true /\ wellformed Σ (S n) t' = true.
  Proof.
    unfold wellformed. simpl. fold (@wellformed efl).
    intro H. apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [_ H1].
    split; assumption.
  Qed.

  (** Without lazy values, the fixpoint bodies accepted by [wellformed]
      are lambdas. *)
  Lemma forallb_isLambda_no_lazy (mfix : mfixpoint term) :
    forallb (fun d => EAst.isLambda d.(EAst.dbody) ||
                      has_tLazy_Force && EAstUtils.isLazy d.(EAst.dbody)) mfix =
    forallb (fun d => EAst.isLambda d.(EAst.dbody)) mfix.
  Proof.
    rewrite no_lazy_force.
    induction mfix as [|d mfix IH]; simpl in *; [reflexivity|].
    now rewrite orb_false_r, IH.
  Qed.

  Lemma wellformed_tFix n mfix idx :
    wellformed Σ n (EAst.tFix mfix idx) = true ->
    (idx < List.length mfix)%nat /\
    Forall (fun d => EAst.isLambda d.(EAst.dbody) = true /\
                     wellformed Σ (List.length mfix + n) d.(EAst.dbody) = true) mfix.
  Proof.
    unfold wellformed. simpl. fold (@wellformed efl).
    intro H.
    apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [_ Hlam].
    (* H2 = wf_fix_gen ... *)
    unfold wf_fix_gen in H2.
    apply andb_true_iff in H2 as [Hidx Hbodies].
    apply Nat.ltb_lt in Hidx.
    split; [exact Hidx |].
    apply Forall_forall. intros d Hd.
    split.
    - rewrite forallb_forall in Hlam. specialize (Hlam d Hd).
      rewrite no_lazy_force, orb_false_r in Hlam. exact Hlam.
    - rewrite forallb_forall in Hbodies. exact (Hbodies d Hd).
  Qed.

  Lemma wellformed_tCase_mch n ind npars mch brs :
    wellformed Σ n (EAst.tCase (ind, npars) mch brs) = true ->
    wellformed Σ n mch = true.
  Proof.
    unfold wellformed. simpl. fold (@wellformed efl).
    intro H. apply andb_true_iff in H as [_ H].
    apply andb_true_iff in H as [H _].
    apply andb_true_iff in H as [_ H]. exact H.
  Qed.

  Lemma wellformed_tProj n p c :
    wellformed Σ n (EAst.tProj p c) = true ->
    wellformed Σ n c = true.
  Proof.
    unfold wellformed. simpl. fold (@wellformed efl).
    intro H. apply andb_true_iff in H as [_ H2]. exact H2.
  Qed.

  (** Array literals are allowed by the flags, and their default value and their elements
      are well formed *)
  Lemma wellformed_tPrim_array n a :
    wellformed Σ n (EAst.tPrim (EPrimitive.prim_array a)) = true ->
    has_primarray = true /\
    Forall (fun e => wellformed Σ n e = true)
      (EPrimitive.array_default a :: EPrimitive.array_value a).
  Proof.
    cbn. intros H. apply andb_prop in H as [Ha H]. split; [exact Ha|].
    unfold EPrimitive.test_array_model in H. apply andb_prop in H as [Hd Hvs].
    constructor; [exact Hd|]. apply Forall_forall. intros x Hx.
    eapply forallb_forall in Hvs; eassumption.
  Qed.

  Lemma wellformed_tConstruct n ind c args :
    wellformed Σ n (EAst.tConstruct ind c args) = true ->
    lookup_constructor Σ ind c <> None /\
    Forall (fun e => wellformed Σ n e = true) args.
  Proof.
    cbn [wellformed].
    intro H.
    apply andb_true_iff in H as [Hl Hwf_args].
    apply andb_true_iff in Hl as [_ Hl].
    split. destruct lookup_constructor; cbn in Hl; auto; congruence.
    apply List.Forall_forall. intros e He.
    destruct cstr_as_blocks.
    - apply andb_true_iff in Hwf_args as [_ Hwf_args].
      rewrite forallb_forall in Hwf_args. exact (Hwf_args e He).
    - destruct args; [inv He | simpl in Hwf_args; discriminate].
  Qed.

  Lemma find_branch_wellformed n ind npars mch brs c nargs body :
    wellformed Σ n (EAst.tCase (ind, npars) mch brs) = true ->
    find_branch ind c nargs brs = Some body ->
    wellformed Σ (n + nargs) body = true.
  Proof.
    intros Hwf Hfind.
    simpl in Hwf. apply andb_true_iff in Hwf as [_ Hwf].
    apply andb_true_iff in Hwf as [_ Hwf_brs].
    revert c Hfind. induction brs as [| [names e_br] brs' IH]; intros c Hfind.
    - discriminate.
    - simpl in Hfind. simpl in Hwf_brs.
      apply andb_true_iff in Hwf_brs as [Hwf_hd Hwf_tl].
      destruct (Nat.eqb c 0) eqn:Hc.
      + destruct (Nat.eqb (Datatypes.length names) nargs) eqn:Hlen;
          [| discriminate].
        apply Nat.eqb_eq in Hlen. subst nargs.
        inversion Hfind. subst.
        replace (n + Datatypes.length names) with (Datatypes.length names + n) by lia.
        exact Hwf_hd.
      + exact (IH Hwf_tl _ Hfind).
  Qed.


  (** ** make_rec_env helpers *)

  Lemma make_rec_env_length mfix rho :
    Datatypes.length (make_rec_env mfix rho) =
    (Datatypes.length mfix + Datatypes.length rho)%nat.
  Proof.
    unfold make_rec_env.
    generalize (Datatypes.length mfix) as n.
    induction n as [| n' IH]; simpl; lia.
  Qed.

  Lemma well_formed_env_make_rec_env mfix rho :
    Forall well_formed_val rho ->
    Forall (fun d =>
              EAst.isLambda d.(EAst.dbody) = true /\
              wellformed Σ (Datatypes.length mfix + Datatypes.length rho) d.(EAst.dbody) = true)
           mfix ->
    well_formed_env (make_rec_env mfix rho).
  Proof.
    intros Hwf_rho Hwf_mfix.
    unfold well_formed_env, make_rec_env.
    set (n := Datatypes.length mfix).
    assert (Hn : (n <= Datatypes.length mfix)%nat) by lia.
    clearbody n. revert Hn.
    induction n as [| n' IH]; intros Hn.
    - simpl. exact Hwf_rho.
    - simpl. constructor.
      + apply Wf_ClosFix.
        * exact Hwf_rho.
        * lia.
        * exact Hwf_mfix.
      + apply IH. lia.
  Qed.

End WF.


(** ** Evaluation preserves well-formedness *)

Section WF_EVAL.

  Context {efl : EEnvFlags} {HnoLazy : NoLazyForce efl}.
  Context {trace : Type}
          {Hf : @LambdaBox_resource nat}
          {Ht : @LambdaBox_resource trace}.
  Context (Σ : EAst.global_context).

  Hypothesis globals_wellformed :
    forall k decl body,
      declared_constant Σ k decl ->
      decl.(EAst.cst_body) = Some body ->
      wellformed Σ 0 body = true.

  Lemma eval_preserves_wf rho e v f t :
    well_formed_env Σ rho ->
    wellformed Σ (List.length rho) e = true ->
    eval_env_fuel Σ rho e (Val v) f t ->
    well_formed_val Σ v.
  Proof.
    intros Hwf_env Hwf_e Heval.
    set (Pwf := fun (rho : env) (e : EAst.term) (r : result) (f : nat) (t : trace) =>
      well_formed_env Σ rho ->
      wellformed Σ (List.length rho) e = true ->
      match r with Val v => well_formed_val Σ v | OOT => True end).
    set (Pmany := fun (rho : env) (es : list EAst.term) (vs : list value)
                      (fs : nat) (ts : trace) =>
      well_formed_env Σ rho ->
      Forall (fun e => wellformed Σ (List.length rho) e = true) es ->
      Forall (well_formed_val Σ) vs).
    enough (Haux : Pwf rho e (Val v) f t) by exact (Haux Hwf_env Hwf_e).
    apply (eval_env_fuel_ind' Σ Pwf Pmany Pwf); try exact Heval;
    unfold Pwf, Pmany; try solve [intros; exact I].
    (* eval_Rel_fuel *)
    - intros n rho0 v0 Hnth Hwfe Hwft.
      apply wellformed_tRel in Hwft.
      unfold well_formed_env in Hwfe.
      eapply Forall_forall in Hwfe; [exact Hwfe |].
      eapply nth_error_In. exact Hnth.
    (* eval_Lam_fuel *)
    - intros body rho0 na Hwfe Hwft.
      apply wellformed_tLambda in Hwft.
      apply Wf_Clos; [exact Hwfe | exact Hwft].
    (* eval_Fix_fuel *)
    - intros mfix idx rho0 Hwfe Hwft.
      apply wellformed_tFix in Hwft as [Hidx Hwf_mfix].
      apply Wf_ClosFix; assumption.
    (* eval_App_step: e1 → Clos_v *)
    - intros e1 e2 body v2 r na rho0 rho' f1 f2 f3 t1 t2 t3
             _ IH1 _ IH2 _ IH3 Hwfe Hwft.
      destruct r; [| exact I].
      apply wellformed_tApp in Hwft as [Hwf1 Hwf2].
      specialize (IH1 Hwfe Hwf1). inversion IH1 as [| ? ? ? Hwf_rho' Hwf_body | | |]. subst.
      specialize (IH2 Hwfe Hwf2).
      apply IH3.
      + constructor; assumption.
      + simpl. exact Hwf_body.
    (* eval_FixApp_step: e1 → ClosFix_v *)
    - intros e1 e2 body rho0 rho' rho'' idx na mfix v2 r
             f1 f2 f3 t1 t2 t3
             _ IH1 Hfb Hmre _ IH2 _ IH3 Hwfe Hwft.
      destruct r; [| exact I].
      apply wellformed_tApp in Hwft as [Hwf1 Hwf2].
      specialize (IH1 Hwfe Hwf1).
      inversion IH1 as [| | ? ? ? Hwf_rho' Hidx Hwf_mfix| |]. subst.
      specialize (IH2 Hwfe Hwf2).
      unfold fix_body in Hfb.
      destruct (nth_error mfix idx) as [d |] eqn:Hd; [| discriminate].
      injection Hfb as Hbody_eq.
      assert (Hwf_d := proj1 (Forall_forall _ _) Hwf_mfix d (nth_error_In _ _ Hd)).
      destruct Hwf_d as [Hlam_d Hwf_dbody].
      apply IH3.
      + constructor; [assumption |].
        apply well_formed_env_make_rec_env; assumption.
      + simpl. rewrite make_rec_env_length.
        rewrite Hbody_eq in Hwf_dbody.
        now apply wellformed_tLambda in Hwf_dbody.
    (* eval_LetIn_step *)
    - intros na b t0 v1' r rho0 f1 f2 t1 t2 _ IH1 _ IH2 Hwfe Hwft.
      destruct r; [| exact I].
      apply wellformed_tLetIn in Hwft as [Hwfb Hwft0].
      specialize (IH1 Hwfe Hwfb).
      apply IH2.
      + constructor; assumption.
      + simpl. exact Hwft0.
    (* eval_Construct_step *)
    - intros ind c args vs rho0 dc fs ts Hdc _ IHmany Hwfe Hwft.
      subst dc; cbn.
      apply wellformed_tConstruct in Hwft as [hl hargs].
      constructor. exact (IHmany Hwfe hargs). cbn.
      now rewrite Nnat.Nat2N.id.
    (* eval_Case_step *)
    - intros ind npars mch brs rho0 dc vs body c r f1 f2 t1 t2
             _ IH1 Hdc Hfind _ IH2 Hwfe Hwft.
      destruct r; [| exact I].
      pose proof (wellformed_tCase_mch Σ _ _ _ _ _ Hwft) as Hwf_mch.
      specialize (IH1 Hwfe Hwf_mch). inversion IH1 as [? ? Hwf_vs | | | |]. subst.
      pose proof (find_branch_wellformed Σ _ _ _ _ _ _ _ _ Hwft Hfind) as Hwf_body.
      apply IH2.
      + unfold well_formed_env. apply Forall_app. split.
        * apply Forall_rev. exact Hwf_vs.
        * exact Hwfe.
      + rewrite length_app, length_rev. rewrite Nat.add_comm.
        exact Hwf_body.
    (* eval_Proj_step *)
    - intros p c rho0 vs v0 f1 t1 _ IH Hnth Hwfe Hwft.
      apply (wellformed_tProj Σ) in Hwft.
      specialize (IH Hwfe Hwft). inversion IH as [? ? Hwf_vs | | | |]. subst.
      eapply Forall_forall in Hwf_vs; [exact Hwf_vs |].
      eapply nth_error_In. exact Hnth.
    (* eval_Const_step *)
    - intros k body v0 decl rho0 f0 t0 Hdecl Hbody _ IH Hwfe Hwft.
      apply IH.
      + constructor.
      + exact (globals_wellformed _ _ _ Hdecl Hbody).
    (* eval_Prim_step *)
    - intros rho0 p p' htr Hwf Hwft.
      constructor.
    (* eval_PrimArray_step *)
    - intros a rho0 d vs fs ts _ IH Hwfe Hwft.
      apply wellformed_tPrim_array in Hwft as [Ha Hwft].
      specialize (IH Hwfe Hwft).
      constructor; [exact Ha | exact (Forall_inv IH) | exact (Forall_inv_tail IH)].
    (* eval_many_nil *)
    - intros rho0 _ _. constructor.
    (* eval_many_cons *)
    - intros rho0 e0 es v0 vs f1 fs t1 ts _ IH_e _ IH_es Hwfe Hwft.
      inversion Hwft as [| ? ? Hwf_hd Hwf_tl]. subst.
      constructor.
      + exact (IH_e Hwfe Hwf_hd).
      + exact (IH_es Hwfe Hwf_tl).
    (* eval_step *)
    - intros rho0 e0 r f0 t0 _ IH. exact IH.
  Qed.

  (* Helper: wf_glob gives globals_wellformed for any environment. *)
  Lemma wf_glob_globals_wf Σ0 :
    EWellformed.wf_glob Σ0 ->
    forall k decl body,
      declared_constant Σ0 k decl ->
      decl.(EAst.cst_body) = Some body ->
      wellformed Σ0 0 body = true.
  Proof.
    induction 1 as [| kn0 d0 Σ0' Hwf0 IH Hwd Hfr].
    - intros ? ? ? Hdecl. unfold declared_constant in Hdecl. discriminate.
    - intros k0 decl0 body0 Hdecl Hbody.
      unfold declared_constant in Hdecl. simpl in Hdecl.
      assert (Hwf_full : EWellformed.wf_glob ((kn0, d0) :: Σ0')).
      { exact (EWellformed.wf_glob_cons _ _ _ Hwf0 Hwd Hfr). }
      eapply (EWellformed.extends_wellformed Hwf_full
                (EWellformed.extends_fresh _ _ _ Hfr)).
      destruct (ReflectEq.eqb k0 kn0) eqn:Hek.
      + injection Hdecl as Heq. subst d0. simpl in Hwd. rewrite Hbody in Hwd. exact Hwd.
      + exact (IH _ _ _ Hdecl Hbody).
  Qed.

  (* Helper: wellformed tConst implies lookup_constant succeeds. *)
  Lemma wellformed_tConst_lookup Σ0 n k :
    wellformed Σ0 n (EAst.tConst k) = true ->
    exists d, lookup_constant Σ0 k = Some d.
  Proof.
    unfold wellformed. simpl. fold (@wellformed efl).
    intro H. apply andb_true_iff in H as [_ H].
    destruct (lookup_constant Σ0 k) as [d |] eqn:Hlk.
    - exists d. reflexivity.
    - simpl in H. discriminate.
  Qed.

  (** Restricted version: evaluation of a term wellformed w.r.t. a suffix
      Σ_tail (in the full Σ) produces a value wellformed w.r.t. Σ_tail.
      Same proof structure as eval_preserves_wf but deriving
      globals_wellformed from wf_glob Σ_tail. *)
  Lemma eval_preserves_wf_restricted Σ_tail rho e v f t :
    EWellformed.wf_glob Σ_tail ->
    EGlobalEnv.extends Σ_tail Σ ->
    well_formed_env Σ_tail rho ->
    wellformed Σ_tail (List.length rho) e = true ->
    eval_env_fuel Σ rho e (Val v) f t ->
    well_formed_val Σ_tail v.
  Proof.
    intros Hwf_tail Hext.
    (* Derive globals_wellformed for Σ_tail *)
    pose proof (wf_glob_globals_wf Σ_tail Hwf_tail) as Hgw_tail.
    (* Same induction as eval_preserves_wf *)
    intros Hwf_env Hwf_e Heval.
    set (Pwf := fun (rho : env) (e : EAst.term) (r : result) (f : nat) (t : trace) =>
      well_formed_env Σ_tail rho ->
      wellformed Σ_tail (List.length rho) e = true ->
      match r with Val v => well_formed_val Σ_tail v | OOT => True end).
    set (Pmany := fun (rho : env) (es : list EAst.term) (vs : list value)
                      (fs : nat) (ts : trace) =>
      well_formed_env Σ_tail rho ->
      Forall (fun e => wellformed Σ_tail (List.length rho) e = true) es ->
      Forall (well_formed_val Σ_tail) vs).
    enough (Haux : Pwf rho e (Val v) f t) by exact (Haux Hwf_env Hwf_e).
    apply (eval_env_fuel_ind' Σ Pwf Pmany Pwf); try exact Heval;
    unfold Pwf, Pmany; try solve [intros; exact I].
    (* eval_Rel_fuel *)
    - intros n rho0 v0 Hnth Hwfe Hwft.
      apply (wellformed_tRel Σ_tail) in Hwft.
      unfold well_formed_env in Hwfe.
      eapply Forall_forall in Hwfe; [exact Hwfe |].
      eapply nth_error_In. exact Hnth.
    (* eval_Lam_fuel *)
    - intros body rho0 na Hwfe Hwft.
      apply (wellformed_tLambda Σ_tail) in Hwft.
      apply (Wf_Clos Σ_tail); [exact Hwfe | exact Hwft].
    (* eval_Fix_fuel *)
    - intros mfix idx rho0 Hwfe Hwft.
      apply (wellformed_tFix Σ_tail) in Hwft as [Hidx Hwf_mfix].
      apply (Wf_ClosFix Σ_tail); assumption.
    (* eval_App_step: e1 → Clos_v *)
    - intros e1 e2 body v2 r na rho0 rho' f1 f2 f3 t1 t2 t3
             _ IH1 _ IH2 _ IH3 Hwfe Hwft.
      destruct r; [| exact I].
      apply (wellformed_tApp Σ_tail) in Hwft as [Hwf1 Hwf2].
      specialize (IH1 Hwfe Hwf1). inversion IH1 as [| ? ? ? Hwf_rho' Hwf_body | | |]. subst.
      specialize (IH2 Hwfe Hwf2).
      apply IH3.
      + constructor; assumption.
      + simpl. exact Hwf_body.
    (* eval_FixApp_step: e1 → ClosFix_v *)
    - intros e1 e2 body rho0 rho' rho'' idx na mfix v2 r
             f1 f2 f3 t1 t2 t3
             _ IH1 Hfb Hmre _ IH2 _ IH3 Hwfe Hwft.
      destruct r; [| exact I].
      apply (wellformed_tApp Σ_tail) in Hwft as [Hwf1 Hwf2].
      specialize (IH1 Hwfe Hwf1).
      inversion IH1 as [| | ? ? ? Hwf_rho' Hidx Hwf_mfix| |]. subst.
      specialize (IH2 Hwfe Hwf2).
      unfold fix_body in Hfb.
      destruct (nth_error mfix idx) as [d |] eqn:Hd; [| discriminate].
      injection Hfb as Hbody_eq.
      assert (Hwf_d := proj1 (Forall_forall _ _) Hwf_mfix d (nth_error_In _ _ Hd)).
      destruct Hwf_d as [Hlam_d Hwf_dbody].
      apply IH3.
      + constructor; [assumption |].
        apply (well_formed_env_make_rec_env Σ_tail); assumption.
      + simpl. rewrite make_rec_env_length.
        rewrite Hbody_eq in Hwf_dbody.
        now apply (wellformed_tLambda Σ_tail) in Hwf_dbody.
    (* eval_LetIn_step *)
    - intros na b t0 v1' r rho0 f1 f2 t1 t2 _ IH1 _ IH2 Hwfe Hwft.
      destruct r; [| exact I].
      apply (wellformed_tLetIn Σ_tail) in Hwft as [Hwfb Hwft0].
      specialize (IH1 Hwfe Hwfb).
      apply IH2.
      + constructor; assumption.
      + simpl. exact Hwft0.
    (* eval_Construct_step *)
    - intros ind c args vs dc rho0 fs ts Hdc _ IHmany Hwfe Hwft.
      apply (wellformed_tConstruct Σ_tail) in Hwft as [hl Hwft].
      constructor. exact (IHmany Hwfe Hwft).
      subst rho0; cbn. now rewrite Nnat.Nat2N.id.
    (* eval_Case_step *)
    - intros ind npars mch brs rho0 dc vs body c r f1 f2 t1 t2
             _ IH1 Hdc Hfind _ IH2 Hwfe Hwft.
      destruct r; [| exact I].
      pose proof (wellformed_tCase_mch Σ_tail _ _ _ _ _ Hwft) as Hwf_mch.
      specialize (IH1 Hwfe Hwf_mch). inversion IH1 as [? ? Hwf_vs | | | |]. subst.
      pose proof (find_branch_wellformed Σ_tail _ _ _ _ _ _ _ _ Hwft Hfind) as Hwf_body.
      apply IH2.
      + unfold well_formed_env. apply Forall_app. split.
        * apply Forall_rev. exact Hwf_vs.
        * exact Hwfe.
      + rewrite length_app, length_rev. rewrite Nat.add_comm.
        exact Hwf_body.
    (* eval_Proj_step *)
    - intros p c rho0 vs v0 f1 t1 _ IH Hnth Hwfe Hwft.
      apply (wellformed_tProj Σ_tail) in Hwft.
      specialize (IH Hwfe Hwft). inversion IH as [? ? Hwf_vs | | | |]. subst.
      eapply Forall_forall in Hwf_vs; [exact Hwf_vs |].
      eapply nth_error_In. exact Hnth.
    (* eval_Const_step — KEY CASE: bridge from Σ to Σ_tail *)
    - intros k body v0 decl rho0 f0 t0 Hdecl_Σ Hbody _ IH Hwfe Hwft.
      (* From wellformed: lookup_constant Σ_tail k succeeds *)
      destruct (wellformed_tConst_lookup Σ_tail _ _ Hwft) as [d_tail Hlk_tail].
      (* Extract declared_constant from lookup_constant *)
      unfold lookup_constant in Hlk_tail.
      destruct (lookup_env Σ_tail k) as [[cb|ind]|] eqn:Hlenv;
        simpl in Hlk_tail; try discriminate.
      injection Hlk_tail as <-.
      (* extends: lookup Σ_tail k lifts to lookup Σ k *)
      pose proof (Hext _ _ Hlenv) as Hdecl_Σ'.
      (* lookup determinism: decl = d_tail *)
      rewrite Hdecl_Σ in Hdecl_Σ'. injection Hdecl_Σ' as <-.
      apply IH.
      + constructor.
      + exact (Hgw_tail _ _ _ Hlenv Hbody).
    (* eval_Prim_step *)
    - intros rho0 p p' htr Hwf Hwft.
      constructor.
    (* eval_PrimArray_step *)
    - intros a rho0 d vs fs ts _ IH Hwfe Hwft.
      apply wellformed_tPrim_array in Hwft as [Ha Hwft].
      specialize (IH Hwfe Hwft).
      constructor; [exact Ha | exact (Forall_inv IH) | exact (Forall_inv_tail IH)].
    (* eval_many_nil *)
    - intros rho0 _ _. constructor.
    (* eval_many_cons *)
    - intros rho0 e0 es v0 vs f1 fs t1 ts _ IH_e _ IH_es Hwfe Hwft.
      inversion Hwft as [| ? ? Hwf_hd Hwf_tl]. subst.
      constructor.
      + exact (IH_e Hwfe Hwf_hd).
      + exact (IH_es Hwfe Hwf_tl).
    (* eval_step *)
    - intros rho0 e0 r f0 t0 _ IH. exact IH.
  Qed.

End WF_EVAL.


(** ** Eval equivalence: restricting Σ to a sub-environment *)

Section EVAL_RESTRICT.

  Context {efl : EEnvFlags} {HnoLazy : NoLazyForce efl}.
  Context {trace : Type}
          {Hf : @LambdaBox_resource nat}
          {Ht : @LambdaBox_resource trace}.
  Context (Σ : EAst.global_context).

  (** If a term is wellformed w.r.t. Σ_tail and evaluates under Σ,
      then it evaluates identically under Σ_tail (same result, fuel, trace).
      Combined with well-formedness preservation.
      Fuel/trace are preserved because [one_i], [<+>], [<0>] don't depend on Σ. *)
  Lemma eval_env_fuel_restrict Σ_tail rho e r f t :
    EWellformed.wf_glob Σ_tail ->
    EGlobalEnv.extends Σ_tail Σ ->
    well_formed_env Σ_tail rho ->
    wellformed Σ_tail (List.length rho) e = true ->
    @eval_env_fuel trace Hf Ht Σ rho e r f t ->
    @eval_env_fuel trace Hf Ht Σ_tail rho e r f t /\
    match r with Val v => well_formed_val Σ_tail v | OOT => True end.
  Proof.
    intros Hwf_tail Hext.
    pose proof (wf_glob_globals_wf Σ_tail Hwf_tail) as Hgw_tail.
    intros Hwf_env Hwf_e Heval.
    set (Pstep := fun (rho : fuel_sem.env) (e : EAst.term)
                      (r : fuel_sem.result) (f : nat) (t : trace) =>
      well_formed_env Σ_tail rho ->
      wellformed Σ_tail (List.length rho) e = true ->
      @fuel_sem.eval_env_step trace Hf Ht Σ_tail rho e r f t /\
      match r with fuel_sem.Val v => well_formed_val Σ_tail v | fuel_sem.OOT => True end).
    set (Pmany := fun (rho : fuel_sem.env) (es : list EAst.term)
                      (vs : list fuel_sem.value) (fs : nat) (ts : trace) =>
      well_formed_env Σ_tail rho ->
      Forall (fun e => wellformed Σ_tail (List.length rho) e = true) es ->
      @fuel_sem.eval_fuel_many trace Hf Ht Σ_tail rho es vs fs ts /\
      Forall (well_formed_val Σ_tail) vs).
    set (Pfuel := fun (rho : fuel_sem.env) (e : EAst.term)
                      (r : fuel_sem.result) (f : nat) (t : trace) =>
      well_formed_env Σ_tail rho ->
      wellformed Σ_tail (List.length rho) e = true ->
      @eval_env_fuel trace Hf Ht Σ_tail rho e r f t /\
      match r with fuel_sem.Val v => well_formed_val Σ_tail v | fuel_sem.OOT => True end).
    enough (Haux : Pfuel rho e r f t) by exact (Haux Hwf_env Hwf_e).
    apply (@fuel_sem.eval_env_fuel_ind' trace Hf Ht Σ Pstep Pmany Pfuel);
      try exact Heval;
    unfold Pstep, Pmany, Pfuel; try solve [intros; exact I].
    (* eval_Rel_fuel *)
    - intros n rho0 v0 Hnth Hwfe Hwft. split.
      + eapply fuel_sem.eval_Rel_fuel; eassumption.
      + apply (wellformed_tRel Σ_tail) in Hwft.
        eapply Forall_forall in Hwfe; [exact Hwfe |].
        eapply nth_error_In. exact Hnth.
    (* eval_Lam_fuel *)
    - intros body rho0 na Hwfe Hwft. split.
      + eapply fuel_sem.eval_Lam_fuel.
      + apply (wellformed_tLambda Σ_tail) in Hwft.
        apply (Wf_Clos Σ_tail); [exact Hwfe | exact Hwft].
    (* eval_Fix_fuel *)
    - intros mfix idx rho0 Hwfe Hwft. split.
      + eapply fuel_sem.eval_Fix_fuel.
      + apply (wellformed_tFix Σ_tail) in Hwft as [Hidx Hwf_mfix].
        apply (Wf_ClosFix Σ_tail); assumption.
    (* eval_App_step: e1 → Clos_v *)
    - intros e1 e2 body v2 r0 na rho0 rho' f1 f2 f3 t1 t2 t3
             _ IH1 _ IH2 _ IH3 Hwfe Hwft.
      apply (wellformed_tApp Σ_tail) in Hwft as [Hwf1 Hwf2].
      destruct (IH1 Hwfe Hwf1) as [Heval1' Hwf_clos].
      inversion Hwf_clos as [| ? ? ? Hwf_rho' Hwf_body | | |]. subst.
      destruct (IH2 Hwfe Hwf2) as [Heval2' Hwf_v2].
      destruct (IH3 ltac:(constructor; assumption) Hwf_body) as [Heval3' Hwf_r].
      split; [| destruct r0; [exact Hwf_r | exact I]].
      eapply fuel_sem.eval_App_step; eassumption.
    (* eval_App_step_OOT1 *)
    - intros e1 e2 rho0 f1 t1 _ IH1 Hwfe Hwft.
      apply (wellformed_tApp Σ_tail) in Hwft as [Hwf1 _].
      destruct (IH1 Hwfe Hwf1) as [Heval1' _].
      split; [| exact I].
      eapply fuel_sem.eval_App_step_OOT1; eassumption.
    (* eval_App_step_OOT2 *)
    - intros e1 e2 v1 rho0 f1 f2 t1 t2 _ IH1 _ IH2 Hwfe Hwft.
      apply (wellformed_tApp Σ_tail) in Hwft as [Hwf1 Hwf2].
      destruct (IH1 Hwfe Hwf1) as [Heval1' _].
      destruct (IH2 Hwfe Hwf2) as [Heval2' _].
      split; [| exact I].
      eapply fuel_sem.eval_App_step_OOT2; eassumption.
    (* eval_FixApp_step: e1 → ClosFix_v *)
    - intros e1 e2 body rho0 rho' rho'' idx na mfix v2 r0
             f1 f2 f3 t1 t2 t3
             _ IH1 Hfb Hmre _ IH2 _ IH3 Hwfe Hwft.
      apply (wellformed_tApp Σ_tail) in Hwft as [Hwf1 Hwf2].
      destruct (IH1 Hwfe Hwf1) as [Heval1' Hwf_fix].
      inversion Hwf_fix as [| | ? ? ? Hwf_rho' Hidx Hwf_mfix| |]. subst.
      destruct (IH2 Hwfe Hwf2) as [Heval2' Hwf_v2].
      unfold fix_body in Hfb.
      destruct (nth_error mfix idx) as [d |] eqn:Hd; [| discriminate].
      injection Hfb as Hbody_eq.
      assert (Hwf_d := proj1 (Forall_forall _ _) Hwf_mfix d (nth_error_In _ _ Hd)).
      destruct Hwf_d as [Hlam_d Hwf_dbody].
      rewrite Hbody_eq in Hwf_dbody.
      apply (wellformed_tLambda Σ_tail) in Hwf_dbody.
      destruct (IH3
        ltac:(constructor; [assumption |
               apply (well_formed_env_make_rec_env Σ_tail); assumption])
        ltac:(simpl; rewrite make_rec_env_length; exact Hwf_dbody))
        as [Heval3' Hwf_r].
      split; [| destruct r0; [exact Hwf_r | exact I]].
      assert (Hfb' : fix_body mfix idx = Some (EAst.tLambda na body)).
      { unfold fix_body. rewrite Hd. f_equal. exact Hbody_eq. }
      eapply fuel_sem.eval_FixApp_step;
        [eassumption | exact Hfb' | reflexivity | eassumption | eassumption].
    (* eval_LetIn_step *)
    - intros na b t0 v1' r0 rho0 f1 f2 t1 t2 _ IH1 _ IH2 Hwfe Hwft.
      apply (wellformed_tLetIn Σ_tail) in Hwft as [Hwfb Hwft0].
      destruct (IH1 Hwfe Hwfb) as [Heval1' Hwf_v1].
      destruct (IH2 ltac:(constructor; assumption) Hwft0) as [Heval2' Hwf_r].
      split; [| destruct r0; [exact Hwf_r | exact I]].
      eapply fuel_sem.eval_LetIn_step; eassumption.
    (* eval_LetIn_step_OOT *)
    - intros na b t0 rho0 f1 t1 _ IH1 Hwfe Hwft.
      apply (wellformed_tLetIn Σ_tail) in Hwft as [Hwfb _].
      destruct (IH1 Hwfe Hwfb) as [Heval1' _].
      split; [| exact I].
      eapply fuel_sem.eval_LetIn_step_OOT; eassumption.
    (* eval_Construct_step *)
    - intros ind c args vs dc rho0 fs ts Hdc _ IHmany Hwfe Hwft.
      apply (wellformed_tConstruct Σ_tail) in Hwft as [hl Hwft].
      destruct (IHmany Hwfe Hwft) as [Hmany' Hwf_vs].
      split.
      + eapply fuel_sem.eval_Construct_step; eassumption.
      + constructor. exact Hwf_vs. subst rho0; cbn; now rewrite Nnat.Nat2N.id.
    (* eval_Construct_step_OOT *)
    - intros ind c args args_done args_rest e0 vs rho0 fs f0 t0 ts
             Hargs _ IHmany _ IHe Hwfe Hwft.
      apply (wellformed_tConstruct Σ_tail) in Hwft as [hl Hwft].
      pose proof Hargs as Hargs'.
      rewrite Hargs in Hwft. apply Forall_app in Hwft as [Hwf_done Hwf_rest].
      inversion Hwf_rest as [| ? ? Hwf_e0 _]. subst.
      destruct (IHmany Hwfe Hwf_done) as [Hmany' _].
      destruct (IHe Hwfe Hwf_e0) as [Heval_e' _].
      split; [| exact I].
      eapply fuel_sem.eval_Construct_step_OOT;
        [exact Hargs' | exact Hmany' | exact Heval_e'].
    (* eval_Case_step *)
    - intros ind npars mch brs rho0 dc vs body c r0 f1 f2 t1 t2
             _ IH1 Hdc Hfind _ IH2 Hwfe Hwft.
      pose proof (wellformed_tCase_mch Σ_tail _ _ _ _ _ Hwft) as Hwf_mch.
      destruct (IH1 Hwfe Hwf_mch) as [Heval1' Hwf_con].
      inversion Hwf_con as [? ? Hwf_vs | | | |]. subst.
      pose proof (find_branch_wellformed Σ_tail _ _ _ _ _ _ _ _ Hwft Hfind) as Hwf_body.
      assert (Hwfe' : well_formed_env Σ_tail (List.rev vs ++ rho0)).
      { unfold well_formed_env. apply Forall_app. split.
        - apply Forall_rev. exact Hwf_vs.
        - exact Hwfe. }
      assert (Hwft' : wellformed Σ_tail (List.length (List.rev vs ++ rho0)) body = true).
      { rewrite length_app, length_rev. rewrite Nat.add_comm. exact Hwf_body. }
      destruct (IH2 Hwfe' Hwft') as [Heval2' Hwf_r].
      split; [| destruct r0; [exact Hwf_r | exact I]].
      eapply fuel_sem.eval_Case_step;
        [eassumption | reflexivity | exact Hfind | eassumption].
    (* eval_Case_step_OOT *)
    - intros ind npars mch brs rho0 f1 t1 _ IH1 Hwfe Hwft.
      pose proof (wellformed_tCase_mch Σ_tail _ _ _ _ _ Hwft) as Hwf_mch.
      destruct (IH1 Hwfe Hwf_mch) as [Heval1' _].
      split; [| exact I].
      eapply fuel_sem.eval_Case_step_OOT; eassumption.
    (* eval_Proj_step *)
    - intros p c rho0 vs v0 f1 t1 _ IH Hnth Hwfe Hwft.
      apply (wellformed_tProj Σ_tail) in Hwft.
      destruct (IH Hwfe Hwft) as [Heval1' Hwf_con].
      inversion Hwf_con as [? ? Hwf_vs | | | |]. subst.
      split.
      + eapply fuel_sem.eval_Proj_step; eassumption.
      + eapply Forall_forall in Hwf_vs; [exact Hwf_vs |].
        eapply nth_error_In. exact Hnth.
    (* eval_Proj_step_OOT *)
    - intros p c rho0 f1 t1 _ IH Hwfe Hwft.
      apply (wellformed_tProj Σ_tail) in Hwft.
      destruct (IH Hwfe Hwft) as [Heval1' _].
      split; [| exact I].
      eapply fuel_sem.eval_Proj_step_OOT; eassumption.
    (* eval_Const_step — bridge declared_constant from Σ to Σ_tail.
       The body evaluation now keeps its explicit source fuel parameter. *)
    - intros k body v0 decl rho0 f0 t0 Hdecl_Σ Hbody Heval_body IH Hwfe Hwft.
      destruct (wellformed_tConst_lookup Σ_tail _ _ Hwft) as [d_tail Hlk_tail].
      unfold lookup_constant in Hlk_tail.
      destruct (lookup_env Σ_tail k) as [[cb|ind]|] eqn:Hlenv;
        simpl in Hlk_tail; try discriminate.
      injection Hlk_tail as <-.
      pose proof (Hext _ _ Hlenv) as Hdecl_Σ'.
      rewrite Hdecl_Σ in Hdecl_Σ'. injection Hdecl_Σ' as <-.
      destruct (IH ltac:(constructor) (Hgw_tail _ _ _ Hlenv Hbody))
        as [Heval0' Hwf_v].
      split; [| exact Hwf_v].
      eapply fuel_sem.eval_Const_step; [exact Hlenv | exact Hbody | exact Heval0'].
    (* eval_Prim_step *)
    - intros rho0 p p' htr Hwf Hwft.
      split. constructor; assumption. constructor.
    (* eval_PrimArray_step *)
    - intros a rho0 d vs fs ts _ IH Hwfe Hwft.
      apply (wellformed_tPrim_array Σ_tail) in Hwft as [Ha Hwft].
      destruct (IH Hwfe Hwft) as [Hmany' Hwfs].
      split; [eapply fuel_sem.eval_PrimArray_step; exact Hmany' |].
      constructor; [exact Ha | exact (Forall_inv Hwfs) | exact (Forall_inv_tail Hwfs)].
    (* eval_PrimArray_step_OOT *)
    - intros a args_done args_rest e0 vs rho0 fs f0 t0 ts
             Hargs _ IHmany _ IHe Hwfe Hwft.
      apply (wellformed_tPrim_array Σ_tail) in Hwft as [_ Hwft].
      pose proof Hargs as Hargs'.
      rewrite Hargs in Hwft. apply Forall_app in Hwft as [Hwf_done Hwf_rest].
      inversion Hwf_rest as [| ? ? Hwf_e0 _]. subst.
      destruct (IHmany Hwfe Hwf_done) as [Hmany' _].
      destruct (IHe Hwfe Hwf_e0) as [Heval_e' _].
      split; [| exact I].
      eapply fuel_sem.eval_PrimArray_step_OOT;
        [exact Hargs' | exact Hmany' | exact Heval_e'].
    (* eval_many_nil *)
    - intros rho0 _ _. split; [constructor | constructor].
    (* eval_many_cons *)
    - intros rho0 e0 es v0 vs f1 fs t1 ts _ IH_e _ IH_es Hwfe Hwft.
      inversion Hwft as [| ? ? Hwf_hd Hwf_tl]. subst.
      destruct (IH_e Hwfe Hwf_hd) as [Heval1' Hwf_v0].
      destruct (IH_es Hwfe Hwf_tl) as [Hmany' Hwf_vs].
      split.
      + eapply fuel_sem.eval_many_cons; eassumption.
      + constructor; assumption.
    (* eval_OOT *)
    - intros rho0 e0 f0 Hlt Hwfe Hwft. split.
      + eapply fuel_sem.eval_OOT. exact Hlt.
      + exact I.
    (* eval_step *)
    - intros rho0 e0 r0 f0 t0 _ IH Hwfe Hwft.
      destruct (IH Hwfe Hwft) as [Heval0' Hwf_r].
      split; [| exact Hwf_r].
      eapply fuel_sem.eval_step. eassumption.
  Qed.

  (** Eval monotonicity: evaluation under a sub-environment lifts to the
      full environment. This is the easy direction (more globals available).
      Doesn't need well-formedness. *)
  Lemma eval_env_fuel_extends Σ_tail rho e r f t :
    EGlobalEnv.extends Σ_tail Σ ->
    @eval_env_fuel trace Hf Ht Σ_tail rho e r f t ->
    @eval_env_fuel trace Hf Ht Σ rho e r f t.
  Proof.
    intros Hext Heval.
    set (Pstep := fun (rho : fuel_sem.env) (e : EAst.term)
                      (r : fuel_sem.result) (f : nat) (t : trace) =>
      @fuel_sem.eval_env_step trace Hf Ht Σ rho e r f t).
    set (Pmany := fun (rho : fuel_sem.env) (es : list EAst.term)
                      (vs : list fuel_sem.value) (fs : nat) (ts : trace) =>
      @fuel_sem.eval_fuel_many trace Hf Ht Σ rho es vs fs ts).
    set (Pfuel := fun (rho : fuel_sem.env) (e : EAst.term)
                      (r : fuel_sem.result) (f : nat) (t : trace) =>
      @eval_env_fuel trace Hf Ht Σ rho e r f t).
    enough (Haux : Pfuel rho e r f t) by exact Haux.
    apply (@fuel_sem.eval_env_fuel_ind' trace Hf Ht Σ_tail Pstep Pmany Pfuel);
      try exact Heval; unfold Pstep, Pmany, Pfuel; intros.
    - eapply fuel_sem.eval_Rel_fuel; eassumption.
    - eapply fuel_sem.eval_Lam_fuel.
    - eapply fuel_sem.eval_Fix_fuel.
    - eapply fuel_sem.eval_App_step; eassumption.
    - eapply fuel_sem.eval_App_step_OOT1; eassumption.
    - eapply fuel_sem.eval_App_step_OOT2; eassumption.
    - eapply fuel_sem.eval_FixApp_step; eassumption.
    - eapply fuel_sem.eval_LetIn_step; eassumption.
    - eapply fuel_sem.eval_LetIn_step_OOT; eassumption.
    - eapply fuel_sem.eval_Construct_step; eassumption.
    - eapply fuel_sem.eval_Construct_step_OOT; eassumption.
    - eapply fuel_sem.eval_Case_step; eassumption.
    - eapply fuel_sem.eval_Case_step_OOT; eassumption.
    - eapply fuel_sem.eval_Proj_step; eassumption.
    - eapply fuel_sem.eval_Proj_step_OOT; eassumption.
    - (* eval_Const_step *)
      eapply fuel_sem.eval_Const_step; [| eassumption | eassumption].
      unfold declared_constant in *. exact (Hext _ _ H).
    - constructor; assumption.
    - eapply fuel_sem.eval_PrimArray_step; eassumption.
    - eapply fuel_sem.eval_PrimArray_step_OOT; eassumption.
    - constructor.
    - eapply fuel_sem.eval_many_cons; eassumption.
    - eapply fuel_sem.eval_OOT; eassumption.
    - eapply fuel_sem.eval_step. eassumption.
  Qed.

End EVAL_RESTRICT.
