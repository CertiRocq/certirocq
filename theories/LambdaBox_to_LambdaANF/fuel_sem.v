(* Environment-based big-step resource semantics for MetaRocq's EAst.term *)

(** Stdlib *)
From Stdlib Require Import Arith.Arith Lists.List.

(** MetaRocq *)
From MetaRocq.Erasure Require Import EAst EGlobalEnv EPrimitive.
From MetaRocq.Common Require Import Primitive BasicAst Kernames.

(** CertiRocq *)
From CertiRocq.Common Require Import AstCommon.
From CertiRocq.LambdaANF Require Import algebra.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common.

Import ListNotations.

Open Scope alg_scope.


(** * Source values *)

Inductive value :=
| Con_v : dcon -> list value -> value
| Clos_v : list value -> name -> EAst.term -> value
| ClosFix_v : list value -> list (EAst.def EAst.term) -> nat -> value
(* Primitive values: integers, floats, strings, and arrays of values, as
   in MetaRocq's [StepIndex.Values.value] *)
| Prim_v : EPrimitive.prim_val value -> value.

Definition env := list value.

Lemma value_ind' (P : value -> Prop) :
  (forall dc vs, Forall P vs -> P (Con_v dc vs)) ->
  (forall vs na e, Forall P vs -> P (Clos_v vs na e)) ->
  (forall vs mfix n, Forall P vs -> P (ClosFix_v vs mfix n)) ->
  (forall p, P (Prim_v (prim_of_primitive_value p))) ->
  (forall d vs, P d -> Forall P vs ->
     P (Prim_v (EPrimitive.prim_array {| EPrimitive.array_default := d; EPrimitive.array_value := vs |}))) ->
  (forall v, P v).
Proof.
  intros H1 H2 H3 H4 H5.
  fix IHv 1; intros v. destruct v.
  - eapply H1. induction l.
    constructor.
    constructor. eapply IHv. eassumption.
  - eapply H2. induction l.
    constructor.
    constructor. eapply IHv. eassumption.
  - eapply H3. induction l.
    constructor.
    constructor. eapply IHv. eassumption.
  - destruct p as [t m]. destruct m as [i|f|s|[d vs]].
    + exact (H4 (existT _ AstCommon.primInt i)).
    + exact (H4 (existT _ AstCommon.primFloat f)).
    + exact (H4 (existT _ AstCommon.primString s)).
    + eapply H5; [eapply IHv|]. induction vs.
      constructor.
      constructor. eapply IHv. eassumption.
Qed.


(** * Result type *)

Inductive result :=
| Val : value -> result
| OOT : result.


(** * Resource class for EAst.term *)

Class LambdaBox_resource {A} :=
  { HRes :: @resource EAst.term A }.


(** * Utilities *)

Section Util.

  (** Build the recursive environment for a fixpoint.
      Each mutual function gets a ClosFix_v pointing back to the whole mfix. *)
  Definition make_rec_env (mfix : list (EAst.def EAst.term)) (rho : env) : env :=
    let fix make_env_aux (n : nat) :=
        match n with
        | O => rho
        | S n' =>
          let env' := make_env_aux n' in
          (ClosFix_v rho mfix n') :: env'
        end
    in
    make_env_aux (List.length mfix).

  (** Find the branch matching constructor index [c] with [nargs] arguments *)
  Fixpoint find_branch (ind : inductive) (c : nat) (nargs : nat)
           (brs : list (list name * EAst.term)) : option EAst.term :=
    match brs with
    | [] => None
    | (names, body) :: brs' =>
      if Nat.eqb c 0 then
        if Nat.eqb (List.length names) nargs then Some body
        else None (* arity mismatch *)
      else find_branch ind (c - 1) nargs brs'
    end.

  (** Look up the idx-th function body in a fixpoint *)
  Definition fix_body (mfix : list (EAst.def EAst.term)) (idx : nat)
    : option EAst.term :=
    match nth_error mfix idx with
    | Some d => Some d.(dbody)
    | None => None
    end.

End Util.


Section FUEL_SEM.

  Context {trace : Type}
          {Hf : @LambdaBox_resource nat}
          {Ht : @LambdaBox_resource trace}.

  Context (Σ : EAst.global_context).

  (** * Big-step resource semantics for EAst.term *)

  Inductive eval_env_step : env -> EAst.term -> result -> nat -> trace -> Prop :=

  (** ** Immediate values *)
  | eval_Rel_fuel :
      forall (n : nat) (rho : env) (v : value),
        nth_error rho n = Some v ->
        eval_env_step rho (EAst.tRel n) (Val v)
                      <0>
                      <0>
  | eval_Lam_fuel :
      forall (body : EAst.term) (rho : env) (na : name),
        eval_env_step rho (EAst.tLambda na body)
                      (Val (Clos_v rho na body))
                      <0>
                      <0>
  | eval_Fix_fuel :
      forall (mfix : list (EAst.def EAst.term)) (idx : nat) (rho : env),
        eval_env_step rho (EAst.tFix mfix idx)
                      (Val (ClosFix_v rho mfix idx))
                      <0>
                      <0>

  (** ** Application: function is a closure *)
  | eval_App_step :
      forall (e1 e2 body : EAst.term) v2 r (na : name) (rho rho' : env)
             f1 f2 f3 t1 t2 t3,
        eval_env_fuel rho e1 (Val (Clos_v rho' na body)) f1 t1 ->
        eval_env_fuel rho e2 (Val v2) f2 t2 ->
        eval_env_fuel (v2 :: rho') body r f3 t3 ->
        eval_env_step rho (EAst.tApp e1 e2) r (f1 <+> f2 <+> f3) (t1 <+> t2 <+> t3)
  | eval_App_step_OOT1 :
      forall (e1 e2 : EAst.term) (rho : env) f1 t1,
        eval_env_fuel rho e1 OOT f1 t1 ->
        eval_env_step rho (EAst.tApp e1 e2) OOT f1 t1
  | eval_App_step_OOT2 :
      forall (e1 e2 : EAst.term) (v : value) (rho : env) f1 f2 t1 t2,
        eval_env_fuel rho e1 (Val v) f1 t1 ->
        eval_env_fuel rho e2 OOT f2 t2 ->
        eval_env_step rho (EAst.tApp e1 e2) OOT (f1 <+> f2) (t1 <+> t2)

  (** ** Application: function is a fix closure *)
  | eval_FixApp_step :
      forall (e1 e2 body : EAst.term) (rho rho' rho'' : env) (idx : nat) (na : name)
             (mfix : list (EAst.def EAst.term)) (v2 : value) r f1 f2 f3 t1 t2 t3,
        eval_env_fuel rho e1 (Val (ClosFix_v rho' mfix idx)) f1 t1 ->
        fix_body mfix idx = Some (EAst.tLambda na body) ->
        make_rec_env mfix rho' = rho'' ->
        eval_env_fuel rho e2 (Val v2) f2 t2 ->
        eval_env_fuel (v2 :: rho'') body r f3 t3 ->
        eval_env_step rho (EAst.tApp e1 e2) r (f1 <+> f2 <+> f3) (t1 <+> t2 <+> t3)

  (** ** Let binding *)
  | eval_LetIn_step :
      forall (na : name) (b t : EAst.term) (v1 : value) (r : result) (rho : env)
             f1 f2 t1 t2,
        eval_env_fuel rho b (Val v1) f1 t1 ->
        eval_env_fuel (v1 :: rho) t r f2 t2 ->
        eval_env_step rho (EAst.tLetIn na b t) r (f1 <+> f2) (t1 <+> t2)
  | eval_LetIn_step_OOT :
      forall (na : name) (b t : EAst.term) (rho : env) f1 t1,
        eval_env_fuel rho b OOT f1 t1 ->
        eval_env_step rho (EAst.tLetIn na b t) OOT f1 t1

  (** ** Constructor *)
  | eval_Construct_step :
      forall (ind : inductive) (c : nat) (args : list EAst.term)
             (vs : list value) (rho : env) (dc : dcon) fs ts,
        dc = dcon_of_con ind c ->
        eval_fuel_many rho args vs fs ts ->
        eval_env_step rho (EAst.tConstruct ind c args) (Val (Con_v dc vs)) fs ts
  | eval_Construct_step_OOT :
      forall (ind : inductive) (c : nat) (args args_done args_rest : list EAst.term)
             (e : EAst.term) (vs : list value) (rho : env) fs f t ts,
        args = args_done ++ e :: args_rest ->
        eval_fuel_many rho args_done vs fs ts ->
        eval_env_fuel rho e OOT f t ->
        eval_env_step rho (EAst.tConstruct ind c args) OOT (fs <+> f) (ts <+> t)

  (** ** Case analysis *)
  | eval_Case_step :
      forall (ind : inductive) (npars : nat) (mch : EAst.term) (brs : list (list name * EAst.term))
             (rho : env) (dc : dcon) (vs : list value) (body : EAst.term)
             (c : nat) (r : result) f1 f2 t1 t2,
        eval_env_fuel rho mch (Val (Con_v dc vs)) f1 t1 ->
        dc = dcon_of_con ind c ->
        find_branch ind c (List.length vs) brs = Some body ->
        eval_env_fuel ((List.rev vs) ++ rho) body r f2 t2 ->
        eval_env_step rho (EAst.tCase (ind, npars) mch brs) r (f1 <+> f2) (t1 <+> t2)
  | eval_Case_step_OOT :
      forall (ind : inductive) (npars : nat) (mch : EAst.term) (brs : list (list name * EAst.term))
             (rho : env) f1 t1,
        eval_env_fuel rho mch OOT f1 t1 ->
        eval_env_step rho (EAst.tCase (ind, npars) mch brs) OOT f1 t1

  (** ** Projection *)
  (* Projections apply to records (single constructor, index 0).
     In the erased language, parameters are stripped (has_cstr_params = false),
     so we index by proj_arg alone (proj_npars = 0). *)
  | eval_Proj_step :
      forall (p : projection) (c : EAst.term) (rho : env)
             (vs : list value) (v : value) f1 t1,
        eval_env_fuel rho c (Val (Con_v (dcon_of_con p.(proj_ind) 0) vs)) f1 t1 ->
        nth_error vs p.(proj_arg) = Some v ->
        eval_env_step rho (EAst.tProj p c) (Val v) f1 t1
  | eval_Proj_step_OOT :
      forall (p : projection) (c : EAst.term) (rho : env) f1 t1,
        eval_env_fuel rho c OOT f1 t1 ->
        eval_env_step rho (EAst.tProj p c) OOT f1 t1

  (** ** Constant (delta reduction) *)
  | eval_Const_step :
      forall (k : kername) (body : EAst.term) (v : value)
             (decl : EAst.constant_body) (rho : env) f t,
        declared_constant Σ k decl ->
        decl.(EAst.cst_body) = Some body ->
        eval_env_fuel [] body (Val v) f t ->
        eval_env_step rho (EAst.tConst k) (Val v) f t

  (** ** Primitive values *)
  (* Integers, floats and strings *)
  | eval_Prim_step rho p v :
    trans_prim_val p = Some v ->
    eval_env_step rho (EAst.tPrim p) (Val (Prim_v (prim_of_primitive_value v))) <0> <0>
  (* Array literals: their default value, then their elements, from left to
     right, as the ANF and CPS translations evaluate them *)
  | eval_PrimArray_step :
      forall (a : array_model EAst.term) (rho : env) (d : value) (vs : list value) fs ts,
        eval_fuel_many rho (array_default a :: array_value a) (d :: vs) fs ts ->
        eval_env_step rho (EAst.tPrim (prim_array a))
          (Val (Prim_v (prim_array {| array_default := d; array_value := vs |}))) fs ts
  | eval_PrimArray_step_OOT :
      forall (a : array_model EAst.term) (args_done args_rest : list EAst.term)
             (e : EAst.term) (vs : list value) (rho : env) fs f t ts,
        array_default a :: array_value a = args_done ++ e :: args_rest ->
        eval_fuel_many rho args_done vs fs ts ->
        eval_env_fuel rho e OOT f t ->
        eval_env_step rho (EAst.tPrim (prim_array a)) OOT (fs <+> f) (ts <+> t)

  (** ** Mutual evaluation of argument lists *)
  with eval_fuel_many : env -> list EAst.term -> list value -> nat -> trace -> Prop :=
  | eval_many_nil :
      forall rho,
        eval_fuel_many rho [] [] <0> <0>
  | eval_many_cons :
      forall rho e es v vs f fs t ts,
        eval_env_fuel rho e (Val v) f t ->
        eval_fuel_many rho es vs fs ts ->
        eval_fuel_many rho (e :: es) (v :: vs) (f <+> fs) (t <+> ts)

  (** ** Top-level fuel-indexed evaluation *)
  with eval_env_fuel : env -> EAst.term -> result -> nat -> trace -> Prop :=
  (* OOT *)
  | eval_OOT :
      forall rho (e : EAst.term) f,
        (f < one_i e)%nat ->
        eval_env_fuel rho e OOT f <0>
  (* STEP *)
  | eval_step :
      forall rho (e : EAst.term) r (f : nat) t,
        eval_env_step rho e r f t ->
        eval_env_fuel rho e r (f <+> (one_i e)) (t <+> (one_i e)).

  Scheme eval_env_step_ind' := Minimality for eval_env_step Sort Prop
    with eval_fuel_many_ind' := Minimality for eval_fuel_many Sort Prop
    with eval_env_fuel_ind' := Minimality for eval_env_fuel Sort Prop.

  (** [eval_Prim_step], for a value given up to conversion *)
  Lemma eval_Prim_step_eq rho p v pv :
    trans_prim_val p = Some v ->
    pv = prim_of_primitive_value v ->
    eval_env_step rho (EAst.tPrim p) (Val (Prim_v pv)) <0> <0>.
  Proof. intros h ->. now constructor. Qed.


  (** * Value determinism *)

  Lemma eval_val_det rho e v1 v2 f1 t1 f2 t2 :
    eval_env_fuel rho e (Val v1) f1 t1 ->
    eval_env_fuel rho e (Val v2) f2 t2 ->
    v1 = v2.
  Proof.
    intros Heval1. revert v2 f2 t2.
    set (Pdet := fun (rho : env) (e : EAst.term) (r : result) (f : nat) (t : trace) =>
      match r with
      | Val v1 => forall v2 f2 t2,
          eval_env_fuel rho e (Val v2) f2 t2 -> v1 = v2
      | OOT => True
      end).
    set (Pmany := fun (rho : env) (es : list EAst.term) (vs : list value)
                      (fs : nat) (ts : trace) =>
      forall vs2 fs2 ts2,
        eval_fuel_many rho es vs2 fs2 ts2 -> vs = vs2).
    enough (Haux : Pdet rho e (Val v1) f1 t1) by exact Haux.
    apply (eval_env_fuel_ind' Pdet Pmany Pdet); try exact Heval1;
    unfold Pdet, Pmany; try solve [intros; exact I].
    (* eval_Rel_fuel *)
    - intros n rho0 v Hnth v2 f2 t2 Heval2.
      remember (EAst.tRel n) as ea in Heval2.
      remember (Val v2) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tRel n) as ea in H.
      remember (Val v2) as rv in H.
      destruct H; try discriminate.
      injection Heqea as <-. injection Heqrv as <-. congruence.
    (* eval_Lam_fuel *)
    - intros body rho0 na v2 f2 t2 Heval2.
      remember (EAst.tLambda na body) as ea in Heval2.
      remember (Val v2) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tLambda na body) as ea in H.
      remember (Val v2) as rv in H.
      destruct H; try discriminate.
      injection Heqea as <- <-. injection Heqrv as <-. reflexivity.
    (* eval_Fix_fuel *)
    - intros mfix idx rho0 v2 f2 t2 Heval2.
      remember (EAst.tFix mfix idx) as ea in Heval2.
      remember (Val v2) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tFix mfix idx) as ea in H.
      remember (Val v2) as rv in H.
      destruct H; try discriminate.
      injection Heqea as <- <-. injection Heqrv as <-. reflexivity.    
    (* eval_App_step: e1 → Clos_v *)
    - intros e1 e2 body v2' r na rho0 rho' f0 f2 f3 t0 t2 t3
             _ IH1 _ IH2 _ IH3.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tApp e1 e2) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tApp e1 e2) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate;
        injection Heqea as <- <-; subst.
      + specialize (IH1 _ _ _ H). injection IH1 as <- <- <-.
        specialize (IH2 _ _ _ H0). subst. exact (IH3 _ _ _ H1).
      + specialize (IH1 _ _ _ H). discriminate.
    (* eval_FixApp_step: e1 → ClosFix_v *)
    - intros e1 e2 body rho0 rho' rho'' idx na mfix v2' r
             f0 f2 f3 t0 t2 t3
             _ IH1 Hfb Hmre _ IH2 _ IH3.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tApp e1 e2) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tApp e1 e2) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      + (* App_step from 2nd *)
        injection Heqea as <- <-. subst.
        specialize (IH1 _ _ _ H). discriminate.
      + (* FixApp_step from 2nd *)
        rename H into He1_2. rename H0 into Hfb2.
        rename H2 into He2_2. rename H3 into Hbody2.
        injection Heqea as <- <-. subst.
        specialize (IH1 _ _ _ He1_2). injection IH1 as <- <- <-.
        rewrite Hfb in Hfb2. injection Hfb2 as <- <-.
        specialize (IH2 _ _ _ He2_2). subst. exact (IH3 _ _ _ Hbody2).
    (* eval_LetIn_step *)
    - intros na b t0 v1' r rho0 f0 f2 t2 t3 _ IH1 _ IH2.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tLetIn na b t0) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tLetIn na b t0) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      injection Heqea as <- <- <-. subst.
      specialize (IH1 _ _ _ H). subst. exact (IH2 _ _ _ H0).
    (* eval_Construct_step *)
    - intros ind c args vs dc rho0 fs ts Hdc _ IHmany.
      intros v_target f_t t_t Heval2.
      remember (EAst.tConstruct ind c args) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tConstruct ind c args) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      injection Heqea as <- <- <-. injection Heqrv as <-.
      specialize (IHmany _ _ _ H0). congruence.
    (* eval_Case_step *)
    - intros ind npars mch brs rho0 dc vs body c r f0 f2 t0 t2
             _ IH1 Hdc Hfind _ IH2.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tCase (ind, npars) mch brs) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tCase (ind, npars) mch brs) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      assert (ind0 = ind) by congruence.
      assert (mch0 = mch) by congruence.
      assert (brs0 = brs) by congruence.
      subst. clear Heqea.
      specialize (IH1 _ _ _ H).
      assert (vs0 = vs) by congruence. subst vs0.
      assert (c0 = c).
      { assert (Hde : dcon_of_con ind c = dcon_of_con ind c0) by congruence.
        unfold dcon_of_con in Hde. injection Hde as HN.
        now apply Nnat.Nat2N.inj. }
      subst c0. rewrite Hfind in H1. injection H1 as <-.
      exact (IH2 _ _ _ H2).
    (* eval_Proj_step *)
    - intros p c rho0 vs v f0 t0 _ IH Hnth.
      intros v_target f_t t_t Heval2.
      remember (EAst.tProj p c) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tProj p c) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      injection Heqea as <- <-. injection Heqrv as <-. subst.
      specialize (IH _ _ _ H). injection IH as <-.
      rewrite Hnth in H0. congruence.
    (* eval_Const_step *)
    - intros k body v decl rho0 f0 t0 Hdecl Hbody _ IH.
      intros v_target f_t t_t Heval2.
      remember (EAst.tConst k) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tConst k) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      injection Heqea as <-. injection Heqrv as <-. subst.
      assert (decl = decl0) by (unfold declared_constant in *; congruence).
      subst decl0. rewrite Hbody in H0. injection H0 as <-.
      exact (IH _ _ _ H1).
    - (* eval_Prim_step *)
      intros rho0 p v Htrans v_target f_t t_t Heval2.
      remember (EAst.tPrim p) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tPrim p) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      all: injection Heqea as <-; injection Heqrv as <-; subst.
      + congruence.
      + (* [eval_Prim_step] does not apply to arrays *)
        discriminate Htrans.
    - (* eval_PrimArray_step *)
      intros a rho0 d vs fs ts _ IHmany v_target f_t t_t Heval2.
      remember (EAst.tPrim (prim_array a)) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      remember (EAst.tPrim (prim_array a)) as ea in H.
      remember (Val v_target) as rv in H.
      destruct H; try discriminate.
      all: injection Heqea as Heqp.
      + (* [eval_Prim_step] does not apply to arrays *)
        subst p. discriminate H.
      + subst a0. injection Heqrv as <-.
        specialize (IHmany _ _ _ H). congruence.
    (* eval_many_nil *)
    - intros rho0 vs2 fs2 ts2 Hmany2.
      remember (@nil EAst.term) as es in Hmany2.
      destruct Hmany2; [reflexivity | discriminate].
    (* eval_many_cons *)
    - intros rho0 e0 es v vs f0 fs t0 ts _ IH_e _ IH_es.
      intros vs2 fs2 ts2 Hmany2.
      remember (e0 :: es) as ees in Hmany2.
      destruct Hmany2; [discriminate |].
      injection Heqees as <- <-. f_equal.
      + exact (IH_e _ _ _ H).
      + exact (IH_es _ _ _ Hmany2).
    (* eval_step *)
    - intros rho0 e0 r f0 t0 _ IH. destruct r; [exact IH | exact I].
  Qed.

  Lemma eval_val_exact_det rho e v1 v2 f1 t1 f2 t2 :
    eval_env_fuel rho e (Val v1) f1 t1 ->
    eval_env_fuel rho e (Val v2) f2 t2 ->
    v1 = v2 /\ f1 = f2 /\ t1 = t2.
  Proof.
    intros Heval1. revert v2 f2 t2.
    set (Pstep := fun (rho : env) (e : EAst.term) (r : result) (f : nat) (t : trace) =>
      match r with
      | Val v1 => forall v2 f2 t2,
          eval_env_step rho e (Val v2) f2 t2 ->
          v1 = v2 /\ f = f2 /\ t = t2
      | OOT => True
      end).
    set (Pmany := fun (rho : env) (es : list EAst.term) (vs : list value)
                      (fs : nat) (ts : trace) =>
      forall vs2 fs2 ts2,
        eval_fuel_many rho es vs2 fs2 ts2 ->
        vs = vs2 /\ fs = fs2 /\ ts = ts2).
    set (Pfuel := fun (rho : env) (e : EAst.term) (r : result) (f : nat) (t : trace) =>
      match r with
      | Val v1 => forall v2 f2 t2,
          eval_env_fuel rho e (Val v2) f2 t2 ->
          v1 = v2 /\ f = f2 /\ t = t2
      | OOT => True
      end).
    enough (Haux : Pfuel rho e (Val v1) f1 t1) by exact Haux.
    apply (eval_env_fuel_ind' Pstep Pmany Pfuel); try exact Heval1;
      unfold Pstep, Pmany, Pfuel; try solve [intros; exact I].
    - intros n rho0 v Hnth v2 f2 t2 Heval2.
      remember (EAst.tRel n) as ea in Heval2.
      remember (Val v2) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      injection Heqea as <-. subst.
      split; [congruence | split; reflexivity].
    - intros body rho0 na v2 f2 t2 Heval2.
      remember (EAst.tLambda na body) as ea in Heval2.
      remember (Val v2) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      injection Heqea as <- <-. subst.
      split; [reflexivity | split; reflexivity].
    - intros mfix idx rho0 v2 f2 t2 Heval2.
      remember (EAst.tFix mfix idx) as ea in Heval2.
      remember (Val v2) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      injection Heqea as <- <-. subst.
      split; [reflexivity | split; reflexivity].    
    - intros e1 e2 body v2' r na rho0 rho' f0 f2 t0 t2 f3 t3
             _ IH1 _ IH2 _ IH3.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tApp e1 e2) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      + injection Heqea as <- <-. subst.
        specialize (IH1 _ _ _ H). destruct IH1 as [Heq1 [-> ->]].
        injection Heq1 as <- <- <-.
        specialize (IH2 _ _ _ H0). destruct IH2 as [Heq2 [-> ->]].
        subst. specialize (IH3 _ _ _ H1). destruct IH3 as [-> [-> ->]].
        split; [reflexivity | split; reflexivity].
      + injection Heqea as <- <-. subst.
        specialize (IH1 _ _ _ H). destruct IH1 as [Heq1 _].
        discriminate.
    - intros e1 e2 body rho0 rho' rho'' idx na mfix v2' r
             f0 f2 t0 t2 f3 t3 _ IH1 Hfb Hmre _ IH2 _ IH3.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tApp e1 e2) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      + injection Heqea as <- <-. subst.
        specialize (IH1 _ _ _ H). destruct IH1 as [Heq1 _].
        discriminate.
      + injection Heqea as <- <-. subst.
        lazymatch goal with
        | [ He1_2 : eval_env_fuel _ _ (Val (ClosFix_v ?rho2 ?mfix2 ?idx2)) _ _,
            Hfb2 : fix_body ?mfix3 ?idx3 = Some (EAst.tLambda ?na2 ?body2),
            He2_2 : eval_env_fuel _ _ (Val ?v2_2) _ _,
            Hbody2 : eval_env_fuel _ ?body2 (Val ?v_target2) _ _ |- _ ] =>
          specialize (IH1 _ _ _ He1_2); destruct IH1 as [Heq1 [-> ->]];
          injection Heq1 as <- <- <-;
          rewrite Hfb in Hfb2; injection Hfb2 as <- <-;
          specialize (IH2 _ _ _ He2_2); destruct IH2 as [-> [-> ->]];
          specialize (IH3 _ _ _ Hbody2); destruct IH3 as [-> [-> ->]];
          split; [reflexivity | split; reflexivity]
        end.
    - intros na b t0 v1' r rho0 f0 t2 f2 t3 _ IH1 _ IH2.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tLetIn na b t0) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      injection Heqea as <- <- <-. subst.
      specialize (IH1 _ _ _ H). destruct IH1 as [Heq1 [-> ->]].
      subst. specialize (IH2 _ _ _ H0). destruct IH2 as [-> [-> ->]].
      split; [reflexivity | split; reflexivity].
    - intros ind c args vs rho0 dc fs ts Hdc _ IHmany.
      intros v_target f_t t_t Heval2.
      remember (EAst.tConstruct ind c args) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      injection Heqea as <- <- <-. injection Heqrv as <-.
      specialize (IHmany _ _ _ H0). destruct IHmany as [-> [-> ->]].
      split; [congruence | split; reflexivity].
    - intros ind npars mch brs rho0 dc vs body c r f0 f2 t0 t2
             _ IH1 Hdc Hfind _ IH2.
      destruct r as [v_r |]; [| exact I].
      intros v_target f_t t_t Heval2.
      remember (EAst.tCase (ind, npars) mch brs) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      assert (ind0 = ind) by congruence.
      assert (mch0 = mch) by congruence.
      assert (brs0 = brs) by congruence.
      subst. clear Heqea.
      specialize (IH1 _ _ _ H). destruct IH1 as [Heq1 [-> ->]].
      assert (vs0 = vs) by congruence. subst vs0.
      assert (c0 = c).
      { assert (Hde : dcon_of_con ind c = dcon_of_con ind c0) by congruence.
        unfold dcon_of_con in Hde. injection Hde as HN.
        now apply Nnat.Nat2N.inj. }
      subst c0. rewrite Hfind in H1. injection H1 as <-.
      specialize (IH2 _ _ _ H2). destruct IH2 as [-> [-> ->]].
      split; [reflexivity | split; reflexivity].
    - intros p c rho0 vs v f0 t0 _ IH Hnth.
      intros v_target f_t t_t Heval2.
      remember (EAst.tProj p c) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      injection Heqea as <- <-. subst.
      specialize (IH _ _ _ H). destruct IH as [Heq1 [-> ->]].
      injection Heq1 as <-.
      rewrite Hnth in H0. injection H0 as <-.
      split; [reflexivity | split; reflexivity].
    - intros k body v decl rho0 f0 t0 Hdecl Hbody _ IH.
      intros v_target f_t t_t Heval2.
      remember (EAst.tConst k) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      injection Heqea as <-. subst.
      assert (decl = decl0) by (unfold declared_constant in *; congruence).
      subst decl0. rewrite Hbody in H0. injection H0 as <-.
      specialize (IH _ _ _ H1). destruct IH as [-> [-> ->]].
      split; [reflexivity | split; reflexivity].
    - intros rho0 p v Htrans v_target f_t t_t Heval2.
      remember (EAst.tPrim p) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      all: injection Heqea as Heqp; subst.
      + split; [congruence | split; reflexivity].
      + (* [eval_Prim_step] does not apply to arrays *)
        discriminate Htrans.
    - intros a rho0 d vs fs ts _ IHmany.
      intros v_target f_t t_t Heval2.
      remember (EAst.tPrim (prim_array a)) as ea in Heval2.
      remember (Val v_target) as rv in Heval2.
      destruct Heval2; try discriminate;
        try match goal with
            | [ Hrv : Val _ = Val _ |- _ ] => injection Hrv as <-; subst
            end.
      all: injection Heqea as Heqp.
      + (* [eval_Prim_step] does not apply to arrays *)
        subst p. discriminate H.
      + subst a0. specialize (IHmany _ _ _ H). destruct IHmany as [Heq [-> ->]].
        injection Heq as <- <-. split; [reflexivity | split; reflexivity].
    - intros rho0 vs2 fs2 ts2 Hmany2.
      remember (@nil EAst.term) as es in Hmany2.
      destruct Hmany2; [split; [reflexivity | split; reflexivity] | discriminate].
    - intros rho0 e0 es v vs f0 fs t0 ts _ IH_e _ IH_es.
      intros vs2 fs2 ts2 Hmany2.
      remember (e0 :: es) as ees in Hmany2.
      destruct Hmany2; [discriminate |].
      injection Heqees as <- <-.
      specialize (IH_e _ _ _ H). destruct IH_e as [-> [-> ->]].
      specialize (IH_es _ _ _ Hmany2). destruct IH_es as [-> [-> ->]].
      split; [reflexivity | split; reflexivity].
    - intros rho0 e0 r f0 t0 _ IH.
      destruct r as [v_r |]; [| exact I].
      intros v2 f2 t2 Heval2.
      remember e0 as ea in Heval2.
      remember (Val v2) as rv in Heval2.
      destruct Heval2; try discriminate. subst.
      specialize (IH _ _ _ H). destruct IH as [-> [-> ->]].
      split; [reflexivity | split; reflexivity].
  Qed.


  Lemma eval_many_det rho es vs1 vs2 fs1 ts1 fs2 ts2 :
    eval_fuel_many rho es vs1 fs1 ts1 ->
    eval_fuel_many rho es vs2 fs2 ts2 ->
    vs1 = vs2.
  Proof.
    intros H1 H2. revert vs2 fs2 ts2 H2. induction H1; intros.
    - remember (@nil EAst.term) as es in H2.
      destruct H2; [reflexivity | discriminate].
    - remember (e :: es) as ees in H2. destruct H2; [discriminate |].
      injection Heqees as <- <-. f_equal.
      + eapply eval_val_det; eassumption.
      + exact (IHeval_fuel_many _ _ _ H2).
  Qed.

  Lemma eval_many_exact_det rho es vs1 vs2 fs1 ts1 fs2 ts2 :
    eval_fuel_many rho es vs1 fs1 ts1 ->
    eval_fuel_many rho es vs2 fs2 ts2 ->
    vs1 = vs2 /\ fs1 = fs2 /\ ts1 = ts2.
  Proof.
    intros H1 H2. revert vs2 fs2 ts2 H2.
    induction H1; intros vs2 fs2 ts2 H2.
    - remember (@nil EAst.term) as es in H2.
      destruct H2; [repeat split; reflexivity | discriminate].
    - remember (e :: es) as ees in H2. destruct H2; [discriminate |].
      injection Heqees as <- <-.
      match goal with
      | [ Hval1 : eval_env_fuel _ _ (Val _) _ _,
          Hval2 : eval_env_fuel _ _ (Val _) _ _ |- _ ] =>
          pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ Hval1 Hval2)
            as [-> [-> ->]]
      end.
      specialize (IHeval_fuel_many _ _ _ H2) as [-> [-> ->]].
      repeat split; reflexivity.
  Qed.

  Lemma eval_many_app_inv rho args_done e args_rest vs fs ts :
    eval_fuel_many rho (args_done ++ e :: args_rest) vs fs ts ->
    exists vs_done v vs_rest fs1 f fs2 ts1 t ts2,
      vs = vs_done ++ v :: vs_rest /\
      eval_fuel_many rho args_done vs_done fs1 ts1 /\
      eval_env_fuel rho e (Val v) f t /\
      eval_fuel_many rho args_rest vs_rest fs2 ts2 /\
      fs = (fs1 <+> f <+> fs2) /\
      ts = (ts1 <+> t <+> ts2).
  Proof.
    revert vs fs ts.
    induction args_done as [| a args_done IH]; intros vs fs ts Hmany.
    - simpl in Hmany.
      inversion Hmany; subst.
      exists [], v, vs0, <0>, f, fs0, <0>, t, ts0.
      split; [reflexivity |].
      split.
      + constructor.
      + split.
        * exact H2.
        * split.
          -- exact H6.
          -- split.
             ++ rewrite plus_zero. reflexivity.
             ++ rewrite plus_zero. reflexivity.
    - simpl in Hmany.
      inversion Hmany; subst.
      specialize (IH _ _ _ H6) as
        (vs_done & v_mid & vs_rest & fs1 & f' & fs2 & ts1 & t' & ts2 &
         Hvs & Hdone & Heval & Hrest & Hfs & Hts).
      exists (v :: vs_done), v_mid, vs_rest, (f <+> fs1), f', fs2,
             (t <+> ts1), t', ts2.
      repeat split.
      + simpl. now rewrite Hvs.
      + constructor; assumption.
      + exact Heval.
      + exact Hrest.
      + rewrite Hfs. repeat rewrite plus_assoc. reflexivity.
      + rewrite Hts. repeat rewrite plus_assoc. reflexivity.
  Qed.

  (** All global constant bodies terminate. *)
  Definition globals_terminate :=
    forall k decl body,
      declared_constant Σ k decl ->
      decl.(EAst.cst_body) = Some body ->
      exists src_v f t,
        eval_env_fuel [] body (Val src_v) f t.

  Definition diverge (rho : env) (e : EAst.term) : Prop :=
    forall f, exists t, eval_env_fuel rho e OOT f t.

  Definition not_stuck (rho : env) (e : EAst.term) : Prop :=
    (exists src_v f t, eval_env_fuel rho e (Val src_v) f t) \/ diverge rho e.

  Lemma diverge_not_stuck rho e :
    diverge rho e -> not_stuck rho e.
  Proof.
    right. assumption.
  Qed.

  (** Successful whole-application evaluations project to successful prefix
      evaluations on the function and argument subterms. *)
  Lemma src_eval_app_val_fun rho e1 e2 v_app f t :
    eval_env_fuel rho (EAst.tApp e1 e2) (Val v_app) f t ->
    exists v1 f1 t1,
      eval_env_fuel rho e1 (Val v1) f1 t1.
  Proof.
    intros Happ.
    inversion Happ; subst; try discriminate.
    remember (EAst.tApp e1 e2) as e_app in H.
    remember (Val v_app) as r_app in H.
    inversion H; subst; try discriminate.
    - match goal with
      | [ Heq : EAst.tApp _ _ = EAst.tApp _ _ |- _ ] =>
          injection Heq as <- <-; subst
      end.
      eexists _, _, _. exact H0.
    - match goal with
      | [ Heq : EAst.tApp _ _ = EAst.tApp _ _ |- _ ] =>
          injection Heq as <- <-; subst
      end.
      eexists _, _, _. exact H0.
  Qed.

  Lemma src_eval_app_val_arg rho e1 e2 v_app f t :
    eval_env_fuel rho (EAst.tApp e1 e2) (Val v_app) f t ->
    exists v2 f2 t2,
      eval_env_fuel rho e2 (Val v2) f2 t2.
  Proof.
    intros Happ.
    inversion Happ; subst; try discriminate.
    remember (EAst.tApp e1 e2) as e_app in H.
    remember (Val v_app) as r_app in H.
    inversion H; subst; try discriminate.
    - injection H4 as <- <-. subst.
      eexists _, _, _. exact H1.
    - injection H6 as <- <-. subst.
      eexists _, _, _. exact H3.
  Qed.

  (** If both prefixes of an application evaluate successfully, then successful
      or divergent whole-app behavior projects to the closure body. *)
  Lemma src_eval_app_val_body rho e1 e2 rho' na body v2 v_app
        f1 t1 f2 t2 f t :
    eval_env_fuel rho e1 (Val (Clos_v rho' na body)) f1 t1 ->
    eval_env_fuel rho e2 (Val v2) f2 t2 ->
    eval_env_fuel rho (EAst.tApp e1 e2) (Val v_app) f t ->
    exists f3 t3,
      eval_env_fuel (v2 :: rho') body (Val v_app) f3 t3.
  Proof.
    intros He1 He2 Happ.
    inversion Happ; subst; try discriminate.
    remember (EAst.tApp e1 e2) as e_app in H.
    remember (Val v_app) as r_app in H.
    inversion H; subst; try discriminate.
    - match goal with
      | [ Heq : EAst.tApp _ _ = EAst.tApp _ _ |- _ ] =>
          injection Heq as <- <-; subst
      end.
      pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ He1 H0)
        as [Heq1 [-> ->]].
      injection Heq1 as <- <- <-.
      pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ He2 H1)
        as [-> [-> ->]].
      match goal with
      | [ Hbody : eval_env_fuel (_ :: _) _ (Val _) ?fb ?tb |- _ ] =>
          exists fb, tb; exact Hbody
      end.
    - match goal with
      | [ Heq : EAst.tApp _ _ = EAst.tApp _ _ |- _ ] =>
          injection Heq as <- <-; subst
      end.
      pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ He1 H0)
        as [Heq1 _].
      discriminate.
  Qed.

  Lemma src_eval_fixapp_val_body rho e1 e2 rho' idx na mfix body v2 v_app
        f1 t1 f2 t2 f t :
    eval_env_fuel rho e1 (Val (ClosFix_v rho' mfix idx)) f1 t1 ->
    fix_body mfix idx = Some (EAst.tLambda na body) ->
    eval_env_fuel rho e2 (Val v2) f2 t2 ->
    eval_env_fuel rho (EAst.tApp e1 e2) (Val v_app) f t ->
    exists f3 t3,
      eval_env_fuel (v2 :: make_rec_env mfix rho') body (Val v_app) f3 t3.
  Proof.
    intros He1 Hfix He2 Happ.
    rename Hfix into Hfix_saved.
    inversion Happ; subst; try discriminate.
    remember (EAst.tApp e1 e2) as e_app in H.
    remember (Val v_app) as r_app in H.
    inversion H; subst; try discriminate.
    - match goal with
      | [ Heq : EAst.tApp _ _ = EAst.tApp _ _ |- _ ] =>
          injection Heq as <- <-; subst
      end.
      pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ He1 H0)
        as [Heq1 _].
      discriminate.
    - match goal with
      | [ Heq : EAst.tApp _ _ = EAst.tApp _ _ |- _ ] =>
          injection Heq as <- <-; subst
      end.
      lazymatch goal with
      | [ He1_2 : eval_env_fuel _ _ (Val (ClosFix_v _ _ _)) _ _,
          Hfix2 : fix_body _ _ = Some (EAst.tLambda _ _),
          He2_2 : eval_env_fuel _ _ (Val _) _ _,
          Hbody : eval_env_fuel (_ :: make_rec_env _ _) _ (Val _) ?fb ?tb |- _ ] =>
          pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ He1 He1_2)
            as [Heq1 [-> ->]];
          injection Heq1 as Hrho Hmfix Hidx;
          rewrite <- Hidx in Hfix2;
          rewrite <- Hmfix in Hfix2;
          rewrite <- Hrho in Hbody;
          rewrite <- Hmfix in Hbody;
          rewrite Hfix_saved in Hfix2; injection Hfix2 as <- <-;
          pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ He2 He2_2)
            as [-> [-> ->]];
          exists fb, tb; exact Hbody
      end.
  Qed.

  (** Successful case/projection evaluations project to successful evaluation of
      their scrutinized subterm, and of the chosen branch body for cases. *)
  Lemma src_eval_case_val_scrut rho ind npars mch brs v_case f tr :
    eval_env_fuel rho (EAst.tCase (ind, npars) mch brs) (Val v_case) f tr ->
    exists dc vs f1 t1,
      eval_env_fuel rho mch (Val (Con_v dc vs)) f1 t1.
  Proof.
    intros Hcase.
    inversion Hcase; subst; try discriminate.
    remember (EAst.tCase (ind, npars) mch brs) as e_case in H.
    remember (Val v_case) as r_case in H.
    inversion H; subst; try discriminate.
    lazymatch goal with
    | [ Heq : EAst.tCase _ _ _ = EAst.tCase _ _ _ |- _ ] =>
        injection Heq as <- <- <-; subst
    end.
    lazymatch goal with
    | [ Hmch : eval_env_fuel rho _ (Val (Con_v ?dc ?vs)) ?f1 ?t1 |- _ ] =>
        exists dc, vs, f1, t1; exact Hmch
    end.
  Qed.

  Lemma src_eval_case_val_body rho ind npars mch brs dc vs body c v_case
        f1 t1 f tr :
    eval_env_fuel rho mch (Val (Con_v dc vs)) f1 t1 ->
    dc = dcon_of_con ind c ->
    find_branch ind c (List.length vs) brs = Some body ->
    eval_env_fuel rho (EAst.tCase (ind, npars) mch brs) (Val v_case) f tr ->
    exists f2 t2,
      eval_env_fuel ((List.rev vs) ++ rho) body (Val v_case) f2 t2.
  Proof.
    intros Hmch Hdc Hfind Hcase.
    inversion Hcase; subst; try discriminate.
    remember (EAst.tCase (ind, npars) mch brs) as e_case in H.
    remember (Val v_case) as r_case in H.
    inversion H; subst; try discriminate.
    lazymatch goal with
    | [ Heq : EAst.tCase _ _ _ = EAst.tCase _ _ _ |- _ ] =>
        injection Heq as <- <- <-; subst
    end.
    lazymatch goal with
    | [ Hmch2 : eval_env_fuel rho _ (Val (Con_v _ _)) _ _,
        Hfind2 : find_branch _ _ _ _ = Some _,
        Hbody : eval_env_fuel ((List.rev _) ++ rho) _ (Val _) ?f2 ?t2 |- _ ] =>
        pose proof (eval_val_exact_det _ _ _ _ _ _ _ _ Hmch Hmch2)
          as [Heq_con [-> ->]];
        inversion Heq_con; subst;
        apply Nnat.Nat2N.inj in H4; subst c0;
        rewrite Hfind in Hfind2; injection Hfind2 as <-;
        exists f2, t2; exact Hbody
    end.
  Qed.

  Lemma src_eval_proj_val_scrut rho p c v f tr :
    eval_env_fuel rho (EAst.tProj p c) (Val v) f tr ->
    exists vs f1 t1,
      eval_env_fuel rho c
        (Val (Con_v (dcon_of_con p.(proj_ind) 0) vs)) f1 t1.
  Proof.
    intros Hproj.
    inversion Hproj; subst; try discriminate.
    remember (EAst.tProj p c) as e_proj in H.
    remember (Val v) as r_proj in H.
    inversion H; subst; try discriminate.
    lazymatch goal with
    | [ Heq : EAst.tProj _ _ = EAst.tProj _ _ |- _ ] =>
        injection Heq as <- <-; subst
    end.
    lazymatch goal with
      | [ Hc : eval_env_fuel rho _ (Val (Con_v _ ?vs)) ?f1 ?t1 |- _ ] =>
          exists vs, f1, t1; exact Hc
      end.
  Qed.

  Lemma src_eval_construct_val_arg rho ind c args_done e args_rest v_con f t :
    eval_env_fuel rho (EAst.tConstruct ind c (args_done ++ e :: args_rest))
                  (Val v_con) f t ->
    exists v f_e t_e, eval_env_fuel rho e (Val v) f_e t_e.
  Proof.
    intros Hcon.
    remember (EAst.tConstruct ind c (args_done ++ e :: args_rest)) as e_con in Hcon.
    remember (Val v_con) as r_con in Hcon.
    destruct Hcon; try discriminate. subst.
    remember (EAst.tConstruct ind c (args_done ++ e :: args_rest)) as e_con in H.
    remember (Val v_con) as r_con in H.
    destruct H; try discriminate.
    lazymatch goal with
    | [ Heq : EAst.tConstruct _ _ _ = EAst.tConstruct _ _ _ |- _ ] =>
        inversion Heq; subst; clear Heq
    end.
    edestruct eval_many_app_inv as
      (vs_done & v & vs_rest & fs1 & f_e & fs2 & ts1 & t_e & ts2 &
       _ & _ & Heval_e & _ & _ & _).
    { exact H0. }
    exists v, f_e, t_e. exact Heval_e.
  Qed.

End FUEL_SEM.
