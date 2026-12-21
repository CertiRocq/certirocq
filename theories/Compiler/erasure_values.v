(** * The value of the erased program has the shape of the value of the Rocq program *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import List ProofIrrelevance.
From Equations Require Import Equations.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Universes Transform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram.
From MetaRocq.Erasure Require EGlobalEnv EEnvMap EWcbvEval Extract EArities ErasureProperties
  ErasureFunction.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICFirstorder PCUICWeakeningEnvTyp
  PCUICExpandLets PCUICExpandLetsCorrectness PCUICProgram.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC.
From MetaRocq.Template Require WcbvEval.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.ErasurePlugin Require ETransform ErasureCorrectness.
From MetaRocq.Erasure.Optimizations Require ELboxOpts EOptimizationsShape.
From MetaRocq.ErasurePlugin.transforms Require Optimizations.
From MetaRocq.Erasure Require EReorderCstrs.
From CertiRocq.Compiler Require Import eta_expand_env.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness
  erasure_inductives template_reorder.

Import ListNotations.
Import Transform.

(** ** The λ□ optimisations

    All the λ□ optimisations of MetaRocq keep the shape of values, so that the results on the
    shape of values ([erased_value]) hold with any of them. The common subexpression
    elimination keeps the value of the program ([cse_transformation] observes [v' = v]). The
    specialization of instances relates the values by [ESpecRel.Gv] steps, which keep their
    heads and constructors (see [betared_step]). The λ□ simplifications and the lifting of
    constants change the values that are not first-order (for instance [lift_constants]
    replaces subterms of closures by constants), but give values of the same shapes
    ([EOptimizationsShape.vshape], see [vshape_step]).

    The inlining of the recursors ([recursor_inlining.v]) also keeps the shape of values, as any
    inlining of constants (see [inline_unboxed_step]). *)

(** ** Following values through passes *)

(* Whenever the input program of [o] satisfies [P] with its value, the output program
   evaluates to a value that satisfies [Q] *)
Definition sim {env env' term term' value value' : Type} {eval eval'}
  (o : Transform.t env env' term term' value value' eval eval')
  (P : Transform.program env term -> value -> Prop)
  (Q : Transform.program env' term' -> value' -> Prop) : Prop :=
  forall p (pr : pre o p) v, eval p v -> P p v ->
    exists v', eval' (transform o p pr) v' /\ Q (transform o p pr) v'.

Lemma sim_compose {env env' env'' term term' term'' value value' value'' : Type}
  {eval eval' eval''}
  (o : Transform.t env env' term term' value value' eval eval')
  (o' : Transform.t env' env'' term' term'' value' value'' eval' eval'') hpp P Q R :
  sim o P Q -> sim o' Q R -> sim (compose o o' hpp) P R.
Proof.
  intros h h' p pr v ev hP.
  destruct (h p pr v ev hP) as (v1 & ev1 & hQ).
  destruct (h' _ (hpp _ (correctness o p pr)) v1 ev1 hQ) as (v2 & ev2 & hR).
  exists v2. split; [exact ev2|exact hR].
Qed.

(* A pass whose relation implies [Q] *)
Lemma sim_obseq {env env' term term' value value' : Type} {eval eval'}
  (o : Transform.t env env' term term' value value' eval eval') P Q :
  (forall p pr v v', eval p v -> P p v -> eval' (transform o p pr) v' ->
     obseq o p pr (transform o p pr) v v' -> Q (transform o p pr) v') ->
  sim o P Q.
Proof.
  intros h p pr v ev hP.
  destruct (preservation o p v pr ev) as (v' & ev' & obs).
  exists v'. split; [exact ev'|exact (h p pr v v' ev hP ev' obs)].
Qed.

(** ** Values of the Rocq program *)

Section Template.
  Context (Σ : Ast.Env.global_env).

  (* The numbers of arguments of the constructors of [ind], not counting the parameters *)
  Definition ind_arities (ind : inductive) : list nat :=
    match Ast.Env.lookup_env Σ (inductive_mind ind) with
    | Some (Ast.Env.InductiveDecl mdecl) =>
      match nth_error (Ast.Env.ind_bodies mdecl) (inductive_ind ind) with
      | Some idecl => map Ast.Env.cstr_arity (Ast.Env.ind_ctors idecl)
      | None => []
      end
    | _ => []
    end.

  (* [ind] has [npars] parameters, it is not coinductive, and its sort is not [Prop] or
     [SProp] *)
  Definition data_inductive (ind : inductive) (npars : nat) : Prop :=
    exists mdecl idecl,
      Ast.Env.lookup_env Σ (inductive_mind ind) = Some (Ast.Env.InductiveDecl mdecl) /\
      nth_error (Ast.Env.ind_bodies mdecl) (inductive_ind ind) = Some idecl /\
      Ast.Env.ind_finite mdecl <> CoFinite /\
      Universe.is_propositional (Ast.Env.ind_univ idecl) = false /\
      Ast.Env.ind_npars mdecl = npars.

  (* A constructor of such a type, applied to its parameters and to all its arguments *)
  Definition data_value (v : Ast.term) : Prop :=
    exists ind c u params args,
      v = Ast.mkApps (Ast.tConstruct ind c u) (params ++ args) /\
      data_inductive ind #|params| /\
      nth_error (ind_arities ind) c = Some #|args|.

End Template.

(* A primitive integer, float or string *)
Definition template_prim (t : Ast.term) : option primitive_value :=
  match t with
  | Ast.tInt i => Some (existT _ AstCommon.primInt i)
  | Ast.tFloat f => Some (existT _ AstCommon.primFloat f)
  | Ast.tString s => Some (existT _ AstCommon.primString s)
  | _ => None
  end.

(** ** The relation between the Rocq value and the value of a pass *)

Section Rel.
  Context (Σ : Ast.Env.global_env).
  (* How a pass represents a constructor of [ind] applied to the parameters [params] and to
     arguments represented by [ts] *)
  Context (form : inductive -> nat -> list Ast.term -> list EAst.term -> EAst.term -> Prop).
  (* The values of the pass that represent the other values *)
  Context (other : EAst.term -> Prop).

  Inductive vrel : Ast.term -> EAst.term -> Prop :=
  | vrel_data ind c u params args ts t :
      data_inductive Σ ind #|params| ->
      nth_error (ind_arities Σ ind) c = Some #|args| ->
      Forall2 vrel args ts ->
      form ind c params ts t ->
      vrel (Ast.mkApps (Ast.tConstruct ind c u) (params ++ args)) t
  | vrel_prim v p :
      template_prim v = Some p ->
      vrel v (EAst.tPrim (prim_val_of_primitive_value p))
  | vrel_other v t :
      ~ data_value Σ v ->
      template_prim v = None ->
      other t ->
      vrel v t
  (* A primitive array: its default value and its elements are related *)
  | vrel_array u vs def ty def' vs' :
      vrel def def' ->
      Forall2 vrel vs vs' ->
      vrel (Ast.tArray u vs def ty)
        (EAst.tPrim (EPrimitive.prim_array
           {| EPrimitive.array_default := def'; EPrimitive.array_value := vs' |})).

  (* Induction with the property for the arguments of constructors *)
  Lemma vrel_ind' (P : Ast.term -> EAst.term -> Prop) :
    (forall ind c u params args ts t,
       data_inductive Σ ind #|params| ->
       nth_error (ind_arities Σ ind) c = Some #|args| ->
       Forall2 vrel args ts -> Forall2 P args ts ->
       form ind c params ts t ->
       P (Ast.mkApps (Ast.tConstruct ind c u) (params ++ args)) t) ->
    (forall v p, template_prim v = Some p ->
       P v (EAst.tPrim (prim_val_of_primitive_value p))) ->
    (forall v t, ~ data_value Σ v -> template_prim v = None -> other t -> P v t) ->
    (forall u vs def ty def' vs',
       vrel def def' -> P def def' -> Forall2 vrel vs vs' -> Forall2 P vs vs' ->
       P (Ast.tArray u vs def ty)
         (EAst.tPrim (EPrimitive.prim_array
            {| EPrimitive.array_default := def'; EPrimitive.array_value := vs' |}))) ->
    forall v t, vrel v t -> P v t.
  Proof.
    intros hdata hprim hother harr. fix IH 3.
    intros v t [ind c u params args ts t' hd ha hargs hf | v' p hp | v' t' hnd hnp ho
               | u vs def ty def' vs' hdef hvs].
    - apply (hdata ind c u params args ts t' hd ha hargs); [|exact hf].
      clear -IH hargs. induction hargs as [|a t0 args ts h0 _ IHargs]; constructor; auto.
    - now apply hprim.
    - now apply hother.
    - apply (harr u vs def ty def' vs' hdef (IH _ _ hdef) hvs).
      clear -IH hvs. induction hvs as [|a t0 vs ts h0 _ IHvs]; constructor; auto.
  Qed.
End Rel.

(* A step of a pass keeps the relation when it takes the representations of constructors and
   of the other values to their next representations, and keeps the primitive values *)
Lemma vrel_step Σ form form' other other' (S : EAst.term -> EAst.term -> Prop) :
  (forall ind c params ts t t',
     data_inductive Σ ind #|params| ->
     nth_error (ind_arities Σ ind) c = Some #|ts| ->
     form ind c params ts t -> S t t' ->
     exists ts', form' ind c params ts' t' /\ Forall2 S ts ts') ->
  (forall p t', S (EAst.tPrim (prim_val_of_primitive_value p)) t' ->
     t' = EAst.tPrim (prim_val_of_primitive_value p)) ->
  (forall t t', other t -> S t t' -> other' t') ->
  (forall d vs t', S (EAst.tPrim (EPrimitive.prim_array
                     {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) t' ->
     exists d' vs', t' = EAst.tPrim (EPrimitive.prim_array
                     {| EPrimitive.array_default := d'; EPrimitive.array_value := vs' |}) /\
       S d d' /\ Forall2 S vs vs') ->
  forall v t, vrel Σ form other v t -> forall t', S t t' -> vrel Σ form' other' v t'.
Proof.
  intros hdata hprim hother harr.
  apply (vrel_ind' Σ form other (fun v t => forall t', S t t' -> vrel Σ form' other' v t')).
  - intros ind c u params args ts t hd ha hargs IH hf t' hs.
    have hlen := Forall2_length hargs.
    destruct (hdata ind c params ts t t' hd ltac:(now rewrite -hlen) hf hs) as (ts' & hf' & hts).
    apply vrel_data with ts'; try assumption.
    clear -IH hts. induction IH as [|a t0 args ts h0 _ IHargs] in ts', hts |- *;
      inversion hts; subst; constructor; auto.
  - intros v p hp t' hs. rewrite (hprim p t' hs). now apply vrel_prim.
  - intros v t hnd hnp ho t' hs. apply vrel_other; try assumption. exact (hother t t' ho hs).
  - intros u vs def ty def' vs' _ IHd _ IHvs t' hs.
    destruct (harr def' vs' t' hs) as (d'' & vs'' & -> & hd & hvs).
    apply vrel_array; [now apply IHd|].
    clear -IHvs hvs. induction IHvs in vs'', hvs |- *; inversion hvs; subst; constructor; auto.
Qed.

(* A step that is a function *)
Lemma vrel_step_fun Σ form form' ok ok' (f : EAst.term -> EAst.term) :
  (forall ind c params ts t,
     data_inductive Σ ind #|params| ->
     nth_error (ind_arities Σ ind) c = Some #|ts| ->
     form ind c params ts t -> form' ind c params (map f ts) (f t)) ->
  (forall p, f (EAst.tPrim (prim_val_of_primitive_value p)) =
             EAst.tPrim (prim_val_of_primitive_value p)) ->
  (forall t, ok t -> ok' (f t)) ->
  (forall d vs, f (EAst.tPrim (EPrimitive.prim_array
                  {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) =
     EAst.tPrim (EPrimitive.prim_array
       {| EPrimitive.array_default := f d; EPrimitive.array_value := map f vs |})) ->
  forall v t, vrel Σ form ok v t -> vrel Σ form' ok' v (f t).
Proof.
  intros hdata hprim hother harr v t h.
  apply (vrel_step Σ form form' ok ok' (fun t t' => t' = f t)) with t;
    [| | | |exact h|reflexivity].
  - intros ind c params ts t0 t' hd ha hf ->. exists (map f ts). split; [now apply hdata|].
    clear. induction ts; constructor; auto.
  - intros p t' ->. apply hprim.
  - intros t0 t' ho ->. now apply hother.
  - intros d vs t' ->. rewrite harr. do 2 eexists. split; [reflexivity|].
    split; [reflexivity|]. clear. induction vs; constructor; auto.
Qed.

(** ** The representations of the passes *)

Section Stages.
  Context (Σ0 : Ast.Env.global_env).

  (* The constructor [c] of [ind] in the erased environment [Σe]: its type has [npars]
     parameters, it is not coinductive, and it has the constructors of [Σ0] *)
  Definition ector_ok (Σe : EAst.global_declarations) ind c npars : Prop :=
    exists mdecl idecl cdecl,
      EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) /\
      EAst.ind_npars mdecl = npars /\
      EAst.ind_finite mdecl <> CoFinite /\
      map EAst.cstr_nargs (EAst.ind_ctors idecl) = ind_arities Σ0 ind.

  (* Constructors applied to their parameters and arguments: from erasure to the removal of
     the parameters *)
  Definition form_pars Σe ind c (params : list Ast.term) ts t :=
    ector_ok Σe ind c #|params| /\
    exists pars, #|pars| = #|params| /\ t = EAst.mkApps (EAst.tConstruct ind c []) (pars ++ ts).

  (* Without the parameters *)
  Definition form_app Σe ind c (params : list Ast.term) ts t :=
    ector_ok Σe ind c 0 /\ t = EAst.mkApps (EAst.tConstruct ind c []) ts.

  (* As blocks *)
  Definition form_block Σe ind c (params : list Ast.term) ts t :=
    ector_ok Σe ind c 0 /\ t = EAst.tConstruct ind c ts.

  (* Unboxed when the type has a single constructor with a single argument *)
  Definition form_unboxed ind c (params : list Ast.term) ts t :=
    (ind_arities Σ0 ind = [1] /\ ts = [t]) \/
    (ind_arities Σ0 ind <> [1] /\ t = EAst.tConstruct ind c ts).
End Stages.

(* The other values right after erasure: boxes, functions, coinductive values and constructors
   applied to fewer arguments than they take *)
Inductive other_erased (Σe : EAst.global_declarations) : EAst.term -> Prop :=
| oe_box : other_erased Σe EAst.tBox
| oe_lambda na b : other_erased Σe (EAst.tLambda na b)
| oe_fix mfix idx args : other_erased Σe (EAst.mkApps (EAst.tFix mfix idx) args)
| oe_cofix mfix idx args : other_erased Σe (EAst.mkApps (EAst.tCoFix mfix idx) args)
| oe_ctor ind c args :
    EGlobalEnv.is_coind Σe (inductive_mind ind) \/
    (forall p a, EGlobalEnv.lookup_constructor_pars_args Σe ind c = Some (p, a) ->
       #|args| < p + a) ->
    other_erased Σe (EAst.mkApps (EAst.tConstruct ind c []) args).

(* A term whose head satisfies [ok] *)
Definition headed (ok : EAst.term -> Prop) (t : EAst.term) : Prop :=
  exists h args, t = EAst.mkApps h args /\ ok h.

(* The heads of the other values from eta-expansion until coinductive values become lazy *)
Definition head_coind (Σe : EAst.global_declarations) (h : EAst.term) : Prop :=
  match h with
  | EAst.tBox | EAst.tLambda _ _ | EAst.tFix _ _ | EAst.tCoFix _ _ => True
  | EAst.tConstruct ind _ _ => EGlobalEnv.is_coind Σe (inductive_mind ind)
  | _ => False
  end.

(* Then until lazy values become functions *)
Definition head_lazy (h : EAst.term) : Prop :=
  match h with
  | EAst.tBox | EAst.tLambda _ _ | EAst.tFix _ _ | EAst.tLazy _ => True
  | _ => False
  end.

(* Then until boxes become functions *)
Definition head_box (h : EAst.term) : Prop :=
  match h with
  | EAst.tBox | EAst.tLambda _ _ | EAst.tFix _ _ => True
  | _ => False
  end.

(* At the end *)
Definition head_fun (h : EAst.term) : Prop :=
  match h with
  | EAst.tLambda _ _ | EAst.tFix _ _ => True
  | _ => False
  end.

(* The heads of [headed] terms are not applications *)
Lemma head_coind_napp Σe h : head_coind Σe h -> ~~ EAst.isApp h.
Proof. destruct h => //. Qed.

Lemma head_lazy_napp h : head_lazy h -> ~~ EAst.isApp h.
Proof. destruct h => //. Qed.

Lemma head_box_napp h : head_box h -> ~~ EAst.isApp h.
Proof. destruct h => //. Qed.

(* A step that is a function commuting with applications on the heads of the other values *)
Lemma headed_fun ok ok' (f : EAst.term -> EAst.term) :
  (forall h args, ok h -> f (EAst.mkApps h args) = EAst.mkApps (f h) (map f args)) ->
  (forall h, ok h -> ok' (f h)) ->
  forall t, headed ok t -> headed ok' (f t).
Proof.
  intros hmk hok t (h & args & -> & hh).
  exists (f h), (map f args). split; [now apply hmk|now apply hok].
Qed.

(** ** The inductive types after the translation to PCUIC and after erasure *)

Module PE := PCUICAst.PCUICEnvironment.

(* [mP] has the parameters, the finiteness, the sorts and the constructor arities of [m0] *)
Definition pcuic_mib_ok (m0 : Ast.Env.mutual_inductive_body) (mP : PE.mutual_inductive_body) :=
  PE.ind_npars mP = Ast.Env.ind_npars m0 /\
  PE.ind_finite mP = Ast.Env.ind_finite m0 /\
  Forall2 (fun bP b0 =>
      PE.ind_univ bP = Ast.Env.ind_univ b0 /\
      map PE.cstr_arity (PE.ind_ctors bP) = map Ast.Env.cstr_arity (Ast.Env.ind_ctors b0))
    (PE.ind_bodies mP) (Ast.Env.ind_bodies m0).

(* The inductive types of [ΣP] are declared in [Σ0] *)
Definition pcuic_env_ok (Σ0 : Ast.Env.global_env) (ΣP : PE.global_env) : Prop :=
  forall kn mP, PE.lookup_env ΣP kn = Some (PE.InductiveDecl mP) ->
    exists m0, Ast.Env.lookup_env Σ0 kn = Some (Ast.Env.InductiveDecl m0) /\ pcuic_mib_ok m0 mP.

Lemma pcuic_env_ok_trans Σ0 :
  pcuic_env_ok Σ0 (PCUICProgram.trans_env_env (TemplateToPCUIC.trans_global_env Σ0)).
Proof.
  intros kn mP. have := ErasureFirstorder.trans_global_env_lookup Σ0 kn.
  destruct (Ast.Env.lookup_env Σ0 kn) as [[cb|m0]|].
  - intros [Σ' ->]. discriminate.
  - intros [Σ' ->] [= <-]. exists m0. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. cbn.
    induction (Ast.Env.ind_bodies m0) as [|b bs IH]; constructor; [|exact IH].
    split; [reflexivity|]. cbn. rewrite map_map. reflexivity.
  - intros ->. discriminate.
Qed.

Lemma Forall2_mapi_rec {A B C} (P : B -> C -> Prop) (f : nat -> A -> B) (Q : A -> C -> Prop) l l' n :
  (forall i a c, Q a c -> P (f i a) c) -> Forall2 Q l l' -> Forall2 P (mapi_rec f l n) l'.
Proof.
  intros hf h. induction h in n |- *; constructor; auto.
Qed.

Lemma pcuic_env_ok_expand_lets Σ0 ΣP :
  pcuic_env_ok Σ0 ΣP -> pcuic_env_ok Σ0 (PCUICExpandLets.trans_global_env ΣP).
Proof.
  intros h kn mP. rewrite PCUICExpandLetsCorrectness.trans_lookup.
  destruct (PE.lookup_env ΣP kn) as [[cb|m]|] eqn:hl; cbn; try discriminate.
  intros [= <-]. destruct (h kn m hl) as (m0 & hl0 & hnp & hfin & hb).
  exists m0. split; [exact hl0|]. split; [exact hnp|]. split; [exact hfin|]. cbn.
  apply Forall2_mapi_rec with (Q := fun bP b0 =>
      PE.ind_univ bP = Ast.Env.ind_univ b0 /\
      map PE.cstr_arity (PE.ind_ctors bP) = map Ast.Env.cstr_arity (Ast.Env.ind_ctors b0));
    [|exact hb].
  intros i a c [hs hc]. split; [exact hs|]. cbn. rewrite map_map. exact hc.
Qed.

(* [m] has the parameters, the finiteness and the constructor arities of [m0] *)
Definition erased_mib_ok (m0 : Ast.Env.mutual_inductive_body) (m : EAst.mutual_inductive_body) :=
  EAst.ind_npars m = Ast.Env.ind_npars m0 /\
  EAst.ind_finite m = Ast.Env.ind_finite m0 /\
  Forall2 (fun b b0 =>
      map EAst.cstr_nargs (EAst.ind_ctors b) = map Ast.Env.cstr_arity (Ast.Env.ind_ctors b0))
    (EAst.ind_bodies m) (Ast.Env.ind_bodies m0).

(* The inductive types of the erased environment [Σe] are the erasures of those of [ΣP] *)
Definition erased_from (ΣP : PE.global_env) (Σe : EAst.global_declarations) : Prop :=
  forall kn m, EGlobalEnv.lookup_env Σe kn = Some (EAst.InductiveDecl m) ->
    exists mP, PE.lookup_env ΣP kn = Some (PE.InductiveDecl mP) /\
      m = ErasureFunction.erase_mutual_inductive_body mP.

Lemma erased_mib_ok_erase m0 mP :
  pcuic_mib_ok m0 mP -> erased_mib_ok m0 (ErasureFunction.erase_mutual_inductive_body mP).
Proof.
  intros (hnp & hfin & hb). split; [exact hnp|]. split; [exact hfin|]. cbn.
  induction hb as [|bP b0 bPs b0s [_ hc] _ IH]; constructor; [|exact IH].
  cbn. rewrite map_map. exact hc.
Qed.

Ltac unfold_option_monad :=
  cbv beta iota zeta delta [ExtLib.Structures.Monad.bind ExtLib.Structures.Monad.ret
    ExtLib.Data.Monads.OptionMonad.Monad_option].

Lemma lookup_constructor_inv Σe ind c mdecl idecl cdecl :
  EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) ->
  exists m, EGlobalEnv.lookup_env Σe (inductive_mind ind) = Some (EAst.InductiveDecl m) /\
    m = mdecl /\ nth_error (EAst.ind_bodies m) (inductive_ind ind) = Some idecl /\
    nth_error (EAst.ind_ctors idecl) c = Some cdecl.
Proof.
  rewrite /EGlobalEnv.lookup_constructor /EGlobalEnv.lookup_inductive /EGlobalEnv.lookup_minductive.
  unfold_option_monad.
  destruct (EGlobalEnv.lookup_env Σe (inductive_mind ind)) as [[cb|m]|] eqn:hl; try discriminate.
  destruct (nth_error (EAst.ind_bodies m) (inductive_ind ind)) as [b|] eqn:hb; try discriminate.
  destruct (nth_error (EAst.ind_ctors b) c) as [cd|] eqn:hc; try discriminate.
  intros [= <- <- <-]. exists m. repeat split; assumption.
Qed.

(* A constructor of the erased environment: the facts on its Template declaration *)
Lemma erased_constructor Σ0 ΣP Σe ind c mdecl idecl cdecl :
  pcuic_env_ok Σ0 ΣP -> erased_from ΣP Σe ->
  EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) ->
  exists mP bP m0 b0,
    PE.lookup_env ΣP (inductive_mind ind) = Some (PE.InductiveDecl mP) /\
    nth_error (PE.ind_bodies mP) (inductive_ind ind) = Some bP /\
    Ast.Env.lookup_env Σ0 (inductive_mind ind) = Some (Ast.Env.InductiveDecl m0) /\
    nth_error (Ast.Env.ind_bodies m0) (inductive_ind ind) = Some b0 /\
    PE.ind_univ bP = Ast.Env.ind_univ b0 /\
    EAst.ind_npars mdecl = Ast.Env.ind_npars m0 /\
    EAst.ind_finite mdecl = Ast.Env.ind_finite m0 /\
    map EAst.cstr_nargs (EAst.ind_ctors idecl) = map Ast.Env.cstr_arity (Ast.Env.ind_ctors b0) /\
    nth_error (EAst.ind_ctors idecl) c = Some cdecl.
Proof.
  intros hP he hlc. destruct (lookup_constructor_inv _ _ _ _ _ _ hlc) as (m & hl & <- & hb & hc).
  clear hlc.
  destruct (he _ _ hl) as (mP & hlP & ->).
  destruct (hP _ _ hlP) as (m0 & hl0 & hok).
  destruct hok as (hnp & hfin & hbs).
  cbn in hb. rewrite nth_error_map in hb.
  destruct (nth_error (PE.ind_bodies mP) (inductive_ind ind)) as [bP|] eqn:hbP; cbn in hb;
    [|discriminate]. injection hb as <-.
  destruct (Forall2_nth_error_Some _ _ hbs hbP) as (b0 & hb0 & hs & hcs).
  exists mP, bP, m0, b0. repeat split; try assumption.
  cbn. rewrite map_map. exact hcs.
Qed.

(* Whether the constructors of an inductive type are erased is decided by its sort *)
Lemma isPropositional_sort (ΣP : PE.global_env) ind mP bP :
  @PCUICTyping.wf config.extraction_checker_flags ΣP ->
  PE.lookup_env ΣP (inductive_mind ind) = Some (PE.InductiveDecl mP) ->
  nth_error (PE.ind_bodies mP) (inductive_ind ind) = Some bP ->
  PCUICFirstorder.isPropositional ΣP ind = Universe.is_propositional (PE.ind_univ bP).
Proof.
  intros wf hl hb.
  have d : PCUICAst.declared_inductive ΣP ind mP bP.
  { apply PCUICTyping.declared_inductive_from_gen. split; [|exact hb]. exact hl. }
  rewrite /PCUICFirstorder.isPropositional /PCUICAst.PCUICLookup.lookup_inductive
    /PCUICAst.PCUICLookup.lookup_inductive_gen /PCUICAst.PCUICLookup.lookup_minductive_gen hl /= hb.
  destruct (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := wf) d) as [_ oib].
  rewrite (PCUICAst.ind_arity_eq oib) /PCUICFirstorder.isPropositionalArity
    !PCUICAstUtils.destArity_it_mkProd_or_LetIn /=. reflexivity.
Qed.

(** ** Erasure *)

Lemma amkApps_tApp f l : ~~ Ast.isApp f -> l <> [] -> Ast.mkApps f l = Ast.tApp f l.
Proof.
  intros hf hl. destruct l as [|a l]; [congruence|].
  destruct f; cbn in hf |- *; try discriminate; reflexivity.
Qed.

Lemma amkApps_inj f l f' l' : ~~ Ast.isApp f -> ~~ Ast.isApp f' ->
  Ast.mkApps f l = Ast.mkApps f' l' -> f = f' /\ l = l'.
Proof.
  intros hf hf'.
  destruct l as [|a l]; destruct l' as [|a' l'].
  - cbn. intros ->. split; reflexivity.
  - rewrite (amkApps_tApp f' (a' :: l')) //. cbn. intros ->. discriminate.
  - rewrite (amkApps_tApp f (a :: l)) //. cbn. intros <-. discriminate.
  - rewrite (amkApps_tApp f (a :: l)) // (amkApps_tApp f' (a' :: l')) //.
    intros [= -> -> ->]. split; reflexivity.
Qed.

Lemma template_prim_app f l : l <> [] -> ~~ Ast.isApp f -> template_prim (Ast.mkApps f l) = None.
Proof. intros hl hf. rewrite amkApps_tApp //. Qed.

Definition aisConstruct (t : Ast.term) : bool :=
  match t with Ast.tConstruct _ _ _ => true | _ => false end.

(* A value whose head is not a constructor is not a constructor applied to arguments *)
Lemma not_data_value Σ f l : ~~ Ast.isApp f -> ~~ aisConstruct f ->
  ~ data_value Σ (Ast.mkApps f l).
Proof.
  intros hf hc (ind & c & u & params & args & e & _).
  apply amkApps_inj in e as [-> _]; [discriminate|exact hf|reflexivity].
Qed.

Lemma trans_amkApps ΣT f l : ~~ Ast.isApp f ->
  TemplateToPCUIC.trans ΣT (Ast.mkApps f l) =
  PCUICAst.mkApps (TemplateToPCUIC.trans ΣT f) (map (TemplateToPCUIC.trans ΣT) l).
Proof.
  intros hf. destruct l as [|a l]; [reflexivity|]. rewrite amkApps_tApp //.
Qed.

Section EValue.
  Context (Σe : EAst.global_declarations).
  Notation evalue := (EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) Σe).

  Lemma evalue_box L : evalue (EAst.mkApps EAst.tBox L) -> L = [].
  Proof. apply EWcbvEval.value_app_inv. Qed.

  Lemma evalue_lambda na b L : evalue (EAst.mkApps (EAst.tLambda na b) L) -> L = [].
  Proof.
    intros h. apply EWcbvEval.value_mkApps_inv in h; [|reflexivity].
    destruct h as [[[-> _]|[-> _]]|[_ hh _]]; trivial. inversion hh.
  Qed.

  Lemma evalue_prim p L : evalue (EAst.mkApps (EAst.tPrim p) L) -> L = [].
  Proof.
    intros h. apply EWcbvEval.value_mkApps_inv in h; [|reflexivity].
    destruct h as [[[-> _]|[-> _]]|[_ hh _]]; trivial. inversion hh.
  Qed.

  Lemma evalue_construct ind c L : evalue (EAst.mkApps (EAst.tConstruct ind c []) L) ->
    exists mdecl idecl cdecl,
      EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) /\
      #|L| <= EAst.cstr_arity mdecl cdecl /\ ∥ All evalue L ∥.
  Proof.
    intros h. apply EWcbvEval.value_mkApps_inv in h; [|reflexivity].
    destruct h as [[[-> ha]|[-> hb]]|[_ hh hall]].
    - inversion ha as [t hat|]; subst. cbn in hat.
      destruct (EGlobalEnv.lookup_constructor Σe ind c) as [[[mdecl idecl] cdecl]|] eqn:hl;
        [|discriminate].
      exists mdecl, idecl, cdecl. split; [reflexivity|]. split; [cbn; lia|]. sq. constructor.
    - destruct hb as (ind' & c' & mdecl & idecl & cdecl & args & [hblock _ _ _ _]). discriminate.
    - inversion hh as [? ? mdecl idecl cdecl _ hl hle| |]; subst. exists mdecl, idecl, cdecl. split; [assumption|]. split; [assumption|]. sq.
      exact hall.
  Qed.
End EValue.

(* The erasure of an application that is a value: a box, or an application of the erased
   head *)
Lemma erases_mkApps_value (ΣP : PE.global_env_ext) Σe hP lP ve :
  Extract.erases ΣP [] (PCUICAst.mkApps hP lP) ve ->
  EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) Σe ve ->
  (ve = EAst.tBox /\ exists L1 L2, lP = L1 ++ L2 /\
     ∥ Extract.isErasable ΣP [] (PCUICAst.mkApps hP L1) ∥) \/
  (exists f' L', ve = EAst.mkApps f' L' /\ Extract.erases ΣP [] hP f' /\
     Forall2 (Extract.erases ΣP []) lP L').
Proof.
  intros her hv.
  destruct (ErasureProperties.erases_mkApps_inv _ _ _ _ _ her)
    as [(L1 & L2 & L2' & -> & hise & _ & _ & ->)|(f' & L' & -> & hf & hl)].
  - left. rewrite (evalue_box _ _ hv). split; [reflexivity|]. exists L1, L2. split; [reflexivity|].
    exact hise.
  - right. exists f', L'. split; [reflexivity|]. split; assumption.
Qed.

Section EraseStep.
  Context (Σ0 : Ast.Env.global_env) (ΣT : PCUICProgram.global_env_map).
  Context (ΣP : PE.global_env_ext)
    (wfP : @PCUICTyping.wf_ext config.extraction_checker_flags ΣP)
    (hP : pcuic_env_ok Σ0 ΣP.1).
  Context (Σe : EAst.global_declarations) (he : erased_from ΣP.1 Σe).

  Notation tr t := (PCUICExpandLets.trans (TemplateToPCUIC.trans ΣT t)).
  Notation evalue := (EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) Σe).
  Notation vrelE := (vrel Σ0 (form_pars Σ0 Σe) (other_erased Σe)).

  Lemma tr_mkApps f l : ~~ Ast.isApp f ->
    tr (Ast.mkApps f l) = PCUICAst.mkApps (tr f) (map (fun t => tr t) l).
  Proof.
    intros hf. rewrite trans_amkApps // PCUICExpandLetsCorrectness.trans_mkApps map_map //.
  Qed.

  Lemma isPropositional_lookup ind :
    PCUICFirstorder.isPropositional ΣP.1 ind ->
    exists mP bP, PE.lookup_env ΣP.1 (inductive_mind ind) = Some (PE.InductiveDecl mP) /\
      nth_error (PE.ind_bodies mP) (inductive_ind ind) = Some bP.
  Proof.
    rewrite /PCUICFirstorder.isPropositional /PCUICAst.PCUICLookup.lookup_inductive
      /PCUICAst.PCUICLookup.lookup_inductive_gen /PCUICAst.PCUICLookup.lookup_minductive_gen.
    unfold_option_monad.
    destruct (PE.lookup_env ΣP.1 (inductive_mind ind)) as [[cb|mP]|]; try discriminate.
    destruct (nth_error (PE.ind_bodies mP) (inductive_ind ind)) as [bP|] eqn:hb; try discriminate.
    intros _. exists mP, bP. split; [reflexivity|exact hb].
  Qed.

  (* The constructors of propositional types are not data *)
  Lemma prop_not_data ind c u args :
    PCUICFirstorder.isPropositional ΣP.1 ind ->
    ~ data_value Σ0 (Ast.mkApps (Ast.tConstruct ind c u) args).
  Proof.
    intros hprop (ind' & c' & u' & params & args' & e & hd & _).
    apply amkApps_inj in e as [[= <- <- <-] _]; [|reflexivity|reflexivity].
    destruct hd as (m0 & b0 & hl0 & hb0 & _ & hsort & _).
    destruct (isPropositional_lookup _ hprop) as (mP & bP & hlP & hbP).
    rewrite (isPropositional_sort _ _ _ _ wfP.1 hlP hbP) in hprop.
    destruct (hP _ _ hlP) as (m0' & hl0' & _ & _ & hbs).
    rewrite hl0 in hl0'. injection hl0' as <-.
    destruct (Forall2_nth_error_Some _ _ hbs hbP) as (b0' & hb0' & hs & _).
    rewrite hb0 in hb0'. injection hb0' as <-.
    rewrite hs hsort in hprop. discriminate.
  Qed.

  Lemma prop_box ind c u args :
    PCUICFirstorder.isPropositional ΣP.1 ind ->
    vrelE (Ast.mkApps (Ast.tConstruct ind c u) args) EAst.tBox.
  Proof.
    intros hprop. apply vrel_other; [exact (prop_not_data ind c u args hprop)| |constructor].
    destruct args; [reflexivity|rewrite amkApps_tApp //].
  Qed.

  (* The Template declaration of a constructor of the erased environment *)
  Lemma ector_facts ind c mdecl idecl cdecl :
    EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) ->
    exists m0 b0,
      Ast.Env.lookup_env Σ0 (inductive_mind ind) = Some (Ast.Env.InductiveDecl m0) /\
      nth_error (Ast.Env.ind_bodies m0) (inductive_ind ind) = Some b0 /\
      PCUICFirstorder.isPropositional ΣP.1 ind = Universe.is_propositional (Ast.Env.ind_univ b0) /\
      EAst.ind_npars mdecl = Ast.Env.ind_npars m0 /\
      EAst.ind_finite mdecl = Ast.Env.ind_finite m0 /\
      map EAst.cstr_nargs (EAst.ind_ctors idecl) = ind_arities Σ0 ind /\
      nth_error (EAst.ind_ctors idecl) c = Some cdecl.
  Proof.
    intros hlc.
    destruct (erased_constructor _ _ _ _ _ _ _ _ hP he hlc)
      as (mP & bP & m0 & b0 & hlP & hbP & hl0 & hb0 & hs & hnp & hfin & hcs & hcd).
    exists m0, b0. split; [exact hl0|]. split; [exact hb0|].
    split; [rewrite (isPropositional_sort _ _ _ _ wfP.1 hlP hbP) hs //|].
    split; [exact hnp|]. split; [exact hfin|]. split; [|exact hcd].
    rewrite hcs /ind_arities hl0 hb0 //.
  Qed.

  Lemma is_coind_lookup ind c mdecl idecl cdecl :
    EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) ->
    EGlobalEnv.is_coind Σe (inductive_mind ind) =
      match EAst.ind_finite mdecl with CoFinite => true | _ => false end.
  Proof.
    intros hlc. destruct (lookup_constructor_inv _ _ _ _ _ _ hlc) as (m & hl & <- & _).
    rewrite /EGlobalEnv.is_coind /EGlobalEnv.lookup_inductive_kind /EGlobalEnv.lookup_minductive hl.
    reflexivity.
  Qed.

  Lemma vrel_args (args : list Ast.term) L :
    Forall (fun a => forall ve, Extract.erases ΣP [] (tr a) ve -> evalue ve -> vrelE a ve) args ->
    Forall2 (Extract.erases ΣP []) (map (fun t => tr t) args) L -> All evalue L ->
    Forall2 vrelE args L.
  Proof.
    intros IH hl hv. induction IH in L, hl, hv |- *; inversion hl; subst; [constructor|].
    inversion hv; subst. constructor; auto.
  Qed.

  (* A constructor applied to arguments *)
  Lemma erase_construct ind c u args ve :
    Forall (fun a => forall ve, Extract.erases ΣP [] (tr a) ve -> evalue ve -> vrelE a ve) args ->
    Extract.erases ΣP [] (tr (Ast.mkApps (Ast.tConstruct ind c u) args)) ve -> evalue ve ->
    vrelE (Ast.mkApps (Ast.tConstruct ind c u) args) ve.
  Proof.
    intros IH her hv.
    rewrite tr_mkApps // in her. cbn [TemplateToPCUIC.trans PCUICExpandLets.trans] in her.
    destruct (erases_mkApps_value _ _ _ _ _ her hv)
      as [[-> (L1 & L2 & _ & [hise])]|(f' & L' & -> & hf & hl)].
    { apply prop_box. exact (EArities.isErasable_Propositional wfP hise). }
    inversion hf as [| | | | | | | ind' c' u' hnp | | | | | | t hise]; subst.
    2:{ rewrite (evalue_box _ _ hv). apply prop_box.
        exact (EArities.isErasable_Propositional (args := []) wfP hise). }
    destruct (evalue_construct _ _ _ _ hv) as (mdecl & idecl & cdecl & hlc & hle & [hall]).
    destruct (ector_facts _ _ _ _ _ hlc)
      as (m0 & b0 & hl0 & hb0 & hpropeq & hnp' & hfin & hars & hcd).
    have hlen : #|L'| = #|args| by rewrite -(Forall2_length hl) length_map.
    have hnd : forall params args', args = params ++ args' -> data_inductive Σ0 ind #|params| ->
        nth_error (ind_arities Σ0 ind) c = Some #|args'| ->
        Ast.Env.ind_finite m0 <> CoFinite /\ #|args| = Ast.Env.ind_npars m0 + EAst.cstr_nargs cdecl.
    { intros params args' -> (m0' & b0' & hl0' & hb0' & hfin' & _ & hnp0) hnth.
      rewrite hl0 in hl0'. injection hl0' as <-.
      rewrite -hars nth_error_map hcd in hnth. injection hnth as hnth.
      split; [exact hfin'|]. rewrite length_app hnp0 hnth //. }
    have hother : (Ast.Env.ind_finite m0 = CoFinite \/
                   #|args| < Ast.Env.ind_npars m0 + EAst.cstr_nargs cdecl) ->
        vrelE (Ast.mkApps (Ast.tConstruct ind c u) args) (EAst.mkApps (EAst.tConstruct ind c []) L').
    { intros hcase. apply vrel_other.
      - intros (ind' & c' & u' & params & args' & e & hd & hnth).
        apply amkApps_inj in e as [[= <- <- <-] ->]; [|reflexivity|reflexivity].
        destruct (hnd params args' eq_refl hd hnth) as [hnc heq]. destruct hcase; [contradiction|lia].
      - destruct args; [reflexivity|rewrite amkApps_tApp //].
      - apply oe_ctor. destruct hcase as [hco|hlt].
        + left. rewrite (is_coind_lookup _ _ _ _ _ hlc) hfin hco //.
        + right. intros p a. rewrite /EGlobalEnv.lookup_constructor_pars_args hlc.
          unfold_option_monad. intros [= hp ha]. subst p a. rewrite hlen hnp'. exact hlt. }
    destruct (Ast.Env.ind_finite m0) eqn:hfin0;
      [|apply hother; left; reflexivity|];
    (destruct (Nat.lt_ge_cases #|args| (Ast.Env.ind_npars m0 + EAst.cstr_nargs cdecl)) as [hlt|hge];
       [apply hother; right; exact hlt|]);
    (have heq : #|args| = Ast.Env.ind_npars m0 + EAst.cstr_nargs cdecl by
       move: hle; rewrite /EAst.cstr_arity hnp' hlen; lia);
    (rewrite -(firstn_skipn (Ast.Env.ind_npars m0) args);
     have hfirst : #|firstn (Ast.Env.ind_npars m0) args| = Ast.Env.ind_npars m0 by
       rewrite length_firstn; lia);
    (apply vrel_data with (ts := skipn (Ast.Env.ind_npars m0) L');
     [ exists m0, b0; repeat split; try assumption; [congruence| |];
       [rewrite -hpropeq; apply negbTE; assumption|exact (eq_sym hfirst)]
     | rewrite -hars nth_error_map hcd length_skipn /=; f_equal; lia
     | apply vrel_args; [now apply Forall_skipn|rewrite map_skipn; now apply Forall2_skipn|
                         now apply All_skipn]
     | split;
       [ exists mdecl, idecl, cdecl; split; [exact hlc|]; split; [rewrite hnp' hfirst //|];
         split; [rewrite hfin; discriminate|exact hars]
       | exists (firstn (Ast.Env.ind_npars m0) L'); split;
         [rewrite length_firstn hfirst; lia|rewrite firstn_skipn //] ] ]).
  Qed.

  (* A value that is neither a constructor applied to arguments nor a primitive value *)
  Lemma erase_other v0 h0 lP ve :
    ~ data_value Σ0 v0 -> template_prim v0 = None -> tr v0 = PCUICAst.mkApps h0 lP ->
    (forall f' L', Extract.erases ΣP [] h0 f' -> evalue (EAst.mkApps f' L') ->
       other_erased Σe (EAst.mkApps f' L')) ->
    Extract.erases ΣP [] (tr v0) ve -> evalue ve -> vrelE v0 ve.
  Proof.
    intros hnd hnp htr hh her hv. apply vrel_other; [exact hnd|exact hnp|].
    rewrite htr in her.
    destruct (erases_mkApps_value _ _ _ _ _ her hv) as [[-> _]|(f' & L' & -> & hf & _)].
    - constructor.
    - exact (hh f' L' hf hv).
  Qed.

  Lemma other_lambda na T b f' L' : Extract.erases ΣP [] (PCUICAst.tLambda na T b) f' ->
    evalue (EAst.mkApps f' L') -> other_erased Σe (EAst.mkApps f' L').
  Proof.
    intros hf hv. inversion hf; subst.
    - rewrite (evalue_lambda _ _ _ _ hv). constructor.
    - rewrite (evalue_box _ _ hv). constructor.
  Qed.

  Lemma other_fix mfix idx f' L' : Extract.erases ΣP [] (PCUICAst.tFix mfix idx) f' ->
    evalue (EAst.mkApps f' L') -> other_erased Σe (EAst.mkApps f' L').
  Proof.
    intros hf hv. inversion hf; subst.
    - constructor.
    - rewrite (evalue_box _ _ hv). constructor.
  Qed.

  Lemma other_cofix mfix idx f' L' : Extract.erases ΣP [] (PCUICAst.tCoFix mfix idx) f' ->
    evalue (EAst.mkApps f' L') -> other_erased Σe (EAst.mkApps f' L').
  Proof.
    intros hf hv. inversion hf; subst.
    - constructor.
    - rewrite (evalue_box _ _ hv). constructor.
  Qed.

  (* Types are erased to boxes *)
  Lemma other_type t f' L' :
    (forall f', Extract.erases ΣP [] t f' -> f' = EAst.tBox) ->
    Extract.erases ΣP [] t f' -> evalue (EAst.mkApps f' L') -> other_erased Σe (EAst.mkApps f' L').
  Proof.
    intros ht hf hv. rewrite (ht _ hf) in hv |- *. rewrite (evalue_box _ _ hv). constructor.
  Qed.

  Lemma erase_prim_inv (p : PCUICPrimitive.prim_val PCUICAst.term) ve :
    Extract.erases ΣP [] (PCUICAst.tPrim p) ve ->
    exists p', ve = EAst.tPrim p' /\ Extract.erase_prim_val (Extract.erases ΣP []) p p'.
  Proof.
    intros hf. inversion hf as [| | | | | | | | | | | | p0 p' hp| t hise]; subst.
    - exists p'. split; [reflexivity|exact hp].
    - exfalso. exact (EArities.nisErasable_tPrim _ _ wfP hise).
  Qed.

  Lemma erase_int i ve : Extract.erases ΣP [] (tr (Ast.tInt i)) ve -> vrelE (Ast.tInt i) ve.
  Proof.
    cbn. intros hf. destruct (erase_prim_inv _ _ hf) as (p' & -> & hp).
    depelim hp. match goal with h : Extract.erase_prim_model _ _ _ |- _ => depelim h end.
    exact (vrel_prim _ _ _ (Ast.tInt i) (existT _ AstCommon.primInt i) eq_refl).
  Qed.

  Lemma erase_float f ve : Extract.erases ΣP [] (tr (Ast.tFloat f)) ve -> vrelE (Ast.tFloat f) ve.
  Proof.
    cbn. intros hf. destruct (erase_prim_inv _ _ hf) as (p' & -> & hp).
    depelim hp. match goal with h : Extract.erase_prim_model _ _ _ |- _ => depelim h end.
    exact (vrel_prim _ _ _ (Ast.tFloat f) (existT _ AstCommon.primFloat f) eq_refl).
  Qed.

  (* A primitive array: its default value and its elements are erased *)
  Lemma erase_array u vs def ty ve :
    (forall ve, Extract.erases ΣP [] (tr def) ve -> evalue ve -> vrelE def ve) ->
    Forall (fun a => forall ve, Extract.erases ΣP [] (tr a) ve -> evalue ve -> vrelE a ve) vs ->
    Extract.erases ΣP [] (tr (Ast.tArray u vs def ty)) ve -> evalue ve ->
    vrelE (Ast.tArray u vs def ty) ve.
  Proof.
    intros IHd IHvs hf hv. cbn in hf.
    destruct (erase_prim_inv _ _ hf) as (p' & -> & hp).
    depelim hp. match goal with h : Extract.erase_prim_model _ _ _ |- _ => depelim h end.
    destruct (EOptimizationsShape.value_prim_array_inv _ _ _ hv) as [hvd hvs].
    apply vrel_array; [now apply IHd|].
    apply vrel_args; [exact IHvs| |exact hvs].
    match goal with h : All2 _ _ ev |- _ => apply All2_Forall2 in h; cbn in h end.
    match goal with h : Forall2 _ (map _ (map _ vs)) _ |- _ => rewrite map_map in h; exact h end.
  Qed.

  Theorem erase_value v0 : WcbvEval.value Σ0 v0 ->
    forall ve, Extract.erases ΣP [] (tr v0) ve -> evalue ve -> vrelE v0 ve.
  Proof.
    intros hv0.
    apply (WcbvEval.value_values_ind Σ0 (fun v0 =>
      forall ve, Extract.erases ΣP [] (tr v0) ve -> evalue ve -> vrelE v0 ve)); [| | |exact hv0].
    - intros t hat. destruct t; cbn in hat; try discriminate; intros ve.
      + apply (erase_other _ (PCUICAst.tUniv s) []);
          [apply (not_data_value _ _ []); reflexivity|reflexivity|reflexivity|].
        intros f' L'. apply other_type. intros f'' h. inversion h. reflexivity.
      + apply (erase_other _ (tr (Ast.tProd na t1 t2)) []);
          [apply (not_data_value _ _ []); reflexivity|reflexivity|reflexivity|].
        intros f' L'. apply other_type. intros f'' h. inversion h. reflexivity.
      + apply (erase_other _ (tr (Ast.tLambda na t1 t2)) []);
          [apply (not_data_value _ _ []); reflexivity|reflexivity|reflexivity|].
        cbn. intros f' L'. apply other_lambda.
      + apply (erase_other _ (PCUICAst.tInd ind u) []);
          [apply (not_data_value _ _ []); reflexivity|reflexivity|reflexivity|].
        intros f' L'. apply other_type. intros f'' h. inversion h. reflexivity.
      + exact (erase_construct ind idx u [] ve (Forall_nil _)).
      + apply (erase_other _ (tr (Ast.tFix mfix idx)) []);
          [apply (not_data_value _ _ []); reflexivity|reflexivity|reflexivity|].
        cbn. intros f' L'. apply other_fix.
      + apply (erase_other _ (tr (Ast.tCoFix mfix idx)) []);
          [apply (not_data_value _ _ []); reflexivity|reflexivity|reflexivity|].
        cbn. intros f' L'. apply other_cofix.
      + intros hf _. exact (erase_int i ve hf).
      + intros hf _. exact (erase_float f ve hf).
    - intros u v def ty _ IHv _ IHd ve.
      apply erase_array; [exact IHd|now apply All_Forall].
    - intros f args hh hne _ IH ve.
      have hnapp := WcbvEval.value_head_nApp Σ0 hh.
      destruct hh as [ind c u mdecl idecl cdecl _ _|mfix idx|ind u|mfix idx rarg fn _ _].
      + apply erase_construct. now apply All_Forall.
      + apply (erase_other _ (tr (Ast.tCoFix mfix idx)) (map (fun t => tr t) args));
          [now apply not_data_value|now apply template_prim_app|now apply tr_mkApps|].
        cbn. intros f' L'. apply other_cofix.
      + apply (erase_other _ (PCUICAst.tInd ind u) (map (fun t => tr t) args));
          [now apply not_data_value|now apply template_prim_app|now apply tr_mkApps|].
        intros f' L'. apply other_type. intros f'' h. inversion h. reflexivity.
      + apply (erase_other _ (tr (Ast.tFix mfix idx)) (map (fun t => tr t) args));
          [now apply not_data_value|now apply template_prim_app|now apply tr_mkApps|].
        cbn. intros f' L'. apply other_fix.
  Qed.
End EraseStep.

(** ** Environments with the same inductive types *)

(* The inductive types of [Σ'] are those of [Σ], changed by [g] *)
Definition env_step (g : EAst.mutual_inductive_body -> EAst.mutual_inductive_body)
  (Σ Σ' : EAst.global_declarations) : Prop :=
  forall kn, EGlobalEnv.lookup_minductive Σ' kn = option_map g (EGlobalEnv.lookup_minductive Σ kn).

Lemma env_step_lookup_env g f Σ Σ' :
  (forall kn, EGlobalEnv.lookup_env Σ' kn = option_map f (EGlobalEnv.lookup_env Σ kn)) ->
  (forall m, f (EAst.InductiveDecl m) = EAst.InductiveDecl (g m)) ->
  (forall cb, exists cb', f (EAst.ConstantDecl cb) = EAst.ConstantDecl cb') ->
  env_step g Σ Σ'.
Proof.
  intros hl hi hc kn. rewrite /EGlobalEnv.lookup_minductive hl.
  destruct (EGlobalEnv.lookup_env Σ kn) as [[cb|m]|]; cbn; [|rewrite hi|]; try reflexivity.
  destruct (hc cb) as [cb' ->]. reflexivity.
Qed.

Lemma lookup_constructor_step g Σ Σ' ind c :
  env_step g Σ Σ' -> (forall m, EAst.ind_bodies (g m) = EAst.ind_bodies m) ->
  EGlobalEnv.lookup_constructor Σ' ind c =
  option_map (fun '(m, i, cd) => (g m, i, cd)) (EGlobalEnv.lookup_constructor Σ ind c).
Proof.
  intros h hb.
  rewrite /EGlobalEnv.lookup_constructor /EGlobalEnv.lookup_inductive h.
  unfold_option_monad.
  destruct (EGlobalEnv.lookup_minductive Σ (inductive_mind ind)) as [m|]; cbn; [|reflexivity].
  rewrite hb.
  destruct (nth_error (EAst.ind_bodies m) (inductive_ind ind)) as [i|]; cbn; [|reflexivity].
  destruct (nth_error (EAst.ind_ctors i) c); reflexivity.
Qed.

(* The facts on a constructor kept by a change of environment *)
Lemma ector_ok_step Σ0 g h Σ Σ' ind c n :
  env_step g Σ Σ' ->
  (forall m, EAst.ind_bodies (g m) = EAst.ind_bodies m /\ EAst.ind_npars (g m) = h (EAst.ind_npars m) /\
     (EAst.ind_finite m <> CoFinite -> EAst.ind_finite (g m) = EAst.ind_finite m)) ->
  ector_ok Σ0 Σ ind c n -> ector_ok Σ0 Σ' ind c (h n).
Proof.
  intros hs hg (mdecl & idecl & cdecl & hl & hnp & hfin & hars).
  exists (g mdecl), idecl, cdecl.
  rewrite (lookup_constructor_step g Σ Σ' ind c hs (fun m => proj1 (hg m))) hl.
  destruct (hg mdecl) as (_ & hnp' & hfin').
  split; [reflexivity|]. split; [rewrite hnp' hnp //|]. split; [rewrite hfin' //|exact hars].
Qed.

Lemma is_coind_step g Σ Σ' kn :
  env_step g Σ Σ' -> (forall m, EAst.ind_finite (g m) = EAst.ind_finite m) ->
  EGlobalEnv.is_coind Σ' kn = EGlobalEnv.is_coind Σ kn.
Proof.
  intros hs hf. rewrite /EGlobalEnv.is_coind /EGlobalEnv.lookup_inductive_kind hs.
  unfold_option_monad.
  destruct (EGlobalEnv.lookup_minductive Σ kn) as [m|]; cbn; [rewrite hf|]; reflexivity.
Qed.

(* A change of environment that keeps the inductive types *)
Definition env_same (Σ Σ' : EAst.global_declarations) :=
  forall kn, EGlobalEnv.lookup_minductive Σ' kn = EGlobalEnv.lookup_minductive Σ kn.

Lemma env_same_step Σ Σ' : env_same Σ Σ' -> env_step id Σ Σ'.
Proof.
  intros h kn. rewrite h. destruct (EGlobalEnv.lookup_minductive Σ kn); reflexivity.
Qed.

Lemma ector_ok_same Σ0 Σ Σ' ind c n : env_same Σ Σ' -> ector_ok Σ0 Σ ind c n -> ector_ok Σ0 Σ' ind c n.
Proof.
  intros h. apply (ector_ok_step Σ0 id id); [now apply env_same_step|].
  intros m. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma is_coind_same Σ Σ' kn : env_same Σ Σ' -> EGlobalEnv.is_coind Σ' kn = EGlobalEnv.is_coind Σ kn.
Proof. intros h. apply (is_coind_step id); [now apply env_same_step|reflexivity]. Qed.

Lemma env_same_lookup_env f Σ Σ' :
  (forall kn, EGlobalEnv.lookup_env Σ' kn = option_map f (EGlobalEnv.lookup_env Σ kn)) ->
  (forall m, f (EAst.InductiveDecl m) = EAst.InductiveDecl m) ->
  (forall cb, exists cb', f (EAst.ConstantDecl cb) = EAst.ConstantDecl cb') ->
  env_same Σ Σ'.
Proof.
  intros hl hi hc kn. have := env_step_lookup_env id f Σ Σ' hl hi hc kn.
  destruct (EGlobalEnv.lookup_minductive Σ kn); cbn; auto.
Qed.

Lemma env_same_eta Σ : env_same Σ (EEtaExpand.eta_expand_env Σ).
Proof. intros kn. apply eta_expand_env_lookup_minductive. Qed.

(** ** Eta-expansion *)

From MetaRocq.Erasure Require EEtaExpandSim EEtaExpand EEtaExpandedFix.

Derive Signature for EEtaExpandSim.R EEtaExpandSim.Rs.

(* A stuck fixpoint becomes a function *)
Lemma R_mkApps_fix_inv Σ Σ' mfix idx : forall args w,
  EEtaExpandSim.R Σ Σ' [] (EAst.mkApps (EAst.tFix mfix idx) args) w ->
  EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) Σ' w ->
  EAst.isLambda w \/ EAstUtils.isFixApp w.
Proof.
  intros args. induction args as [|x args IH] using rev_ind; intros w hR hv.
  - cbn in hR. depelim hR.
    all: try (left; match goal with h : 0 < ?j |- _ => destruct j; [lia|]; reflexivity end).
    match goal with h : EEtaExpandSim.Rs _ _ _ _ _ |- _ => depelim h end.
    + right. reflexivity.
    + left. reflexivity.
  - rewrite EAstUtils.mkApps_app /= in hR. depelim hR.
    all: try (left; match goal with h : 0 < ?j |- _ => destruct j; [lia|]; reflexivity end).
    match goal with h : EEtaExpandSim.Rs _ _ _ _ _ |- _ => depelim h end.
    destruct (EEtaExpandSim.value_tApp_inv _ _ _ hv) as [hvf hnl].
    match goal with h : EEtaExpandSim.R _ _ _ (mkApps _ _) _ |- _ =>
      destruct (IH _ h hvf) as [hl|hf] end.
    + rewrite hl in hnl. discriminate.
    + right. rewrite /EAstUtils.isFixApp EAstUtils.head_tApp. exact hf.
Qed.

Section EtaStep.
  Context (Σ0 : Ast.Env.global_env) (Σe : EAst.global_declarations).
  Notation Σe' := (EEtaExpand.eta_expand_env Σe).
  Notation evalue' := (EWcbvEval.value (wfl := EWcbvEval.default_wcbv_flags) Σe').

  (* The relation of the pass, on values of the eta-expanded program *)
  Definition eta_S (t t' : EAst.term) : Prop :=
    EEtaExpandSim.R Σe Σe' [] t t' /\ ∥ evalue' t' ∥ /\ EEtaExpandedFix.isEtaExp Σe' [] t'.

  Lemma lookup_constructor_eta ind c :
    EGlobalEnv.lookup_constructor Σe' ind c = EGlobalEnv.lookup_constructor Σe ind c.
  Proof. apply eta_expand_env_lookup_constructor. Qed.

  Lemma pars_args_eta ind c :
    EGlobalEnv.lookup_constructor_pars_args Σe' ind c =
    EGlobalEnv.lookup_constructor_pars_args Σe ind c.
  Proof. rewrite /EGlobalEnv.lookup_constructor_pars_args lookup_constructor_eta //. Qed.

  Lemma eta_args ts ts' :
    Forall2 (EEtaExpandSim.R Σe Σe' []) ts ts' -> All evalue' ts' ->
    forallb (EEtaExpandedFix.isEtaExp Σe' []) ts' -> Forall2 eta_S ts ts'.
  Proof.
    induction 1; intros hv he; [constructor|]. inversion hv; subst. cbn in he.
    move/andP: he => [he1 he2].
    constructor; [split; [assumption|split; [now sq|assumption]]|auto].
  Qed.

  Lemma isEtaExp_construct ind c args :
    EEtaExpandedFix.isEtaExp Σe' [] (EAst.mkApps (EAst.tConstruct ind c []) args) ->
    EEtaExpandedFix.isEtaExp_app Σe' ind c #|args| /\
    forallb (EEtaExpandedFix.isEtaExp Σe' []) args.
  Proof.
    rewrite EEtaExpandedFix.isEtaExp_mkApps //. cbn.
    move/andP => [/andP [h1 h2] _]. split; assumption.
  Qed.

  Lemma eta_data ind c params ts t t' :
    data_inductive Σ0 ind #|params| -> nth_error (ind_arities Σ0 ind) c = Some #|ts| ->
    form_pars Σ0 Σe ind c params ts t -> eta_S t t' ->
    exists ts', form_pars Σ0 Σe' ind c params ts' t' /\ Forall2 eta_S ts ts'.
  Proof.
    intros _ hnth [hok (pars & hlenp & ->)] (hR & [hv] & heta).
    destruct hok as (mdecl & idecl & cdecl & hlc & hnp & hfin & hars).
    destruct (lookup_constructor_inv _ _ _ _ _ _ hlc) as (m & _ & _ & _ & hcd).
    have hna : EAst.cstr_nargs cdecl = #|ts|.
    { rewrite -hars nth_error_map hcd in hnth. now injection hnth. }
    have hpa : EGlobalEnv.lookup_constructor_pars_args Σe ind c = Some (#|params|, #|ts|).
    { rewrite /EGlobalEnv.lookup_constructor_pars_args hlc. unfold_option_monad.
      rewrite hnp hna //. }
    destruct (EEtaExpandSim.R_mkApps_construct_inv _ _ _ _ _ _ hR)
      as [(args' & -> & hargs)|(na & b & rest & -> & hrest)].
    - apply EEtaExpandSim.Rl_Forall2 in hargs.
      destruct (Forall2_app_inv_l _ _ hargs) as (pars' & ts' & hpars & hts & ->).
      exists ts'. split.
      + split.
        * exists mdecl, idecl, cdecl. rewrite lookup_constructor_eta.
          repeat split; assumption.
        * exists pars'. split; [rewrite -(Forall2_length hpars) //|reflexivity].
      + destruct (evalue_construct _ _ _ _ hv) as (_ & _ & _ & _ & _ & [hall]).
        destruct (isEtaExp_construct _ _ _ heta) as [_ hall'].
        apply All_app in hall as [_ hall2]. rewrite forallb_app in hall'.
        move/andP: hall' => [_ hall2'].
        exact (eta_args _ _ hts hall2 hall2').
    - exfalso. rewrite (evalue_lambda _ _ _ _ hv) in hrest.
      destruct (hrest eq_refl) as (p & a & hpa' & hlt).
      rewrite hpa in hpa'. injection hpa' as <- <-. rewrite length_app hlenp in hlt. lia.
  Qed.

  Lemma eta_prim p t' :
    eta_S (EAst.tPrim (prim_val_of_primitive_value p)) t' ->
    t' = EAst.tPrim (prim_val_of_primitive_value p).
  Proof.
    intros (hR & _ & _). apply EEtaExpandSim.R_inv_s in hR; [|reflexivity|reflexivity].
    destruct p as [[] v]; cbn in *; depelim hR; reflexivity.
  Qed.

  Lemma eta_other t t' : other_erased Σe t -> eta_S t t' -> headed (head_coind Σe') t'.
  Proof.
    intros ho (hR & [hv] & heta).
    destruct ho as [| na b | mfix idx args | mfix idx args | ind c args hc].
    - apply EEtaExpandSim.R_inv_s in hR; [|reflexivity|reflexivity]. depelim hR.
      exists EAst.tBox, []. split; [reflexivity|exact I].
    - apply EEtaExpandSim.R_inv_s in hR; [|reflexivity|reflexivity]. depelim hR.
      eexists _, []. split; [reflexivity|exact I].
    - destruct (R_mkApps_fix_inv _ _ _ _ _ _ hR hv) as [hl|hf].
      + destruct t'; try discriminate. eexists _, []. split; [reflexivity|exact I].
      + exists (EAstUtils.head t'), (EAstUtils.spine t').
        split; [symmetry; apply EAstUtils.mkApps_head_spine|].
        rewrite /EAstUtils.isFixApp in hf. destruct (EAstUtils.head t'); try discriminate.
        exact I.
    - destruct (EEtaExpandSim.cofix_spine_inv _ _ _ _ _ _ hR) as (mfix' & vs' & [-> _ _]).
      eexists _, vs'. split; [reflexivity|exact I].
    - destruct (EEtaExpandSim.R_mkApps_construct_inv _ _ _ _ _ _ hR)
        as [(args' & -> & hargs)|(na & b & rest & -> & _)].
      + exists (EAst.tConstruct ind c []), args'. split; [reflexivity|]. cbn.
        destruct hc as [hco|hlt].
        * rewrite (is_coind_same _ _ _ (env_same_eta Σe)). exact hco.
        * exfalso. destruct (isEtaExp_construct _ _ _ heta) as [happ _].
          rewrite /EEtaExpandedFix.isEtaExp_app pars_args_eta in happ.
          destruct (EGlobalEnv.lookup_constructor_pars_args Σe ind c) as [[p a]|] eqn:hpa;
            [|discriminate].
          specialize (hlt p a eq_refl). apply Nat.leb_le in happ.
          have := Forall2_length (proj1 (EEtaExpandSim.Rl_Forall2 _ _ _ _ _) hargs). lia.
      + rewrite (evalue_lambda _ _ _ _ hv). eexists _, []. split; [reflexivity|exact I].
  Qed.

  Lemma eta_array d vs t' :
    eta_S (EAst.tPrim (EPrimitive.prim_array
             {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) t' ->
    exists d' vs', t' = EAst.tPrim (EPrimitive.prim_array
                     {| EPrimitive.array_default := d'; EPrimitive.array_value := vs' |}) /\
      eta_S d d' /\ Forall2 eta_S vs vs'.
  Proof.
    intros (hR & [hv] & heta).
    apply EEtaExpandSim.R_inv_s in hR; [|reflexivity|reflexivity]. depelim hR.
    destruct (EOptimizationsShape.value_prim_array_inv _ _ _ hv) as [hvd hvs].
    simp isEtaExp in heta; cbn in heta. move/andP: heta => [hed hevs].
    do 2 eexists. split; [reflexivity|]. split.
    - split; [assumption|split; [now sq|exact hed]].
    - apply eta_args; [|exact hvs|exact hevs].
      now apply EEtaExpandSim.Rl_Forall2.
  Qed.

  Lemma eta_value_step v0 ve ve' :
    vrel Σ0 (form_pars Σ0 Σe) (other_erased Σe) v0 ve -> eta_S ve ve' ->
    vrel Σ0 (form_pars Σ0 Σe') (headed (head_coind Σe')) v0 ve'.
  Proof.
    intros h hs.
    exact (vrel_step _ _ _ _ _ eta_S eta_data eta_prim eta_other eta_array v0 ve h ve' hs).
  Qed.
End EtaStep.

(** ** The passes after eta-expansion *)

Lemma vrel_mono Σ form form' other other' :
  (forall ind c params ts t,
     data_inductive Σ ind #|params| -> nth_error (ind_arities Σ ind) c = Some #|ts| ->
     form ind c params ts t -> form' ind c params ts t) ->
  (forall t, other t -> other' t) ->
  forall v t, vrel Σ form other v t -> vrel Σ form' other' v t.
Proof.
  intros hf ho v t h.
  apply (vrel_step Σ form form' other other' eq) with t; [| | | |exact h|reflexivity].
  - intros ind c params ts t0 t' hd ha hfm <-. exists ts. split; [now apply hf|].
    clear. induction ts; constructor; auto.
  - intros p t' <-. reflexivity.
  - intros t0 t' ho0 <-. now apply ho.
  - intros d vs t' <-. do 2 eexists. split; [reflexivity|]. split; [reflexivity|].
    clear. induction vs; constructor; auto.
Qed.

Lemma lookup_constructor_pars Σe ind c mdecl idecl cdecl :
  EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) ->
  EGlobalEnv.lookup_inductive_pars Σe (inductive_mind ind) = Some (EAst.ind_npars mdecl) /\
  EGlobalEnv.lookup_constructor_pars_args Σe ind c =
    Some (EAst.ind_npars mdecl, EAst.cstr_nargs cdecl).
Proof.
  intros hl. destruct (lookup_constructor_inv _ _ _ _ _ _ hl) as (m & hle & <- & _).
  rewrite /EGlobalEnv.lookup_inductive_pars /EGlobalEnv.lookup_minductive hle
    /EGlobalEnv.lookup_constructor_pars_args hl.
  unfold_option_monad. split; reflexivity.
Qed.

Lemma is_coind_ctor Σe ind c mdecl idecl cdecl :
  EGlobalEnv.lookup_constructor Σe ind c = Some (mdecl, idecl, cdecl) ->
  EGlobalEnv.is_coind Σe (inductive_mind ind) =
    match EAst.ind_finite mdecl with CoFinite => true | _ => false end.
Proof.
  intros hlc. destruct (lookup_constructor_inv _ _ _ _ _ _ hlc) as (m & hl & <- & _).
  rewrite /EGlobalEnv.is_coind /EGlobalEnv.lookup_inductive_kind /EGlobalEnv.lookup_minductive hl.
  reflexivity.
Qed.

Lemma ector_not_coind Σ0 Σe ind c n :
  ector_ok Σ0 Σe ind c n -> EGlobalEnv.is_coind Σe (inductive_mind ind) = false.
Proof.
  intros (mdecl & idecl & cdecl & hl & _ & hfin & _).
  rewrite (is_coind_ctor _ _ _ _ _ _ hl). destruct (EAst.ind_finite mdecl); congruence.
Qed.

(* Functions that keep the representation of constructors *)
Lemma form_app_fun Σ0 Σ Σ' (f : EAst.term -> EAst.term) ind c params ts t :
  env_same Σ Σ' ->
  (forall ts, f (EAst.mkApps (EAst.tConstruct ind c []) ts) =
              EAst.mkApps (EAst.tConstruct ind c []) (map f ts)) ->
  form_app Σ0 Σ ind c params ts t -> form_app Σ0 Σ' ind c params (map f ts) (f t).
Proof.
  intros he hf [hok ->]. split; [exact (ector_ok_same _ _ _ _ _ _ he hok)|apply hf].
Qed.

Lemma form_block_fun Σ0 Σ Σ' (f : EAst.term -> EAst.term) ind c params ts t :
  env_same Σ Σ' ->
  (forall ts, f (EAst.tConstruct ind c ts) = EAst.tConstruct ind c (map f ts)) ->
  form_block Σ0 Σ ind c params ts t -> form_block Σ0 Σ' ind c params (map f ts) (f t).
Proof.
  intros he hf [hok ->]. split; [exact (ector_ok_same _ _ _ _ _ _ he hok)|apply hf].
Qed.

Lemma form_unboxed_fun Σ0 (f : EAst.term -> EAst.term) ind c params ts t :
  (forall ts, f (EAst.tConstruct ind c ts) = EAst.tConstruct ind c (map f ts)) ->
  form_unboxed Σ0 ind c params ts t -> form_unboxed Σ0 ind c params (map f ts) (f t).
Proof.
  intros hf [[h1 ->]|[h1 ->]]; [left|right]; split; try assumption; [reflexivity|apply hf].
Qed.

(* The heads of the other values that are not applications *)
Lemma head_coind_same Σ Σ' h : env_same Σ Σ' -> head_coind Σ h -> head_coind Σ' h.
Proof.
  intros he. destruct h; cbn; trivial. rewrite (is_coind_same _ _ _ he). exact id.
Qed.

Section Strip.
  Context (Σ0 : Ast.Env.global_env) (Σ : EEnvMap.GlobalContextMap.t).
  Notation Σd := (EEnvMap.GlobalContextMap.global_decls Σ).
  Notation Σ' := (ERemoveParams.strip_env Σ).
  Notation strip := (ERemoveParams.strip Σ).

  Lemma strip_ector_ok ind c n : ector_ok Σ0 Σd ind c n -> ector_ok Σ0 Σ' ind c 0.
  Proof.
    intros (mdecl & idecl & cdecl & hl & _ & hfin & hars).
    exists (ERemoveParams.strip_inductive_decl mdecl), idecl, cdecl.
    rewrite ERemoveParams.lookup_constructor_strip hl.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact hfin|exact hars].
  Qed.

  Lemma strip_data ind c params ts t :
    form_pars Σ0 Σd ind c params ts t -> form_app Σ0 Σ' ind c params (map strip ts) (strip t).
  Proof.
    intros [hok (pars & hlen & ->)]. split; [exact (strip_ector_ok _ _ _ hok)|].
    destruct hok as (mdecl & idecl & cdecl & hl & hnp & _ & _).
    rewrite ERemoveParams.strip_mkApps //. cbn.
    rewrite (proj1 (lookup_constructor_pars _ _ _ _ _ _ hl)) hnp.
    rewrite map_app skipn_all_app_eq //. rewrite length_map hlen //.
  Qed.

  Lemma strip_head t : headed (head_coind Σd) t -> headed (head_coind Σ') (strip t).
  Proof.
    intros (h & args & -> & hh).
    rewrite ERemoveParams.strip_mkApps; [|exact (head_coind_napp _ _ hh)].
    destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh; try contradiction;
      cbn [EEtaExpanded.construct_viewc].
    3:{ destruct (EGlobalEnv.lookup_inductive_pars Σd (inductive_mind ind));
        (eexists _, _; split; [reflexivity|]); cbn; rewrite ERemoveParams.is_coind_strip //. }
    all: eexists _, _; split; [reflexivity|]; simp strip; cbn; trivial.
  Qed.

  Lemma strip_prim p : strip (EAst.tPrim (prim_val_of_primitive_value p)) =
    EAst.tPrim (prim_val_of_primitive_value p).
  Proof. destruct p as [[] v]; simp strip; reflexivity. Qed.

  Lemma strip_step v0 v :
    vrel Σ0 (form_pars Σ0 Σd) (headed (head_coind Σd)) v0 v ->
    vrel Σ0 (form_app Σ0 Σ') (headed (head_coind Σ')) v0 (strip v).
  Proof.
    apply vrel_step_fun.
    - intros ind c params ts t _ _. apply strip_data.
    - exact strip_prim.
    - exact strip_head.
    - intros d vs. rewrite ERemoveParams.strip_equation_1 ERemoveParams.strip_clause_1_equation_14
        EPrimitive.map_primIn_spec. reflexivity.
  Qed.
End Strip.

(* A function that commutes with applications and keeps the inductive types *)
Lemma app_step_fun Σ0 Σ Σ' (f : EAst.term -> EAst.term) v0 v :
  env_same Σ Σ' ->
  (forall h l, f (EAst.mkApps h l) = EAst.mkApps (f h) (map f l)) ->
  (forall ind c, f (EAst.tConstruct ind c []) = EAst.tConstruct ind c []) ->
  (forall p, f (EAst.tPrim (prim_val_of_primitive_value p)) =
             EAst.tPrim (prim_val_of_primitive_value p)) ->
  (forall h, head_coind Σ h -> head_coind Σ' (f h)) ->
  (forall d vs, f (EAst.tPrim (EPrimitive.prim_array
                  {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) =
     EAst.tPrim (EPrimitive.prim_array
       {| EPrimitive.array_default := f d; EPrimitive.array_value := map f vs |})) ->
  vrel Σ0 (form_app Σ0 Σ) (headed (head_coind Σ)) v0 v ->
  vrel Σ0 (form_app Σ0 Σ') (headed (head_coind Σ')) v0 (f v).
Proof.
  intros he hmk hc hp hh ha. apply vrel_step_fun.
  - intros ind c params ts t _ _. apply form_app_fun; [exact he|]. intros ts'. rewrite hmk hc //.
  - exact hp.
  - apply headed_fun; [intros h l _; apply hmk|exact hh].
  - exact ha.
Qed.

Lemma block_step_fun Σ0 Σ Σ' (f : EAst.term -> EAst.term) v0 v :
  env_same Σ Σ' ->
  (forall h l, f (EAst.mkApps h l) = EAst.mkApps (f h) (map f l)) ->
  (forall ind c ts, f (EAst.tConstruct ind c ts) = EAst.tConstruct ind c (map f ts)) ->
  (forall p, f (EAst.tPrim (prim_val_of_primitive_value p)) =
             EAst.tPrim (prim_val_of_primitive_value p)) ->
  (forall h, head_coind Σ h -> head_coind Σ' (f h)) ->
  (forall d vs, f (EAst.tPrim (EPrimitive.prim_array
                  {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) =
     EAst.tPrim (EPrimitive.prim_array
       {| EPrimitive.array_default := f d; EPrimitive.array_value := map f vs |})) ->
  vrel Σ0 (form_block Σ0 Σ) (headed (head_coind Σ)) v0 v ->
  vrel Σ0 (form_block Σ0 Σ') (headed (head_coind Σ')) v0 (f v).
Proof.
  intros he hmk hc hp hh ha. apply vrel_step_fun.
  - intros ind c params ts t _ _. apply form_block_fun; [exact he|apply hc].
  - exact hp.
  - apply headed_fun; [intros h l _; apply hmk|exact hh].
  - exact ha.
Qed.

Lemma unboxed_step_fun Σ0 (ok ok' : EAst.term -> Prop) (f : EAst.term -> EAst.term) v0 v :
  (forall h l, f (EAst.mkApps h l) = EAst.mkApps (f h) (map f l)) ->
  (forall ind c ts, f (EAst.tConstruct ind c ts) = EAst.tConstruct ind c (map f ts)) ->
  (forall p, f (EAst.tPrim (prim_val_of_primitive_value p)) =
             EAst.tPrim (prim_val_of_primitive_value p)) ->
  (forall h, ok h -> ok' (f h)) ->
  (forall d vs, f (EAst.tPrim (EPrimitive.prim_array
                  {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) =
     EAst.tPrim (EPrimitive.prim_array
       {| EPrimitive.array_default := f d; EPrimitive.array_value := map f vs |})) ->
  vrel Σ0 (form_unboxed Σ0) (headed ok) v0 v -> vrel Σ0 (form_unboxed Σ0) (headed ok') v0 (f v).
Proof.
  intros hmk hc hp hh ha. apply vrel_step_fun.
  - intros ind c params ts t _ _. apply form_unboxed_fun, hc.
  - exact hp.
  - apply headed_fun; [intros h l _; apply hmk|exact hh].
  - exact ha.
Qed.

(** *** Removal of the matches on boxes, inlining of projections and of constants *)

Lemma env_same_remove_match_on_box {efl : EEnvFlags} (Σ : EEnvMap.GlobalContextMap.t) :
  wf_glob (EEnvMap.GlobalContextMap.global_decls Σ) ->
  env_same (EEnvMap.GlobalContextMap.global_decls Σ) (EOptimizePropDiscr.remove_match_on_box_env Σ).
Proof.
  intros wf. apply (env_same_lookup_env (EOptimizePropDiscr.remove_match_on_box_decl Σ));
    [intros kn; exact (EOptimizePropDiscr.lookup_env_remove_match_on_box kn wf)|reflexivity|].
  intros cb. eexists. reflexivity.
Qed.

Lemma remove_match_on_box_step {efl : EEnvFlags} Σ0 (Σ : EEnvMap.GlobalContextMap.t) v0 v :
  wf_glob (EEnvMap.GlobalContextMap.global_decls Σ) ->
  vrel Σ0 (form_app Σ0 (EEnvMap.GlobalContextMap.global_decls Σ))
    (headed (head_coind (EEnvMap.GlobalContextMap.global_decls Σ))) v0 v ->
  vrel Σ0 (form_app Σ0 (EOptimizePropDiscr.remove_match_on_box_env Σ))
    (headed (head_coind (EOptimizePropDiscr.remove_match_on_box_env Σ))) v0
    (EOptimizePropDiscr.remove_match_on_box Σ v).
Proof.
  intros wf. have he := env_same_remove_match_on_box Σ wf.
  apply (app_step_fun _ _ _ _ _ _ he).
  - apply EOptimizePropDiscr.remove_match_on_box_mkApps.
  - reflexivity.
  - intros [[] p]; reflexivity.
  - intros h hh. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh |- *;
      try contradiction; trivial.
    + rewrite (is_coind_same _ _ _ he). exact hh.
  - intros d vs. reflexivity.
Qed.

Lemma env_same_optimize {efl : EEnvFlags} (Σ : EEnvMap.GlobalContextMap.t) :
  wf_glob (EEnvMap.GlobalContextMap.global_decls Σ) ->
  env_same (EEnvMap.GlobalContextMap.global_decls Σ) (EInlineProjections.optimize_env Σ).
Proof.
  intros wf. apply (env_same_lookup_env (EInlineProjections.optimize_decl Σ));
    [intros kn; exact (EInlineProjections.lookup_env_optimize kn wf)|reflexivity|].
  intros cb. eexists. reflexivity.
Qed.

Lemma optimize_step {efl : EEnvFlags} Σ0 (Σ : EEnvMap.GlobalContextMap.t) v0 v :
  wf_glob (EEnvMap.GlobalContextMap.global_decls Σ) ->
  vrel Σ0 (form_app Σ0 (EEnvMap.GlobalContextMap.global_decls Σ))
    (headed (head_coind (EEnvMap.GlobalContextMap.global_decls Σ))) v0 v ->
  vrel Σ0 (form_app Σ0 (EInlineProjections.optimize_env Σ))
    (headed (head_coind (EInlineProjections.optimize_env Σ))) v0
    (EInlineProjections.optimize Σ v).
Proof.
  intros wf. have he := env_same_optimize Σ wf.
  apply (app_step_fun _ _ _ _ _ _ he).
  - apply EInlineProjections.optimize_mkApps.
  - reflexivity.
  - intros [[] p]; reflexivity.
  - intros h hh. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh |- *;
      try contradiction; trivial.
    + rewrite (is_coind_same _ _ _ he). exact hh.
  - intros d vs. reflexivity.
Qed.

Lemma inline_step Σ0 Σ Σ' inls v0 v :
  env_same Σ Σ' ->
  vrel Σ0 (form_block Σ0 Σ) (headed (head_coind Σ)) v0 v ->
  vrel Σ0 (form_block Σ0 Σ') (headed (head_coind Σ')) v0 (EInlining.inline inls v).
Proof.
  intros he. apply (block_step_fun _ _ _ _ _ _ he).
  - apply EInlining.inline_mkApps.
  - reflexivity.
  - intros [[] p]; reflexivity.
  - intros h hh. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh |- *;
      try contradiction; trivial.
    + rewrite (is_coind_same _ _ _ he). exact hh.
  - intros d vs. reflexivity.
Qed.

(* After unboxing *)
Lemma inline_unboxed_step Σ0 inls v0 v :
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v ->
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 (EInlining.inline inls v).
Proof.
  apply unboxed_step_fun.
  - apply EInlining.inline_mkApps.
  - reflexivity.
  - intros [[] p]; reflexivity.
  - intros h hh. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh |- *;
      try contradiction; trivial.
  - intros d vs. reflexivity.
Qed.

(** *** Constructors as blocks *)

Lemma chop_all {A} (l : list A) n : n = #|l| -> chop n l = (l, []).
Proof. intros ->. have := @chop_n_app A l [] #|l| eq_refl. rewrite app_nil_r //. Qed.

Section Blocks.
  Context (Σ0 : Ast.Env.global_env) (Σ : EEnvMap.GlobalContextMap.t).
  Notation Σd := (EEnvMap.GlobalContextMap.global_decls Σ).
  Notation Σ' := (EConstructorsAsBlocks.transform_blocks_env Σ).
  Notation tb := (EConstructorsAsBlocks.transform_blocks Σ).

  Lemma env_same_blocks : env_same Σd Σ'.
  Proof.
    apply (env_same_lookup_env (EConstructorsAsBlocks.transform_blocks_decl Σ));
      [intros kn; apply EConstructorsAsBlocks.lookup_env_transform_blocks|reflexivity|].
    intros cb. eexists. reflexivity.
  Qed.

  Lemma blocks_data ind c params ts t :
    nth_error (ind_arities Σ0 ind) c = Some #|ts| ->
    form_app Σ0 Σd ind c params ts t -> form_block Σ0 Σ' ind c params (map tb ts) (tb t).
  Proof.
    intros hnth [hok ->]. split; [exact (ector_ok_same _ _ _ _ _ _ env_same_blocks hok)|].
    destruct hok as (mdecl & idecl & cdecl & hl & hnp & _ & hars).
    destruct (lookup_constructor_inv _ _ _ _ _ _ hl) as (m & _ & _ & _ & hcd).
    have hna : EAst.cstr_nargs cdecl = #|ts|.
    { rewrite -hars nth_error_map hcd in hnth. now injection hnth. }
    rewrite EConstructorsAsBlocks.transform_blocks_decompose EAstUtils.decompose_app_mkApps //.
    cbn [EEtaExpanded.construct_viewc].
    rewrite (proj2 (lookup_constructor_pars _ _ _ _ _ _ hl)) hna chop_all;
      [reflexivity|now rewrite length_map].
  Qed.

  Lemma blocks_head t : headed (head_coind Σd) t -> headed (head_coind Σ') (tb t).
  Proof.
    intros (h & args & -> & hh).
    rewrite EConstructorsAsBlocks.transform_blocks_decompose EAstUtils.decompose_app_mkApps;
      [|exact (head_coind_napp _ _ hh)].
    destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh; try contradiction;
      cbn [EEtaExpanded.construct_viewc].
    3:{ have hco : EGlobalEnv.is_coind Σ' (inductive_mind ind) by
          rewrite (is_coind_same _ _ _ env_same_blocks); exact hh.
        destruct (EGlobalEnv.lookup_constructor_pars_args Σd ind n) as [[np na]|].
        - destruct (chop na (map tb args)) as [args1 rest].
          eexists _, _. split; [reflexivity|exact hco].
        - exists (EAst.tConstruct ind n (map tb args)), []. split; [reflexivity|exact hco]. }
    all: eexists _, _; split; [reflexivity|]; simp transform_blocks; cbn; trivial.
  Qed.

  Lemma blocks_prim p : tb (EAst.tPrim (prim_val_of_primitive_value p)) =
    EAst.tPrim (prim_val_of_primitive_value p).
  Proof. destruct p as [[] v]; simp transform_blocks; reflexivity. Qed.

  Lemma blocks_step v0 v :
    vrel Σ0 (form_app Σ0 Σd) (headed (head_coind Σd)) v0 v ->
    vrel Σ0 (form_block Σ0 Σ') (headed (head_coind Σ')) v0 (tb v).
  Proof.
    apply vrel_step_fun.
    - intros ind c params ts t _ hnth. now apply blocks_data.
    - exact blocks_prim.
    - exact blocks_head.
    - intros d vs. rewrite EConstructorsAsBlocks.transform_blocks_equation_1
        EConstructorsAsBlocks.transform_blocks_clause_1_equation_14 EPrimitive.map_primIn_spec.
      reflexivity.
Qed.
End Blocks.

(** *** Unboxing *)

Section Unbox.
  Context (Σ0 : Ast.Env.global_env) (Σ : EEnvMap.GlobalContextMap.t).
  Notation Σd := (EEnvMap.GlobalContextMap.global_decls Σ).
  Notation ub := (EUnboxing.unbox Σ).

  Lemma is_unboxable_eq ind c :
    EUnboxing.is_unboxable Σ ind c = ErasureFirstorder.is_unboxable_ctor Σd ind c.
  Proof.
    destruct c; simp is_unboxable => //=. rewrite EEnvMap.GlobalContextMap.lookup_constructor_spec.
    destruct EGlobalEnv.lookup_constructor as [[[]]|] => //.
  Qed.

  (* A type is unboxed when it has a single constructor with a single argument *)
  Lemma unboxable_arities idecl cdecl c :
    nth_error (EAst.ind_ctors idecl) c = Some cdecl ->
    (match c with 0 => EUnboxing.unboxable idecl cdecl | S _ => false end) = true <->
    map EAst.cstr_nargs (EAst.ind_ctors idecl) = [1].
  Proof.
    intros hcd. rewrite /EUnboxing.unboxable. split.
    - destruct c; [|discriminate]. move/andP => [h1 h2].
      apply ReflectEq.eqb_eq in h1, h2.
      destruct (EAst.ind_ctors idecl) as [|cd [|cd' cds]]; cbn in h1, hcd; try discriminate.
      injection hcd as ->. cbn. rewrite h2. reflexivity.
    - intros h. destruct (EAst.ind_ctors idecl) as [|cd [|cd' cds]]; cbn in h; try discriminate.
      injection h as h. destruct c as [|c]; cbn in hcd; [|destruct c; discriminate].
      injection hcd as ->. rewrite h. apply/andP; split; apply ReflectEq.eqb_refl.
  Qed.

  Lemma is_unboxable_arities ind c mdecl idecl cdecl :
    EGlobalEnv.lookup_constructor Σd ind c = Some (mdecl, idecl, cdecl) ->
    EUnboxing.is_unboxable Σ ind c = true <->
      map EAst.cstr_nargs (EAst.ind_ctors idecl) = [1].
  Proof.
    intros hl. destruct (lookup_constructor_inv _ _ _ _ _ _ hl) as (m & hle & <- & hb & hcd).
    rewrite is_unboxable_eq -(unboxable_arities _ _ _ hcd). destruct c as [|c]; [|reflexivity].
    cbn. rewrite hl. reflexivity.
  Qed.

  Lemma unbox_data ind c params ts t :
    nth_error (ind_arities Σ0 ind) c = Some #|ts| ->
    form_block Σ0 Σd ind c params ts t -> form_unboxed Σ0 ind c params (map ub ts) (ub t).
  Proof.
    intros hnth [hok ->].
    destruct hok as (mdecl & idecl & cdecl & hl & _ & _ & hars).
    have hu := is_unboxable_arities _ _ _ _ _ hl. rewrite hars in hu.
    simp unbox.
    destruct (PCUICSafeReduce.inspect (EUnboxing.is_unboxable Σ ind c)) as [[] hunb].
    - have h1 : ind_arities Σ0 ind = [1] by apply hu.
      rewrite h1 in hnth. destruct c as [|[|c]]; cbn in hnth; try discriminate.
      injection hnth as hlen. destruct ts as [|a [|a' ts]]; cbn in hlen; try discriminate.
      simp unbox. left. split; [exact h1|reflexivity].
    - have h1 : ind_arities Σ0 ind <> [1] by (intros h; apply hu in h; congruence).
      simp unbox. right. split; [exact h1|reflexivity].
  Qed.

  Lemma unbox_head h : head_lazy h -> head_lazy (ub h).
  Proof.
    destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn; try contradiction;
      simp unbox; cbn; trivial.
  Qed.

  Lemma unbox_prim p : ub (EAst.tPrim (prim_val_of_primitive_value p)) =
    EAst.tPrim (prim_val_of_primitive_value p).
  Proof. destruct p as [[] v]; simp unbox; reflexivity. Qed.

  Lemma unbox_step v0 v :
    vrel Σ0 (form_block Σ0 Σd) (headed head_lazy) v0 v ->
    vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 (ub v).
  Proof.
    apply vrel_step_fun.
    - intros ind c params ts t _ hnth. now apply unbox_data.
    - exact unbox_prim.
    - apply headed_fun; [intros h l _; apply EUnboxing.unbox_mkApps|exact unbox_head].
      - intros d vs. simp unbox. reflexivity.
Qed.
End Unbox.

(** *** Coinductive types to lazy inductive types *)

Lemma mkApps_nonnil_isApp f args : args <> [] -> EAst.isApp (EAst.mkApps f args).
Proof.
  intros hne. destruct args as [|a args] using rev_case; [congruence|].
  rewrite EAstUtils.mkApps_app. reflexivity.
Qed.

Lemma wrap_lazy_head n t : head_lazy (ECoInductiveToInductive.wrap_lazy n t).
Proof. destruct n as [|n]; [exact I|destruct t; exact I]. Qed.

Section Coind.
  Context {wfl : EWcbvEval.WcbvFlags}.
  Context (Σ0 : Ast.Env.global_env) (Σ Σ' : EAst.global_declarations).
  Context (hs : env_step ECoInductiveToInductive.trans_inductive_decl Σ Σ').
  Notation crel := (ECoInductiveToInductive.crel Σ Σ').

  Ltac cofix_app_absurd :=
    match goal with
    | c : ECoInductiveToInductive.cofix_app_rel _ _ _ _ _ |- _ =>
      let e := fresh in let hne := fresh in
      destruct c as [? ? ? ? ? ? e _ _ _ hne _ _ _ _ _ _];
      exfalso; apply (f_equal EAst.isApp) in e; rewrite (mkApps_nonnil_isApp _ _ hne) in e;
      discriminate
    end.

  Lemma ector_ok_coind ind c n : ector_ok Σ0 Σ ind c n -> ector_ok Σ0 Σ' ind c n.
  Proof.
    apply (ector_ok_step Σ0 _ id _ _ _ _ _ hs). intros m.
    split; [reflexivity|]. split; [reflexivity|]. cbn. destruct (EAst.ind_finite m); congruence.
  Qed.

  Lemma coind_data ind c params ts t t' :
    form_block Σ0 Σ ind c params ts t -> ∥ crel t t' ∥ ->
    exists ts', form_block Σ0 Σ' ind c params ts' t' /\ Forall2 (fun a b => ∥ crel a b ∥) ts ts'.
  Proof.
    intros [hok ->] [h]. have hco := ector_not_coind _ _ _ _ _ hok.
    depelim h; try congruence; try cofix_app_absurd.
    exists args'. split; [split; [exact (ector_ok_coind _ _ _ hok)|reflexivity]|].
    clear -a. induction a; constructor; [now sq|exact IHa].
  Qed.

  Lemma coind_prim p t' :
    ∥ crel (EAst.tPrim (prim_val_of_primitive_value p)) t' ∥ ->
    t' = EAst.tPrim (prim_val_of_primitive_value p).
  Proof.
    intros [h]. destruct p as [[] v]; cbn in h |- *; depelim h; try cofix_app_absurd;
      match goal with h : EPrimitive.prim_rel _ _ _ |- _ => depelim h end; reflexivity.
  Qed.

  Lemma coind_head_napp h t' : head_coind Σ h -> crel h t' -> headed head_lazy t'.
  Proof.
    intros hh hr. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |];
      cbn in hh; try contradiction; depelim hr; try cofix_app_absurd; try congruence.
    all: try (eexists _, []; split; [reflexivity|exact I]).
  Qed.

  Lemma coind_head t t' : headed (head_coind Σ) t -> ∥ crel t t' ∥ -> headed head_lazy t'.
  Proof.
    intros (h & args & -> & hh) [hr]. revert t' hr.
    induction args as [|a args IH] using rev_ind; intros t' hr.
    - exact (coind_head_napp _ _ hh hr).
    - rewrite EAstUtils.mkApps_app in hr. cbn in hr. depelim hr.
      + destruct (IH _ hr1) as (h' & args' & -> & hh').
        exists h', (args' ++ [a']). rewrite EAstUtils.mkApps_app. split; [reflexivity|exact hh'].
      + match goal with c : ECoInductiveToInductive.cofix_app_rel _ _ _ _ _ |- _ =>
          destruct c as [? ? ? ? ? ? _ -> _ _ _ _ _ _ _ _ _] end.
        eexists _, []. split; [reflexivity|apply wrap_lazy_head].
  Qed.

  Lemma coind_array d vs t' :
    ∥ crel (EAst.tPrim (EPrimitive.prim_array
             {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) t' ∥ ->
    exists d' vs', t' = (EAst.tPrim (EPrimitive.prim_array
             {| EPrimitive.array_default := d'; EPrimitive.array_value := vs' |})) /\
      ∥ crel d d' ∥ /\ Forall2 (fun a b => ∥ crel a b ∥) vs vs'.
  Proof.
    intros [h]. depelim h; try cofix_app_absurd.
    match goal with h : EPrimitive.prim_rel _ _ _ |- _ => depelim h end.
    match goal with a' : EPrimitive.array_model _ |- _ => destruct a' as [d' vs'] end; cbn in *.
    do 2 eexists. split; [reflexivity|]. split; [now sq|].
    match goal with a : All2 _ _ _ |- _ => clear -a; induction a end;
      constructor; [now sq|assumption].
  Qed.

  Lemma coind_step v0 v v' :
    vrel Σ0 (form_block Σ0 Σ) (headed (head_coind Σ)) v0 v -> ∥ crel v v' ∥ ->
    vrel Σ0 (form_block Σ0 Σ') (headed head_lazy) v0 v'.
  Proof.
    intros h hr.
    exact (vrel_step _ _ _ _ _ (fun t t' => ∥ crel t t' ∥)
      (fun ind c params ts t t' _ _ => coind_data ind c params ts t t') coind_prim coind_head
      coind_array v0 v h v' hr).
  Qed.
End Coind.

(** *** Pushing the forces *)

Section Force.
  Context (Σ0 : Ast.Env.global_env) (Σ Σ' : EAst.global_declarations) (he : env_same Σ Σ').
  Notation frel := EPushForce.frel.

  Lemma force_data ind c params ts t t' :
    form_block Σ0 Σ ind c params ts t -> ∥ frel t t' ∥ ->
    exists ts', form_block Σ0 Σ' ind c params ts' t' /\ Forall2 (fun a b => ∥ frel a b ∥) ts ts'.
  Proof.
    intros [hok ->] [h]. depelim h.
    exists args'. split; [split; [exact (ector_ok_same _ _ _ _ _ _ he hok)|reflexivity]|].
    clear -a. induction a; constructor; [now sq|exact IHa].
  Qed.

  Lemma force_prim p t' :
    ∥ frel (EAst.tPrim (prim_val_of_primitive_value p)) t' ∥ ->
    t' = EAst.tPrim (prim_val_of_primitive_value p).
  Proof.
    intros [h]. destruct p as [[] v]; cbn in h |- *; depelim h;
      match goal with h : EPrimitive.prim_rel _ _ _ |- _ => depelim h end; reflexivity.
  Qed.

  Lemma force_head t t' : headed head_lazy t -> ∥ frel t t' ∥ -> headed head_lazy t'.
  Proof.
    intros (h & args & -> & hh) [hr]. revert t' hr.
    induction args as [|a args IH] using rev_ind; intros t' hr.
    - destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh;
        try contradiction; depelim hr.
      all: try (eexists _, []; split; [reflexivity|exact I]).
    - rewrite EAstUtils.mkApps_app in hr. cbn in hr. depelim hr.
      destruct (IH _ hr1) as (h' & args' & -> & hh').
      exists h', (args' ++ [a']). rewrite EAstUtils.mkApps_app. split; [reflexivity|exact hh'].
  Qed.

  Lemma force_array d vs t' :
    ∥ frel (EAst.tPrim (EPrimitive.prim_array
             {| EPrimitive.array_default := d; EPrimitive.array_value := vs |})) t' ∥ ->
    exists d' vs', t' = (EAst.tPrim (EPrimitive.prim_array
             {| EPrimitive.array_default := d'; EPrimitive.array_value := vs' |})) /\
      ∥ frel d d' ∥ /\ Forall2 (fun a b => ∥ frel a b ∥) vs vs'.
  Proof.
    intros [h]. depelim h.
    match goal with h : EPrimitive.prim_rel _ _ _ |- _ => depelim h end.
    match goal with a' : EPrimitive.array_model _ |- _ => destruct a' as [d' vs'] end; cbn in *.
    do 2 eexists. split; [reflexivity|]. split; [now sq|].
    match goal with a : All2 _ _ _ |- _ => clear -a; induction a end;
      constructor; [now sq|assumption].
  Qed.

  Lemma force_step v0 v v' :
    vrel Σ0 (form_block Σ0 Σ) (headed head_lazy) v0 v -> ∥ frel v v' ∥ ->
    vrel Σ0 (form_block Σ0 Σ') (headed head_lazy) v0 v'.
  Proof.
    intros h hr.
    exact (vrel_step _ _ _ _ _ (fun t t' => ∥ frel t t' ∥)
      (fun ind c params ts t t' _ _ => force_data ind c params ts t t') force_prim force_head
      force_array v0 v h v' hr).
  Qed.
End Force.

(** *** Constants to values, lazy values and boxes to functions *)

Lemma consts_to_values_step Σ0 v0 v :
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v ->
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 (EConstantsToValues.consts_to_values v).
Proof.
  apply unboxed_step_fun.
  - apply EConstantsToValues.consts_to_values_mkApps.
  - reflexivity.
  - intros [[] p]; reflexivity.
  - intros h hh. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh |- *;
      try contradiction; trivial.
  - intros d vs. simp consts_to_values. reflexivity.
Qed.

Lemma implement_lazy_force_step Σ0 v0 v :
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v ->
  vrel Σ0 (form_unboxed Σ0) (headed head_box) v0 (EImplementLazyForce.implement_lazy_force v).
Proof.
  apply unboxed_step_fun.
  - apply EImplementLazyForce.implement_lazy_force_mkApps.
  - intros ind c ts. simp implement_lazy_force. rewrite ?map_InP_spec //.
  - intros [[] p]; simp implement_lazy_force; reflexivity.
  - intros h hh. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh;
      try contradiction; simp implement_lazy_force; cbn; trivial.
  - intros d vs. simp implement_lazy_force. rewrite ?map_InP_spec //.
Qed.

Lemma implement_box_step Σ0 v0 v :
  vrel Σ0 (form_unboxed Σ0) (headed head_box) v0 v ->
  vrel Σ0 (form_unboxed Σ0) (headed head_fun) v0 (EImplementBox.implement_box v).
Proof.
  apply unboxed_step_fun.
  - apply EImplementBox.implement_box_mkApps.
  - intros ind c ts. simp implement_box. rewrite ?map_InP_spec //.
  - intros [[] p]; simp implement_box; reflexivity.
  - intros h hh. destruct h as [| | | | | | | |ind n block_args| | | | |prim| |]; cbn in hh;
      try contradiction; simp implement_box; cbn; trivial.
  - intros d vs. simp implement_box. rewrite ?map_InP_spec //.
Qed.

(** *** β-reduction *)

From MetaRocq.Erasure.Optimizations Require ESpecRel EBetaCorrect.

(* [Gv] relates values with the same spine *)
Lemma Gv_mkApps_inv Σ Σ' h args w :
  ~~ EAst.isApp h -> ESpecRel.Gv Σ Σ' (EAst.mkApps h args) w ->
  exists h' args', w = EAst.mkApps h' args' /\ ESpecRel.Gv Σ Σ' h h' /\
    Forall2 (ESpecRel.Gv Σ Σ') args args'.
Proof.
  intros hna. revert w. induction args as [|a args IH] using rev_ind; intros w hv.
  - exists w, []. split; [reflexivity|]. split; [exact hv|constructor].
  - rewrite EAstUtils.mkApps_app in hv. cbn in hv.
    inversion hv as [| | | | | | | | | |f f' a0 a' hf ha]; subst.
    destruct (IH _ hf) as (h' & args' & -> & hh & hargs).
    exists h', (args' ++ [a']). split; [now rewrite EAstUtils.mkApps_app|].
    split; [exact hh|]. apply Forall2_app; [exact hargs|now constructor].
Qed.

Lemma betared_step Σ0 Σ Σ' v0 v v' :
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v -> ESpecRel.Gv Σ Σ' v v' ->
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v'.
Proof.
  intros h hv.
  apply (vrel_step Σ0 (form_unboxed Σ0) _ (headed head_lazy) _ (ESpecRel.Gv Σ Σ')) with v;
    [| | | |exact h|exact hv].
  - intros ind c params ts t t' _ _ [[ha ->]|[ha ->]] hs.
    + exists [t']. split; [left; split; [exact ha|reflexivity]|]. now constructor.
    + inversion hs; subst. exists args'. split; [right; split; [exact ha|reflexivity]|assumption].
  - intros [[] p] t' hs; cbn in hs |- *; now inversion hs.
  - intros t t' (h0 & args & -> & hh) hs.
    apply Gv_mkApps_inv in hs as (h' & args' & -> & hh' & _);
      [|destruct h0; cbn in hh |- *; easy].
    exists h', args'. split; [reflexivity|].
    destruct h0; cbn in hh; try contradiction; inversion hh'; subst; cbn; trivial.
  - intros d vs t' hs. depelim hs. do 2 eexists. split; [reflexivity|]. now split.
Qed.

(* The specialization of instances: a chain of [Gv] steps *)
Lemma gchain_unboxed_step Σ0 v0 p p' v v' :
  ESpecRel.gchain p p' v v' ->
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v ->
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v'.
Proof.
  induction 1 as [|p p' p'' v v' v'' _ hv _ IH]; intros h; [exact h|].
  apply IH. exact (betared_step Σ0 _ _ v0 v v' h hv).
Qed.

(** *** The λ□ simplifications and the lifting of constants *)

From MetaRocq.Erasure.Optimizations Require EOptimizationsShape.

Lemma vshape_step Σ0 v0 v v' :
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v -> EOptimizationsShape.vshape v v' ->
  vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v'.
Proof.
  intros h hv.
  apply (vrel_step Σ0 (form_unboxed Σ0) _ (headed head_lazy) _ EOptimizationsShape.vshape) with v;
    [| | | |exact h|exact hv].
  - intros ind c params ts t t' _ _ [[ha ->]|[ha ->]] hs.
    + exists [t']. split; [left; split; [exact ha|reflexivity]|]. now constructor.
    + inversion hs; subst.
      * exists ts. split; [right; split; [exact ha|reflexivity]|].
        clear. induction ts; constructor; [apply EOptimizationsShape.vshape_refl|assumption].
      * match goal with H : Forall2 _ ts ?l |- _ =>
          exists l; split; [right; split; [exact ha|reflexivity]|exact H] end.
      * match goal with H : context [EOptimizationsShape.same_head_kind] |- _ =>
          cbn in H; discriminate H end.
  - intros [[] p] t' hs; inversion hs; subst; trivial;
      match goal with H : context [EOptimizationsShape.same_head_kind] |- _ =>
        exfalso; revert H; cbn; destruct (EAstUtils.head t') => // end.
  - intros t t' (h0 & args & -> & hh) hs.
    have hna : ~~ EAst.isApp h0 by destruct h0; cbn in hh |- *; easy.
    inversion hs; subst.
    + exists h0, args. split; [reflexivity|exact hh].
    + match goal with E : EAst.tConstruct _ _ _ = EAst.mkApps h0 args |- _ =>
        have E' := f_equal EAstUtils.head (eq_sym E) end.
      rewrite EAstUtils.head_mkApps_nApp // in E'. cbn in E'. subst h0. contradiction.
    + match goal with H : context [EOptimizationsShape.same_head_kind] |- _ =>
        rename H into hk end.
      rewrite EAstUtils.head_mkApps_nApp // in hk.
      exists (EAstUtils.head t'), (EAstUtils.spine t').
      split; [now rewrite EAstUtils.mkApps_head_spine|].
      destruct h0; cbn in hh; try contradiction; destruct (EAstUtils.head t'); cbn in hk |- *;
        try discriminate; trivial.
    + match goal with E : EAst.tPrim _ = EAst.mkApps h0 args |- _ =>
        have E' := f_equal EAstUtils.head (eq_sym E) end.
      rewrite EAstUtils.head_mkApps_nApp // in E'. cbn in E'. subst h0. contradiction.
  - intros d vs t' hs. depelim hs.
    + do 2 eexists. split; [reflexivity|]. split; [apply EOptimizationsShape.vshape_refl|].
      clear. induction vs; constructor; [apply EOptimizationsShape.vshape_refl|assumption].
    + match goal with H : context [EOptimizationsShape.same_head_kind] |- _ =>
        cbn in H; destruct (EAstUtils.head t'); discriminate H end.
    + do 2 eexists. split; [reflexivity|]. now split.
Qed.

(** ** The reordering of constructors *)

(** An inductive mapping reorders the constructors of the erased program
    ([EReorderCstrs.reorder]): the values that follow are related to the Rocq value reordered
    in the same way ([reorder_term], [reorder_genv]). *)

Lemma reorder_list_nil {A} tags : EReorderCstrs.reorder_list tags (@nil A) = [].
Proof.
  rewrite /EReorderCstrs.reorder_list /EReorderCstrs.reorder_list_opt. case: tags => [|t tags] //=.
  by rewrite nth_error_nil.
Qed.

Lemma ind_arities_reorder m Σ ind :
  ind_arities (reorder_genv m Σ) ind =
  match EReorderCstrs.lookup_inductive_assoc m ind with
  | Some (_, tags) => EReorderCstrs.reorder_list tags (ind_arities Σ ind)
  | None => ind_arities Σ ind
  end.
Proof.
  destruct ind as [kn i].
  rewrite /ind_arities lookup_env_reorder /=.
  destruct Ast.Env.lookup_env as [[|mib]|] => /=;
    try by destruct EReorderCstrs.lookup_inductive_assoc as [[? ?]|]; rewrite ?reorder_list_nil.
  rewrite nth_error_mapi. destruct nth_error as [oib|] => /=;
    [|by destruct EReorderCstrs.lookup_inductive_assoc as [[? ?]|]; rewrite ?reorder_list_nil].
  rewrite /reorder_one_ind. destruct EReorderCstrs.lookup_inductive_assoc as [[? tags]|] => //=.
  by rewrite map_reorder_list.
Qed.

Lemma nth_ind_arities_reorder m Σ ind c :
  Erasure.wf_template_inductives_mapping Σ m ->
  nth_error (ind_arities (reorder_genv m Σ) ind) (EReorderCstrs.lookup_constructor_ordinal m ind c) =
  nth_error (ind_arities Σ ind) c.
Proof.
  move=> hwf. rewrite ind_arities_reorder.
  have -> : EReorderCstrs.lookup_constructor_ordinal m ind c =
    match EReorderCstrs.lookup_inductive_assoc m ind with
    | Some (_, tags) => match EReorderCstrs.new_tag tags c with Some c' => c' | None => c end
    | None => c
    end.
  { rewrite /EReorderCstrs.lookup_constructor_ordinal /EReorderCstrs.lookup_constructor_mapping.
    destruct EReorderCstrs.lookup_inductive_assoc as [[? tags]|] => //; cbn; by destruct EReorderCstrs.new_tag. }
  destruct (EReorderCstrs.lookup_inductive_assoc m ind) as [[na tags]|] eqn:hl => //.
  destruct (Ast.lookup_inductive Σ ind) as [[mib oib]|] eqn:hli.
  - have hwt := lookup_inductive_assoc_wf_template _ _ _ _ _ _ _ hwf hl hli.
    have -> : ind_arities Σ ind = map Ast.Env.cstr_arity (Ast.Env.ind_ctors oib).
    { move: hli. rewrite /ind_arities /Ast.lookup_inductive /Ast.lookup_inductive_gen
        /Ast.lookup_minductive_gen.
      destruct Ast.Env.lookup_env as [[|mib']|] => //. destruct nth_error => //.
      by move=> [= _ ->]. }
    apply nth_error_reorder_ordinal. by rewrite length_map.
  - have -> : ind_arities Σ ind = [].
    { move: hli. rewrite /ind_arities /Ast.lookup_inductive /Ast.lookup_inductive_gen
        /Ast.lookup_minductive_gen.
      destruct Ast.Env.lookup_env as [[|mib']|] => //. by destruct nth_error. }
    by rewrite reorder_list_nil !nth_error_nil.
Qed.

Lemma ind_univ_reorder m kn i oib :
  Ast.Env.ind_univ (reorder_one_ind m kn i oib) = Ast.Env.ind_univ oib.
Proof. rewrite /reorder_one_ind. by destruct EReorderCstrs.lookup_inductive_assoc as [[]|]. Qed.

Lemma data_inductive_reorder m Σ ind n :
  data_inductive (reorder_genv m Σ) ind n <-> data_inductive Σ ind n.
Proof.
  rewrite /data_inductive lookup_env_reorder.
  destruct Ast.Env.lookup_env as [[|mib]|] => /=.
  1,3: by split => -[? [? [h _]]].
  split.
  - move=> [mdecl [idecl [[= <-] [hn [hf [hu hp]]]]]].
    move: hn => /=. rewrite nth_error_mapi.
    destruct nth_error as [oib|] eqn:hn => //= [[= hi]].
    subst idecl. exists mib, oib. rewrite ind_univ_reorder in hu. by repeat split.
  - move=> [mdecl [idecl [[= <-] [hn [hf [hu hp]]]]]].
    exists (reorder_mind m (inductive_mind ind) mib),
      (reorder_one_ind m (inductive_mind ind) (inductive_ind ind) idecl).
    rewrite /= nth_error_mapi hn ind_univ_reorder. by repeat split.
Qed.

Lemma template_prim_reorder m v : template_prim (reorder_term m v) = template_prim v.
Proof. by destruct v. Qed.

Lemma data_value_reorder m Σ v :
  Erasure.wf_template_inductives_mapping Σ m ->
  data_value (reorder_genv m Σ) (reorder_term m v) -> data_value Σ v.
Proof.
  move=> hwf [ind [c' [u [params' [args' [e [hd ha]]]]]]].
  have [c [params [args [ev [ec [hp ha']]]]]] :
    exists c params args, v = Ast.mkApps (Ast.tConstruct ind c u) (params ++ args) /\
      c' = EReorderCstrs.lookup_constructor_ordinal m ind c /\
      map (reorder_term m) params = params' /\ map (reorder_term m) args = args'.
  { move: e. destruct (params' ++ args') as [|a l] eqn:hpa; destruct v => /= e;
      try discriminate e.
    - injection e as e1 e2 e3. subst. destruct (app_eq_nil _ _ hpa) as [-> ->].
      by exists idx, [], [].
    - injection e as ef el.
      destruct (reorder_term_construct_inv _ _ _ _ _ ef) as [c [-> ->]].
      rewrite -hpa in el.
      destruct (map_eq_app _ _ _ _ el) as [ps [as_ [-> [hp ha']]]].
      exists c, ps, as_. split; [|done].
      destruct (ps ++ as_) as [|x xs] eqn:hx => //.
      move: hpa. rewrite -hp -ha' -map_app hx /= => h. discriminate h. }
  subst v c' params' args'.
  exists ind, c, u, params, args. split => //.
  rewrite !length_map in hd ha. split; [by apply data_inductive_reorder in hd|].
  by rewrite -(nth_ind_arities_reorder m Σ ind c hwf).
Qed.

Lemma reorder_prim m p :
  EReorderCstrs.reorder m (EAst.tPrim (prim_val_of_primitive_value p)) =
  EAst.tPrim (prim_val_of_primitive_value p).
Proof. by destruct p as [[] x]. Qed.

Lemma headed_coind_reorder m Σe t :
  headed (head_coind Σe) t ->
  headed (head_coind (EReorderCstrs.reorder_env m Σe)) (EReorderCstrs.reorder m t).
Proof.
  move=> [h [args [-> hh]]].
  exists (EReorderCstrs.reorder m h), (map (EReorderCstrs.reorder m) args).
  split; [exact (EReorderCstrs.optimize_mkApps m h args)|].
  destruct h => //=; cbn in hh |- *.
  by rewrite EReorderCstrs.is_coind_reorder.
Qed.

(* The step of the reordering of constructors *)
Lemma reorder_step m Σ0 (Σe : EAst.global_declarations) v0 v :
  Erasure.wf_template_inductives_mapping Σ0 m ->
  EReorderCstrs.wf_inductives_mapping Σe m ->
  vrel Σ0 (form_pars Σ0 Σe) (headed (head_coind Σe)) v0 v ->
  vrel (reorder_genv m Σ0) (form_pars (reorder_genv m Σ0) (EReorderCstrs.reorder_env m Σe))
    (headed (head_coind (EReorderCstrs.reorder_env m Σe)))
    (reorder_term m v0) (EReorderCstrs.reorder m v).
Proof.
  move=> hwt hwe.
  apply (vrel_ind' Σ0 (form_pars Σ0 Σe) (headed (head_coind Σe)) (fun v0 v =>
    vrel (reorder_genv m Σ0) (form_pars (reorder_genv m Σ0) (EReorderCstrs.reorder_env m Σe))
      (headed (head_coind (EReorderCstrs.reorder_env m Σe)))
      (reorder_term m v0) (EReorderCstrs.reorder m v))).
  - intros ind c u params args ts t hd ha hargs IH [hok [pars [hlen ->]]].
    rewrite reorder_term_mkApps /= map_app.
    apply vrel_data with (ts := map (EReorderCstrs.reorder m) ts).
    + rewrite length_map. by apply data_inductive_reorder.
    + by rewrite length_map nth_ind_arities_reorder.
    + clear -IH. induction IH; constructor; auto.
    + split.
      * destruct hok as [mdecl [idecl [cdecl [hl [hnp [hfin har]]]]]].
        have := EReorderCstrs.lookup_constructor_reorder Σe m hwe ind c.
        rewrite hl /= => hl'.
        do 3 eexists. split; [exact (eq_sym hl')|].
        split; [by rewrite length_map|]. split; [exact hfin|].
        rewrite ind_arities_reorder -har /EReorderCstrs.reorder_one_ind.
        destruct ind as [kn i].
        destruct EReorderCstrs.lookup_inductive_assoc as [[? tags]|] => //=.
        by rewrite map_reorder_list.
      * exists (map (EReorderCstrs.reorder m) pars). split; [by rewrite !length_map|].
        by rewrite EReorderCstrs.optimize_mkApps map_app.
  - intros v' p hp. rewrite reorder_prim. apply vrel_prim. by rewrite template_prim_reorder.
  - intros v' t hnd hnp ho. apply vrel_other.
    + move=> h. exact (hnd (data_value_reorder _ _ _ hwt h)).
    + by rewrite template_prim_reorder.
    + exact (headed_coind_reorder m Σe t ho).
  - intros u vs def ty def' vs' _ IHd _ IHvs. cbn.
    apply vrel_array; [exact IHd|]. clear -IHvs. induction IHvs; constructor; auto.
Qed.

(** ** The passes on programs *)

From MetaRocq.ErasurePlugin.transforms Require RebuildWfEnv GuardedToUnguardedFix RemoveParams
  RemoveMatchOnBox InlineProjections ConstructorsAsBlocks Inlining CoInductiveToInductive PushForce
  ReorderCstrs Unboxing ConstsToValues ImplementLazyForce ImplementBox.

Section Passes.
  Context (Σ0 : Ast.Env.global_env) (v0 : Ast.term).

  (* The stages, by the environment of the pass *)
  Definition st_pars Σ v := vrel Σ0 (form_pars Σ0 Σ) (headed (head_coind Σ)) v0 v.
  Definition st_app Σ v := vrel Σ0 (form_app Σ0 Σ) (headed (head_coind Σ)) v0 v.
  Definition st_block Σ v := vrel Σ0 (form_block Σ0 Σ) (headed (head_coind Σ)) v0 v.
  Definition st_lazy Σ v := vrel Σ0 (form_block Σ0 Σ) (headed head_lazy) v0 v.
  Definition st_unboxed (v : EAst.term) := vrel Σ0 (form_unboxed Σ0) (headed head_lazy) v0 v.
  Definition st_box (v : EAst.term) := vrel Σ0 (form_unboxed Σ0) (headed head_box) v0 v.
  Definition st_fun (v : EAst.term) := vrel Σ0 (form_unboxed Σ0) (headed head_fun) v0 v.

  Lemma sim_rebuild fl efl with_exp with_fix (S : EAst.global_declarations -> EAst.term -> Prop) :
    sim (@RebuildWfEnv.rebuild_wf_env_transform fl efl with_exp with_fix)
      (fun p v => S p.1 v) (fun p v => S (EEnvMap.GlobalContextMap.global_decls p.1) v).
  Proof. apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'. exact hP. Qed.

  Lemma sim_unguarded fl wcon efl wguard (S : EAst.global_declarations -> EAst.term -> Prop) :
    sim (@GuardedToUnguardedFix.guarded_to_unguarded_fix fl wcon efl wguard)
      (fun p v => S (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => S (EEnvMap.GlobalContextMap.global_decls p.1) v).
  Proof. apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'. exact hP. Qed.

  Lemma sim_strip fl wcon efl has_app cstrs :
    sim (@RemoveParams.remove_params_optimization fl wcon efl has_app cstrs)
      (fun p v => st_pars (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => st_app p.1 v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (strip_step Σ0 p.1 v0 v hP).
  Qed.

  Lemma sim_remove_match_on_box fl wcon efl hastrel hastbox :
    sim (@RemoveMatchOnBox.remove_match_on_box_trans fl wcon efl hastrel hastbox)
      (fun p v => st_app (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => st_app p.1 v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (remove_match_on_box_step Σ0 p.1 v0 v (proj1 (proj1 pr)) hP).
  Qed.

  Lemma sim_optimize fl wcon efl cstrs no_pars has_app hastrel hastbox :
    sim (@InlineProjections.inline_projections_optimization fl wcon efl cstrs no_pars has_app hastrel
           hastbox)
      (fun p v => st_app (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => st_app p.1 v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (optimize_step Σ0 p.1 v0 v (proj1 (proj1 pr)) hP).
  Qed.

  Lemma sim_blocks efl has_app has_rel has_box has_pars has_cstrblocks :
    sim (@ConstructorsAsBlocks.constructors_as_blocks_transformation efl has_app has_rel has_box
           has_pars has_cstrblocks)
      (fun p v => st_app (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => st_block p.1 v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (blocks_step Σ0 p.1 v0 v hP).
  Qed.

  Lemma sim_inline efl wfl inlining hApp hBox :
    sim (@Inlining.inline_transformation efl wfl inlining hApp hBox)
      (fun p v => st_block p.1 v) (fun p v => st_block p.1.1 v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs.
    have hl := fun kn => EInlining.lookup_env_inline efl inlining p.1 kn (proj1 pr).
    cbn in obs |- *. rewrite /EInlining.inline_program in obs |- *.
    destruct (EInlining.inline_env inlining p.1) as [Σ' inls].
    cbn in hl, obs |- *. subst v'.
    have he : env_same p.1 Σ'.
    { apply (env_same_lookup_env (EInlining.inline_global_decl inls)); [exact hl|reflexivity|].
      intros cb. eexists. reflexivity. }
    exact (inline_step Σ0 p.1 Σ' inls v0 v he hP).
  Qed.

  Lemma sim_forget efl wfl :
    sim (@Inlining.forget_inlining_info_transformation efl wfl)
      (fun p v => st_block p.1.1 v) (fun p v => st_block p.1 v).
  Proof. apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'. exact hP. Qed.

  Lemma sim_skipped {env term eval} tr (S : Transform.program env term -> term -> Prop) :
    sim (@ETransform.optional_self_transform env term eval false tr) S S.
  Proof. apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'. exact hP. Qed.

  Lemma sim_inlining efl has_app econf :
    sim (ETransform.ETransform.tr (ETransform.optional_etransform (inlining econf)
           (@inlining_etransform efl has_app econf)))
      (fun p v => st_block p.1 v) (fun p v => st_block p.1 v).
  Proof.
    cbn [ETransform.ETransform.tr ETransform.optional_etransform]. destruct (inlining econf).
    - cbn [ETransform.ETransform.tr inlining_etransform ETransform.ETransform.compose
        Inlining.inline_etransform Inlining.forget_inlining_info_etransform].
      eapply sim_compose; [apply sim_inline|apply sim_forget].
    - apply sim_skipped.
  Qed.

  Lemma sim_coind efl has_app has_rel has_pars has_cstrblocks has_lazy has_fix :
    sim (@CoInductiveToInductive.coinductive_to_inductive_transformation efl has_app has_rel has_pars
           has_cstrblocks has_lazy has_fix)
      (fun p v => st_block (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => st_lazy p.1 v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. destruct obs as [hr _].
    have hs : env_step ECoInductiveToInductive.trans_inductive_decl
        (EEnvMap.GlobalContextMap.global_decls p.1) (ECoInductiveToInductive.trans_env p.1).
    { apply (env_step_lookup_env _ (ECoInductiveToInductive.trans_decl p.1));
        [intros kn; exact (ECoInductiveToInductive.lookup_env_trans kn (proj1 pr))|reflexivity|].
      intros cb. eexists. reflexivity. }
    exact (coind_step Σ0 _ _ hs v0 v v' hP hr).
  Qed.

  Lemma sim_force efl wfl :
    sim (@PushForce.push_force_transformation efl wfl)
      (fun p v => st_lazy p.1 v) (fun p v => st_lazy p.1 v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. destruct obs as [hr _].
    have he : env_same p.1 (EPushForce.force_opt_env p.1).
    { apply (env_same_lookup_env EPushForce.force_opt_decl);
        [intros kn; apply EPushForce.lookup_env_force_opt|reflexivity|].
      intros cb. eexists. reflexivity. }
    exact (force_step Σ0 _ _ he v0 v v' hP hr).
  Qed.

  Lemma sim_unbox efl wfl h1 h2 h3 h4 h5 h6 :
    sim (@Unboxing.unbox_transformation efl wfl h1 h2 h3 h4 h5 h6)
      (fun p v => st_lazy (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (unbox_step Σ0 p.1 v0 v hP).
  Qed.

  Lemma sim_consts efl wfl h1 h2 h3 :
    sim (@ConstsToValues.consts_to_values_transformation efl wfl h1 h2 h3)
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (consts_to_values_step Σ0 v0 v hP).
  Qed.

  Lemma sim_betared efl hasapp :
    sim (@EBetaCorrect.betared_transformation efl hasapp)
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. exact (betared_step Σ0 _ _ v0 v v' hP obs).
  Qed.

  Lemma sim_recursors efl wfl excluded hApp hBox :
    sim (recursor_inlining_transformation efl wfl excluded hApp hBox)
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (inline_unboxed_step Σ0 _ v0 v hP).
  Qed.

  Lemma sim_optional {env term eval} b tr (S : Transform.program env term -> term -> Prop) :
    (b = true -> sim tr S S) -> sim (@ETransform.optional_self_transform env term eval b tr) S S.
  Proof. destruct b; [intros h; exact (h eq_refl)|intros _; apply sim_skipped]. Qed.

  Lemma sim_specialize :
    sim Optimizations.specialize_instances_rebuild_transformation
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs.
    cbn in obs. destruct obs as [v'' [<- obs]].
    exact (gchain_unboxed_step Σ0 v0 _ _ v v' obs hP).
  Qed.

  Lemma sim_cse efl wfl :
    sim (ECommonSubexpr.cse_transformation efl wfl)
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof. apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'. exact hP. Qed.

  Lemma sim_iota :
    sim ELboxOptsWf.iota_transformation (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' ev hP ev' _.
    exact (vshape_step Σ0 v0 v v' hP
      (EOptimizationsShape.iota_shape p v v' pr (correctness _ p pr) ev ev')).
  Qed.

  Lemma sim_case_id :
    sim ELboxOptsWf.case_id_transformation (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' ev hP ev' _.
    exact (vshape_step Σ0 v0 v v' hP
      (EOptimizationsShape.case_id_shape p v v' pr (correctness _ p pr) ev ev')).
  Qed.

  Lemma sim_lbox_opts o :
    sim (ELboxOptsWf.lbox_opts_transformation o)
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' ev hP ev' _.
    exact (vshape_step Σ0 v0 v v' hP
      (EOptimizationsShape.lbox_opts_shape o p v v' pr (correctness _ p pr) ev ev')).
  Qed.

  Lemma sim_lift_constants :
    sim (ELiftConstants.lift_constants_transformation EExtraFlags.extra_env_flags
           EImplementBox.block_wcbv_flags)
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP ev' obs.
    exact (vshape_step Σ0 v0 v v' hP
      (EOptimizationsShape.lift_constants_shape p v v' (correctness _ p pr) ev' obs)).
  Qed.

  Lemma sim_lbox_optimizations opts :
    sim (Optimizations.optimize_transforms (certirocq_optimizations opts))
      (fun p v => st_unboxed v) (fun p v => st_unboxed v).
  Proof.
    rewrite /Optimizations.optimize_transforms. cbv zeta.
    cbn [certirocq_optimizations Optimizations.implement_boxes Optimizations.implement_lazy_force].
    (* Boxes and lazy values are implemented later *)
    eapply sim_compose; [|apply sim_skipped].
    eapply sim_compose; [|apply sim_skipped].
    eapply sim_compose; [|apply sim_optional => _; apply sim_lift_constants].
    eapply sim_compose; [|apply sim_optional => _; apply sim_lbox_opts].
    eapply sim_compose; [|apply sim_optional => _; apply sim_case_id].
    eapply sim_compose; [|apply sim_optional => _; apply sim_iota].
    eapply sim_compose; [|apply sim_optional => _; apply sim_cse].
    apply sim_optional => _. apply sim_specialize.
  Qed.

  Lemma sim_lazy efl h1 h2 h3 h4 h5 b :
    sim (@ImplementLazyForce.implement_lazy_force_transformation efl h1 h2 h3 h4 h5 b)
      (fun p v => st_unboxed v) (fun p v => st_box v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (implement_lazy_force_step Σ0 v0 v hP).
  Qed.

  Lemma sim_box efl h1 h2 h3 h4 h5 b :
    sim (@ImplementBox.implement_box_transformation efl h1 h2 h3 h4 h5 b)
      (fun p v => st_box v) (fun p v => st_fun v).
  Proof.
    apply sim_obseq. intros p pr v v' _ hP _ obs. cbn in obs |- *. subst v'.
    exact (implement_box_step Σ0 v0 v hP).
  Qed.

  (** Composing the passes *)

  Lemma sim_lambdabox_tail econf :
    sim (ETransform.ETransform.tr (verified_lambdabox_etransform_tail econf))
      (fun p v => st_app p.1 v) (fun p v => st_lazy p.1 v).
  Proof.
    rewrite /verified_lambdabox_etransform_tail. cbv zeta.
    cbn [ETransform.ETransform.tr ETransform.ETransform.compose].
    eapply sim_compose; [|apply sim_force].
    eapply sim_compose; [|apply sim_coind].
    eapply sim_compose; [|apply sim_rebuild].
    eapply sim_compose; [|apply sim_inlining].
    eapply sim_compose; [|apply sim_blocks].
    eapply sim_compose; [|apply sim_rebuild].
    eapply sim_compose; [|apply sim_optimize].
    apply sim_rebuild.
  Qed.

  Lemma sim_lambdabox_etransform econf :
    sim (ETransform.ETransform.tr (verified_lambdabox_etransform econf))
      (fun p v => st_app p.1 v) (fun p v => st_lazy p.1 v).
  Proof.
    rewrite /verified_lambdabox_etransform. cbv zeta.
    cbn [ETransform.ETransform.tr ETransform.ETransform.compose].
    eapply sim_compose; [|apply sim_lambdabox_tail].
    eapply sim_compose; [|apply sim_remove_match_on_box].
    apply sim_rebuild.
  Qed.

  Lemma sim_lambdabox_pipeline {guard : PCUICWfEnvImpl.abstract_guard_impl} econf :
    sim (verified_lambdabox_pipeline econf)
      (fun p v => st_pars (EEnvMap.GlobalContextMap.global_decls p.1) v)
      (fun p v => st_lazy p.1 v).
  Proof.
    rewrite /verified_lambdabox_pipeline. cbv zeta.
    eapply sim_compose; [|apply sim_lambdabox_etransform].
    eapply sim_compose; [|apply sim_strip].
    apply sim_unguarded.
  Qed.

  Lemma sim_post econf opts :
    inductives_extraction (enable_unsafe econf) = false ->
    sim (certirocq_post_metarocq_pipeline econf opts)
      (fun p v => st_lazy p.1 v) (fun p v => st_fun v).
  Proof.
    destruct econf as [[? extr ?] ? ? ? ? ?]. intros hunsafe. cbn in hunsafe. subst extr.
    rewrite /certirocq_post_metarocq_pipeline. cbv zeta.
    cbn [Erasure.no_unsafe_passes Erasure.make_unsafe_passes Erasure.betared
      Erasure.inductives_extraction Erasure.enable_unsafe].
    eapply sim_compose; [|apply sim_box].
    eapply sim_compose; [|apply sim_lazy].
    eapply sim_compose; [|apply sim_consts].
    eapply sim_compose; [|apply sim_lbox_optimizations].
    eapply sim_compose; [|apply sim_betared].
    eapply sim_compose; [|apply sim_betared].
    eapply sim_compose; [|apply sim_optional => _; apply sim_recursors].
    eapply sim_compose; [|apply sim_skipped].
    eapply sim_compose; [|apply sim_unbox].
    apply sim_rebuild.
  Qed.

  (** The passes up to eta-expansion *)

  Lemma sim_template_to_pcuic m K :
    sim (template_to_pcuic_noeta_mapping K)
      (fun p v => p.1 = m /\ p.2.1 = Σ0 /\ v = v0)
      (fun p v => p.1 = m /\ pcuic_env_ok Σ0 (PCUICProgram.trans_env_env p.2.1.1) /\
         exists ΣT, v = TemplateToPCUIC.trans ΣT v0).
  Proof.
    apply sim_obseq. intros [m' [Σ t]] pr v v' _ (hm & hΣ & ->) _ obs.
    cbn in hm, hΣ, obs |- *. subst m' Σ v'.
    split; [reflexivity|]. split; [apply pcuic_env_ok_trans|]. eexists; reflexivity.
  Qed.

  Lemma sim_expand_lets m cf K :
    sim (@pcuic_expand_lets_transform_noeta_mapping cf K)
      (fun p v => p.1 = m /\ pcuic_env_ok Σ0 (PCUICProgram.trans_env_env p.2.1.1) /\
         exists ΣT, v = TemplateToPCUIC.trans ΣT v0)
      (fun p v => p.1 = m /\ pcuic_env_ok Σ0 (PCUICProgram.trans_env_env p.2.1.1) /\
         exists ΣT, v = PCUICExpandLets.trans (TemplateToPCUIC.trans ΣT v0)).
  Proof.
    apply sim_obseq. intros [m' p] pr v v' _ (hm & hP & ΣT & ->) _ obs.
    cbn in hm, hP, obs |- *. subst m' v'.
    split; [reflexivity|]. split; [now apply pcuic_env_ok_expand_lets|]. exists ΣT. reflexivity.
  Qed.

  Lemma erased_from_erase {guard : PCUICWfEnvImpl.abstract_guard_impl}
    (p : PCUICProgram.pcuic_program) pr :
    erased_from (PCUICProgram.trans_env_env p.1.1)
      (EEnvMap.GlobalContextMap.global_decls (transform ETransform.erase_transform_noeta p pr).1).
  Proof.
    intros kn m hl. destruct (erase_noeta_lookup p pr kn _ hl) as (decl' & hl' & heq).
    destruct decl' as [cb|mP]; cbn in heq; [contradiction|]. exists mP. split; [exact hl'|exact heq].
  Qed.

  Lemma sim_erase_mapping {guard : PCUICWfEnvImpl.abstract_guard_impl} m :
    ∥ WcbvEval.value Σ0 v0 ∥ ->
    sim (@erase_transform_noeta_mapping guard)
      (fun p v => p.1 = m /\ pcuic_env_ok Σ0 (PCUICProgram.trans_env_env p.2.1.1) /\
         exists ΣT, v = PCUICExpandLets.trans (TemplateToPCUIC.trans ΣT v0))
      (fun p v => p.1 = m /\
         vrel Σ0 (form_pars Σ0 (EEnvMap.GlobalContextMap.global_decls p.2.1))
           (other_erased (EEnvMap.GlobalContextMap.global_decls p.2.1)) v0 v).
  Proof.
    intros [hv0]. apply sim_obseq. intros [m' p] pr v v' _ (hm & hP & ΣT & ->) ev' obs.
    split; [exact hm|].
    destruct (proj1 (proj2 pr)) as [wt].
    destruct ev' as [ev']. have hv := EWcbvEval.eval_to_value _ _ ev'.
    exact (erase_value Σ0 ΣT (PCUICProgram.global_env_ext_map_global_env_ext p.1) wt.1 hP _
      (erased_from_erase p (proj2 pr)) v0 hv0 v' obs hv).
  Qed.

  Lemma sim_eta_mapping m :
    sim lambdabox_eta_expand_transform_mapping
      (fun p v => p.1 = m /\
         vrel Σ0 (form_pars Σ0 (EEnvMap.GlobalContextMap.global_decls p.2.1))
           (other_erased (EEnvMap.GlobalContextMap.global_decls p.2.1)) v0 v)
      (fun p v => p.1 = m /\ st_pars (EEnvMap.GlobalContextMap.global_decls p.2.1) v).
  Proof.
    intros [m' p] pr v ev [hm hP].
    destruct (preservation _ (m', p) v pr ev) as (v' & ev' & obs).
    have hpost := correctness _ (m', p) pr.
    exists v'. split; [exact ev'|].
    cbn in hm, obs, hpost, ev' |- *. split; [exact hm|].
    move: hpost ev'. rewrite ETransform.lambdabox_eta_expand_program_spec.
    cbn [fst snd EEnvMap.GlobalContextMap.make EEnvMap.GlobalContextMap.global_decls] => hpost ev'.
    destruct obs as [[hR _] [hv]].
    destruct hpost as [_ [[wfg _] [hexpg hexpt]]].
    destruct ev' as [ev'].
    have heta := @EEtaExpandedFix.eval_etaexp EWcbvEval.default_wcbv_flags all_env_flags eq_refl
      _ _ _ (EEtaExpandedFix.expanded_global_env_isEtaExp_env hexpg) wfg
      ev' (EEtaExpandedFix.expanded_isEtaExp _ _ _ hexpt).
    exact (eta_value_step Σ0 (EEnvMap.GlobalContextMap.global_decls p.1) v0 v v' hP
      (conj hR (conj (sq hv) heta))).
  Qed.

End Passes.

(** The reordering of constructors relates the values to the reordered Rocq value *)
Lemma sim_reorder Σ0 v0 m efl wca has_app wfl wcon :
  Erasure.wf_template_inductives_mapping Σ0 m ->
  sim (@ReorderCstrs.reorder_cstrs_transformation efl wca has_app wfl wcon)
    (fun p v => p.1 = m /\ st_pars Σ0 v0 (EEnvMap.GlobalContextMap.global_decls p.2.1) v)
    (fun p v => st_pars (reorder_genv m Σ0) (reorder_term m v0) p.1 v).
Proof.
  intros hwt. apply sim_obseq. intros [m' p] pr v v' _ [hm hP] _ obs.
  cbn in hm, obs |- *. subst m' v'.
  case: pr => _ _ hwe.
  exact (reorder_step m Σ0 _ v0 v hwt hwe hP).
Qed.

Lemma sim_lambdabox_pipeline_mapping {guard : PCUICWfEnvImpl.abstract_guard_impl} Σ0 v0 m econf :
  Erasure.wf_template_inductives_mapping Σ0 m ->
  sim (verified_lambdabox_pipeline_mapping econf)
    (fun p v => p.1 = m /\ st_pars Σ0 v0 (EEnvMap.GlobalContextMap.global_decls p.2.1) v)
    (fun p v => st_lazy (reorder_genv m Σ0) (reorder_term m v0) p.1 v).
Proof.
  intros hwt. rewrite /verified_lambdabox_pipeline_mapping. cbv zeta.
  eapply sim_compose; [|apply sim_lambdabox_pipeline].
  eapply sim_compose; [|apply sim_rebuild].
  exact (sim_reorder Σ0 v0 m _ _ _ _ _ hwt).
Qed.

Lemma sim_lbox_eta_mapping {guard : PCUICWfEnvImpl.abstract_guard_impl} Σ0 v0 m econf :
  ∥ WcbvEval.value Σ0 v0 ∥ -> Erasure.wf_template_inductives_mapping Σ0 m ->
  sim (verified_lbox_eta_erasure_pipeline_mapping econf)
    (fun p v => p.1 = m /\ pcuic_env_ok Σ0 (PCUICProgram.trans_env_env p.2.1.1) /\
       exists ΣT, v = TemplateToPCUIC.trans ΣT v0)
    (fun p v => st_lazy (reorder_genv m Σ0) (reorder_term m v0) p.1 v).
Proof.
  intros hv0 hwt. rewrite /verified_lbox_eta_erasure_pipeline_mapping. cbv zeta.
  eapply sim_compose; [|exact (sim_lambdabox_pipeline_mapping Σ0 v0 m econf hwt)].
  eapply sim_compose; [|apply sim_eta_mapping].
  eapply sim_compose; [|apply sim_erase_mapping; exact hv0].
  apply sim_expand_lets.
Qed.

Lemma sim_erasure_pipeline Σ0 v0 m econf opts :
  ∥ WcbvEval.value Σ0 v0 ∥ -> Erasure.wf_template_inductives_mapping Σ0 m ->
  enable_typed_erasure econf = false -> inductives_extraction (enable_unsafe econf) = false ->
  sim (erasure_pipeline econf opts)
    (fun p v => p.1 = m /\ p.2.1 = Σ0 /\ v = v0)
    (fun p v => st_fun (reorder_genv m Σ0) (reorder_term m v0) v).
Proof.
  intros hv0 hwt ht hu. rewrite /certirocq_erasure_pipeline ht.
  eapply sim_compose; [|apply sim_post; exact hu].
  rewrite /Erasure.erasure_pipeline_mapping.
  eapply sim_compose; [|exact (sim_lbox_eta_mapping Σ0 v0 m _ hv0 hwt)].
  apply sim_template_to_pcuic.
Qed.

(** ** The value of the erased program *)

(** With the untyped erasure and without the unsafe passes, the erased program evaluates to a
    value that has the shape of the value of the Rocq program, with its constructors reordered by
    the inductive mapping [m] of the options ([reorder_term], [reorder_genv]). *)
Theorem erased_value (o : Options) (p : Ast.Env.program) hwt hmap v0 :
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v0 ->
  let m := Pipeline_utils.inductives_mapping o in
  exists v, eval_eprogram final_wcbv_flags (erased_program o p hwt hmap) v /\
    vrel (reorder_genv m p.1) (form_unboxed (reorder_genv m p.1)) (headed head_fun)
      (reorder_term m v0) v.
Proof.
  intros ht hu hev m.
  have pr := erasure_pipeline_pre (erasure_config o) (lbox_optimizations o) _ p hmap hwt.
  rewrite /erased_program (erase_program_run _ _ _ _ _ _ pr).
  have hv0 : ∥ WcbvEval.value p.1 v0 ∥.
  { destruct hev as [ev]. sq. exact (WcbvEval.eval_to_value _ _ _ ev). }
  exact (sim_erasure_pipeline p.1 v0 m _ _ hv0 hmap ht hu (m, p) pr v0 hev
    (conj eq_refl (conj eq_refl eq_refl))).
Qed.
