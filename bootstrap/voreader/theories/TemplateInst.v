(** * The universe instances of template polymorphic inductive types

    MetaRocq declares the template polymorphic inductive types as universe polymorphic
    ones, over their template universes. Their occurrences in the terms of the
    kernel have no universe instance: the kernel infers the universes from the sorts
    of the types of their arguments (Inductive.instantiate_template_universes).
    MetaRocq's quoter (quoter.ml) infers them in the same way, by retyping, and
    eta-expands their partial applications, as only full applications are compared
    with their variances. This file does the same on the terms translated to MetaRocq
    (Translate.v), whose subterms are given their instances first, so that their
    types are those that Rocq's retyping infers (Retyping.v). *)

From Stdlib Require Import ZArith List Uint63.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Levels Sorts Universes Environment.
From MetaRocq.Template Require Import Ast AstUtils LiftSubst UnivSubst Typing.
From CertiRocq.VoReader Require Kernel Translate.
From CertiRocq.VoReader Require Import Run Retyping.
Import ListNotations.

Module K := Kernel.

Local Open Scope list_scope.

(** ** The template polymorphic inductive types *)

(** What their instances are computed from *)
Record template_info := {
  (* For each parameter (but the let-ins), the template universe its sort binds, if any *)
  ti_binds : list (option nat);
  (* The number of template universes *)
  ti_nunivs : nat;
  (* The default universes *)
  ti_defaults : Instance.t;
  ti_npars : nat;
  (* The numbers of indices of the inductive types, and of arguments of their
     constructors *)
  ti_nrealargs : list nat;
  ti_consnrealargs : list (list nat) }.

(** The template universe of a sort of a template parameter (Inductive.bind_kind) *)
Definition bind_of_sort (s : K.sort) : option nat :=
  match s with
  | K.SrtType [(K.LVar i, k)] | K.SrtQSort _ [(K.LVar i, k)] =>
    if PrimInt63.eqb k 0 then Some (Translate.nat_of_int i) else None
  | _ => None
  end.

Definition template_info_of (mib : K.mutual_inductive_body) : option template_info :=
  match K.mind_template mib with
  | None => None
  | Some templ =>
    Some {| ti_binds := map (fun o => match o with Some s => bind_of_sort s | None => None end)
                         (K.template_param_arguments templ);
            ti_nunivs := Translate.template_nunivs templ;
            ti_defaults := Translate.template_default_instance templ;
            ti_npars := Translate.nat_of_int (K.mind_nparams mib);
            ti_nrealargs := map (fun oib => Translate.nat_of_int (K.mind_nrealargs oib)) (K.mind_packets mib);
            ti_consnrealargs :=
              map (fun oib => map Translate.nat_of_int (K.mind_consnrealargs oib)) (K.mind_packets mib) |}
  end.

(** The number of parameters up to the last template one *)
Definition ti_ntempl (ti : template_info) : nat :=
  fst (fold_left (fun '(n, i) b => (match b with Some _ => S i | None => n end, S i))
         (ti_binds ti) (0, 0)).


(** ** The instances *)

(** The fuels: the depth of the recursion of the retyping, the number of its nested
    reductions, and the depth of the traversal of the terms *)
Definition depth_fuel : int := 1000%uint63.
Definition red_fuel : int := 16384%uint63.
Definition term_fuel : int := 1048576%uint63.

Section Instances.

  Context (lookup : kername -> option Env.global_decl).
  Context (templ : kername -> option template_info).

  (** The universe of the sort of the type of a template argument (quoter.ml's
      template_instance) *)
  Definition arg_univ (Γ : context) (a : term) : option UnivLvl.t :=
    let? T := type_of lookup depth_fuel red_fuel Γ a in
    let? s := arity_sort lookup depth_fuel red_fuel Γ T in
    Some (match Universe.s s with Sort.sType => Universe.l s | _ => UnivLvl.type0 end).

  (** The instance of a template polymorphic inductive type applied to [args]: the
      universes of its template parameters, and its default universes for the
      missing ones (Inductive.instantiate_template_universes); its default universes
      if some universe cannot be found *)
  Definition template_instance (ti : template_info) (Γ : context) (args : list term) : Instance.t :=
    let fix binds (bs : list (option nat)) (args : list term) (acc : list (nat * UnivLvl.t)) :=
      match bs with
      | [] => Some acc
      | None :: bs => binds bs (tl args) acc
      | Some i :: bs =>
        match args with
        | a :: args => let? u := arg_univ Γ a in binds bs args ((i, u) :: acc)
        | [] =>
          let? u := nth_error (ti_defaults ti) i in binds bs [] ((i, u) :: acc)
        end
      end in
    let inst :=
      let? s := binds (ti_binds ti) args [] in
      let fix get i := match find (fun '(j, _) => Nat.eqb i j) s with Some (_, u) => Some u | None => None end in
      let fix all n acc :=
        match n with
        | O => Some acc
        | S n => let? u := get n in all n (u :: acc)
        end in
      all (ti_nunivs ti) [] in
    match inst with Some u => u | None => ti_defaults ti end.

  Definition ind_template (t : term) : option (inductive * option nat * template_info) :=
    match t with
    | tInd ind _ => option_map (fun ti => (ind, None, ti)) (templ (inductive_mind ind))
    | tConstruct ind k _ => option_map (fun ti => (ind, Some k, ti)) (templ (inductive_mind ind))
    | _ => None
    end.

  Definition with_instance (t : term) (u : Instance.t) : term :=
    match t with
    | tInd ind _ => tInd ind u
    | tConstruct ind k _ => tConstruct ind k u
    | t => t
    end.

  (** The number of arguments of the inductive type or constructor *)
  Definition template_nargs (ind : inductive) (k : option nat) (ti : template_info) : option nat :=
    match k with
    | None => option_map (Nat.add (ti_npars ti)) (nth_error (ti_nrealargs ti) (inductive_ind ind))
    | Some k =>
      let? cs := nth_error (ti_consnrealargs ti) (inductive_ind ind) in
      option_map (Nat.add (ti_npars ti)) (nth_error cs k)
    end.

  Definition fix_context_decls (f : context -> term -> term) (Γ : context) (ctx : context) : context :=
    fold_right (fun d Δ =>
                  let Γ' := Γ ,,, Δ in
                  {| decl_name := decl_name d; decl_body := option_map (f Γ') (decl_body d);
                     decl_type := f Γ' (decl_type d) |} :: Δ) [] ctx.

  (** The instances of the template polymorphic inductive types of [t], in the
      context [Γ], and the eta-expansion of their partial applications *)
  Definition fix_term (fuel : int) (Γ : context) (t : term) : term :=
    ifix (fun '(_, t) => t) (fun rec '(Γ, t) =>
      let fx Γ t := rec (Γ, t) in
      match t with
      | tApp f args =>
        let args := map (fx Γ) args in
        match ind_template f with
        | Some (ind, k, ti) =>
          let u := template_instance ti Γ args in
          let f := with_instance f u in
          let app := tApp f args in
          let nargs := List.length args in
          match template_nargs ind k ti with
          | Some n =>
            if (nargs <? ti_ntempl ti) || (n <=? nargs) then app
            else
              let missing := n - nargs in
              match type_of lookup depth_fuel red_fuel Γ app with
              | Some T =>
                match decompose_prod_n lookup depth_fuel red_fuel Γ [] missing T with
                | Some ctx =>
                  let m := List.length ctx in
                  fx Γ (it_mkLambda_or_LetIn ctx
                          (tApp f (map (lift0 m) args ++ to_extended_list ctx)))
                | None => app
                end
              | None => app
              end
          | None => app
          end
        | None => tApp (fx Γ f) args
        end
      | tInd _ _ | tConstruct _ _ _ =>
        match ind_template t with
        | Some (_, _, ti) => with_instance t (template_instance ti Γ [])
        | None => t
        end
      | tCase ci p c brs =>
        let pars := map (fx Γ) (pparams p) in
        let u := match templ (inductive_mind (ci_ind ci)) with
                 | Some ti => template_instance ti Γ pars
                 | None => puinst p
                 end in
        let p := {| puinst := u; pparams := pars; pcontext := pcontext p; preturn := preturn p |} in
        match lookup_ind lookup (ci_ind ci) with
        | Some (mib, oib) =>
          let pctx := case_predicate_context (ci_ind ci) mib oib p in
          let p := {| puinst := u; pparams := pars; pcontext := pcontext p;
                      preturn := fx (Γ ,,, pctx) (preturn p) |} in
          let bctxs := case_branches_contexts (ci_ind ci) mib oib p brs in
          let brs := map2 (fun br bctx => {| bcontext := bcontext br; bbody := fx (Γ ,,, bctx) (bbody br) |})
                       brs bctxs in
          tCase ci p (fx Γ c) brs
        | None => tCase ci p (fx Γ c) brs
        end
      | tProd na A B => let A := fx Γ A in tProd na A (fx (Γ ,, vass na A) B)
      | tLambda na A b => let A := fx Γ A in tLambda na A (fx (Γ ,, vass na A) b)
      | tLetIn na b B t =>
        let b := fx Γ b in let B := fx Γ B in tLetIn na b B (fx (Γ ,, vdef na b B) t)
      | tCast c k T => tCast (fx Γ c) k (fx Γ T)
      | tFix mfix i =>
        let mfix := map (fun d => {| dname := dname d; dtype := fx Γ (dtype d); dbody := dbody d;
                                     rarg := rarg d |}) mfix in
        let Γ' := Γ ,,, fix_context mfix in
        tFix (map (fun d => {| dname := dname d; dtype := dtype d; dbody := fx Γ' (dbody d);
                               rarg := rarg d |}) mfix) i
      | tCoFix mfix i =>
        let mfix := map (fun d => {| dname := dname d; dtype := fx Γ (dtype d); dbody := dbody d;
                                     rarg := rarg d |}) mfix in
        let Γ' := Γ ,,, fix_context mfix in
        tCoFix (map (fun d => {| dname := dname d; dtype := dtype d; dbody := fx Γ' (dbody d);
                                 rarg := rarg d |}) mfix) i
      | tProj p c => tProj p (fx Γ c)
      | tArray u elems def ty => tArray u (map (fx Γ) elems) (fx Γ def) (fx Γ ty)
      | tEvar n args => tEvar n (map (fx Γ) args)
      | t => t
      end) fuel (Γ, t).

  Definition fix_top (Γ : context) (t : term) : term := fix_term term_fuel Γ t.

  (** A context, each declaration in the context of those before it *)
  Definition fix_ctx (Γ : context) (ctx : context) : context := fix_context_decls fix_top Γ ctx.

  Definition fix_constant_body (cb : Env.constant_body) : Env.constant_body :=
    {| Env.cst_type := fix_top [] (Env.cst_type cb);
       Env.cst_body := option_map (fix_top []) (Env.cst_body cb);
       Env.cst_ulvls := Env.cst_ulvls cb;
       Env.cst_relevance := Env.cst_relevance cb |}.

  (** The declarations of an inductive type, in the contexts in which the quoter
      quotes them *)
  Definition fix_mutual_inductive_body (kn : kername) (mib : Env.mutual_inductive_body)
    : Env.mutual_inductive_body :=
    let params := fix_ctx [] (Env.ind_params mib) in
    let arities := rev (map (fun oib => vass {| binder_name := nNamed (Env.ind_name oib);
                                                binder_relevance := Relevant |}
                                          (fix_top [] (Env.ind_type oib))) (Env.ind_bodies mib)) in
    let smashed := smash_context [] params in
    (* The record, in the context of the parameters *)
    let record := tApp (tInd {| inductive_mind := kn; inductive_ind := 0 |}
                          (map UnivLvl.of_level (abstract_instance (Env.ind_ulvls mib))))
                    (to_extended_list smashed) in
    let fix_oib (oib : Env.one_inductive_body) :=
      let ctors :=
        map (fun c =>
               let args := fix_ctx (arities ,,, params) (Env.cstr_args c) in
               {| Env.cstr_name := Env.cstr_name c;
                  Env.cstr_args := args;
                  Env.cstr_indices :=
                    map (fix_top (arities ,,, params ,,, args)) (Env.cstr_indices c);
                  Env.cstr_type := fix_top arities (Env.cstr_type c);
                  Env.cstr_arity := Env.cstr_arity c |}) (Env.ind_ctors oib) in
      {| Env.ind_name := Env.ind_name oib;
         Env.ind_indices := fix_ctx params (Env.ind_indices oib);
         Env.ind_univ := Env.ind_univ oib;
         Env.ind_type := fix_top [] (Env.ind_type oib);
         Env.ind_kelim := Env.ind_kelim oib;
         Env.ind_ctors := ctors;
         Env.ind_projs :=
           map (fun pb =>
                  {| Env.proj_name := Env.proj_name pb;
                     Env.proj_relevance := Env.proj_relevance pb;
                     Env.proj_type := fix_top (smashed ,, vass {| binder_name := nAnon;
                                                                  binder_relevance := Relevant |}
                                                         record) (Env.proj_type pb) |})
             (Env.ind_projs oib);
         Env.ind_relevance := Env.ind_relevance oib |} in
    {| Env.ind_finite := Env.ind_finite mib;
       Env.ind_npars := Env.ind_npars mib;
       Env.ind_params := params;
       Env.ind_bodies := map fix_oib (Env.ind_bodies mib);
       Env.ind_ulvls := Env.ind_ulvls mib;
       Env.ind_variance := Env.ind_variance mib |}.

End Instances.
