(** * The reordering of constructors of an inductive mapping, on Template programs

    An inductive mapping ([Extract Inductive]) gives new positions to the constructors of
    some inductive types: [EReorderCstrs] reorders them in the λ□ program, at the start of
    the λ□ pipeline. [reorder_term] and [reorder_genv] are the same reordering on Template
    terms and environments: a constructor [c] of [ind] becomes the constructor
    [lookup_constructor_ordinal m ind c], the branches of matches on [ind] are reordered,
    and so are the constructors of [ind] in the environment. The value of a program compiled
    with the mapping [m] is related to the value of the source program reordered by [m]
    ([erased_value]). *)

From Stdlib Require Import ssreflect ssrbool List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Template Require Ast.
From MetaRocq.Erasure Require Import EProgram EReorderCstrs.
From MetaRocq.ErasurePlugin Require Erasure.

Import ListNotations.

Section Reorder.
  Context (m : inductives_mapping).

  (* The branches of a match on [ind], in the order of its new constructors *)
  Definition reorder_brs {A} (ind : inductive) (brs : list A) : list A :=
    match lookup_inductive_assoc m ind with
    | Some (_, tags) => reorder_list tags brs
    | None => brs
    end.

  Fixpoint reorder_term (t : Ast.term) : Ast.term :=
    match t with
    | Ast.tEvar ev args => Ast.tEvar ev (map reorder_term args)
    | Ast.tCast t k ty => Ast.tCast (reorder_term t) k (reorder_term ty)
    | Ast.tProd na A B => Ast.tProd na (reorder_term A) (reorder_term B)
    | Ast.tLambda na A b => Ast.tLambda na (reorder_term A) (reorder_term b)
    | Ast.tLetIn na d ty b => Ast.tLetIn na (reorder_term d) (reorder_term ty) (reorder_term b)
    | Ast.tApp f args => Ast.tApp (reorder_term f) (map reorder_term args)
    | Ast.tConstruct ind c u => Ast.tConstruct ind (lookup_constructor_ordinal m ind c) u
    | Ast.tCase ci p c brs =>
      Ast.tCase ci (Ast.map_predicate id reorder_term reorder_term p) (reorder_term c)
        (reorder_brs ci.(ci_ind) (Ast.map_branches reorder_term brs))
    | Ast.tProj p c => Ast.tProj p (reorder_term c)
    | Ast.tFix mfix idx => Ast.tFix (map (map_def reorder_term reorder_term) mfix) idx
    | Ast.tCoFix mfix idx => Ast.tCoFix (map (map_def reorder_term reorder_term) mfix) idx
    | Ast.tArray u arr def ty =>
      Ast.tArray u (map reorder_term arr) (reorder_term def) (reorder_term ty)
    | t => t
    end.

  (* The constructors of the inductive types of the environment, in their new order *)
  Definition reorder_one_ind kn i (oib : Ast.Env.one_inductive_body) : Ast.Env.one_inductive_body :=
    match lookup_inductive_assoc m {| inductive_mind := kn; inductive_ind := i |} with
    | None => oib
    | Some (_, tags) =>
      {| Ast.Env.ind_name := oib.(Ast.Env.ind_name);
         Ast.Env.ind_indices := oib.(Ast.Env.ind_indices);
         Ast.Env.ind_univ := oib.(Ast.Env.ind_univ);
         Ast.Env.ind_type := oib.(Ast.Env.ind_type);
         Ast.Env.ind_kelim := oib.(Ast.Env.ind_kelim);
         Ast.Env.ind_ctors := reorder_list tags oib.(Ast.Env.ind_ctors);
         Ast.Env.ind_projs := oib.(Ast.Env.ind_projs);
         Ast.Env.ind_relevance := oib.(Ast.Env.ind_relevance) |}
    end.

  Definition reorder_mind kn (mib : Ast.Env.mutual_inductive_body) : Ast.Env.mutual_inductive_body :=
    {| Ast.Env.ind_finite := mib.(Ast.Env.ind_finite);
       Ast.Env.ind_npars := mib.(Ast.Env.ind_npars);
       Ast.Env.ind_params := mib.(Ast.Env.ind_params);
       Ast.Env.ind_bodies := mapi (reorder_one_ind kn) mib.(Ast.Env.ind_bodies);
       Ast.Env.ind_ulvls := mib.(Ast.Env.ind_ulvls);
       Ast.Env.ind_variance := mib.(Ast.Env.ind_variance) |}.

  Definition reorder_gdecl kn (d : Ast.Env.global_decl) : Ast.Env.global_decl :=
    match d with
    | Ast.Env.ConstantDecl cb => Ast.Env.ConstantDecl (Ast.Env.map_constant_body reorder_term cb)
    | Ast.Env.InductiveDecl mib => Ast.Env.InductiveDecl (reorder_mind kn mib)
    end.

  Definition reorder_genv (Σ : Ast.Env.global_env) : Ast.Env.global_env :=
    {| Ast.Env.ulvls := Σ.(Ast.Env.ulvls);
       Ast.Env.declarations := map (fun d => (d.1, reorder_gdecl d.1 d.2)) Σ.(Ast.Env.declarations);
       Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

  (** ** Properties *)

  Lemma reorder_term_mkApps f args :
    reorder_term (Ast.mkApps f args) = Ast.mkApps (reorder_term f) (map reorder_term args).
  Proof.
    destruct args as [|a args] => //=.
    destruct f => //=. by rewrite map_app.
  Qed.

  Lemma lookup_env_reorder Σ kn :
    Ast.Env.lookup_env (reorder_genv Σ) kn =
    option_map (reorder_gdecl kn) (Ast.Env.lookup_env Σ kn).
  Proof.
    rewrite /Ast.Env.lookup_env /reorder_genv /=.
    elim: (Ast.Env.declarations Σ) => [|[kn' d] Σ' IH] //=.
    case: eqb_spec => [->|_] //.
  Qed.

  Lemma map_reorder_list {A B} (f : A -> B) tags l :
    map f (reorder_list tags l) = reorder_list tags (map f l).
  Proof.
    rewrite /reorder_list /reorder_list_opt.
    have -> : mapopt (nth_error (map f l)) tags = option_map (map f) (mapopt (nth_error l) tags).
    { elim: tags => [|t tags IH] //=. rewrite nth_error_map.
      destruct nth_error => //=. rewrite IH. by destruct (mapopt (nth_error l) tags). }
    by destruct (mapopt (nth_error l) tags).
  Qed.

  (* With well-formed tags, the new position of [c] holds the element at position [c] *)
  Lemma nth_error_reorder_ordinal {A} tags (l : list A) c :
    wf_tags_list tags #|l| ->
    nth_error (reorder_list tags l)
      (match new_tag tags c with Some c' => c' | None => c end) = nth_error l c.
  Proof.
    move=> hwf. destruct (new_tag tags c) as [c'|] eqn:hn.
    - apply nth_error_reorder => //. exact (new_tag_spec _ _ _ hn).
    - move/andP: (hwf) => [hl hwft].
      have hlen : #|tags| = #|l| by apply/eqb_eq.
      have hle := find_tag_wf _ _ hwft hn.
      rewrite !(proj2 (nth_error_None _ _)) //; [|lia].
      rewrite reorder_list_length //. lia.
  Qed.
End Reorder.

Lemma reorder_term_construct_inv m t ind c' u :
  reorder_term m t = Ast.tConstruct ind c' u ->
  exists c, t = Ast.tConstruct ind c u /\ c' = lookup_constructor_ordinal m ind c.
Proof. destruct t => //=. intros [= -> <- ->]. by eexists. Qed.

(* A well-formed mapping gives well-formed tags *)
Lemma lookup_inductive_assoc_wf_template Σ m ind na tags mib oib :
  Erasure.wf_template_inductives_mapping Σ m ->
  lookup_inductive_assoc m ind = Some (na, tags) ->
  Ast.lookup_inductive Σ ind = Some (mib, oib) ->
  wf_tags_list tags #|Ast.Env.ind_ctors oib|.
Proof.
  rewrite /Erasure.wf_template_inductives_mapping.
  elim: m => [|[ind' [na' tags']] m IH] //= /andP [] hwf hwfs.
  case: (eqb_spec ind ind') => [e|_].
  - subst ind'. move=> [= e1 e2] hl. subst. by rewrite hl in hwf.
  - exact (IH hwfs).
Qed.
