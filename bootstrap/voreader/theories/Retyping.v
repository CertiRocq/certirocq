(** * Retyping

    The type of a term of MetaRocq's Template AST that is well-typed, inferred without
    checking it, as Rocq's pretyping/retyping.ml does, in an environment given by its
    lookup function. It reduces with [whd] (as the reduction of Template's Checker.v,
    which is not used as it looks up the environment in a list), with fuels: bounds on
    the number of nested calls ([Run.ifix]). *)

From Stdlib Require Import List Uint63.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast AstUtils LiftSubst UnivSubst Typing.
From CertiRocq.VoReader Require Import Run.
Import ListNotations.

Local Open Scope list_scope.

Notation "'let?' x := c 'in' f" := (match c with Some x => f | None => None end)
  (at level 200, x name, c at level 100, f at level 200).
Notation "'let?' ' p := c 'in' f" := (match c with Some p => f | _ => None end)
  (at level 200, p pattern, c at level 100, f at level 200).

Section Retyping.

  Context (lookup : kername -> option Env.global_decl).

  Definition lookup_ind (ind : inductive) : option (Env.mutual_inductive_body * Env.one_inductive_body) :=
    match lookup (inductive_mind ind) with
    | Some (Env.InductiveDecl mib) =>
      option_map (fun oib => (mib, oib)) (nth_error (Env.ind_bodies mib) (inductive_ind ind))
    | _ => None
    end.

  Definition zip (t : term * list term) : term := mkApps (fst t) (snd t).

  (** Weak head reduction (beta, delta, zeta, iota, fix, projections), with at most
      [n] nested reductions *)
  Definition whd_stack (n : int) (Γ : context) (t : term) (stack : list term)
    : option (term * list term) :=
    ifix (fun _ => None) (fun rec '(Γ, t, stack) =>
      let whd_stack Γ t stack := rec (Γ, t, stack) in
      match t with
      | tRel c =>
        let? d := nth_error Γ c in
        match decl_body d with
        | None => Some (t, stack)
        | Some b => whd_stack Γ (lift0 (S c) b) stack
        end
      | tLetIn _ b _ c => whd_stack Γ (subst10 b c) stack
      | tConst c u =>
        match lookup c with
        | Some (Env.ConstantDecl {| Env.cst_body := Some body |}) =>
          whd_stack Γ (subst_instance u body) stack
        | _ => Some (t, stack)
        end
      | tApp f args => whd_stack Γ f (args ++ stack)
      | tLambda na ty b =>
        match stack with
        | a :: args' => whd_stack Γ (subst10 a b) args'
        | _ => Some (t, stack)
        end
      | tFix mfix idx =>
        let? '(narg, fn) := unfold_fix mfix idx in
        match nth_error stack narg with
        | Some c =>
          let? c' := whd_stack Γ c [] in
          match fst c' with
          | tConstruct _ _ _ => whd_stack Γ fn stack
          | _ => Some (t, stack)
          end
        | _ => Some (t, stack)
        end
      | tCast c _ _ => whd_stack Γ c stack
      | tCase ci p c brs =>
        let? c' := whd_stack Γ c [] in
        match c' with
        | (tConstruct ind k _, args) =>
          match nth_error brs k, lookup_ind ind with
          | Some br, Some (mdecl, idecl) =>
            match nth_error (Env.ind_ctors idecl) k with
            | Some cdecl =>
              let bctx := case_branch_context ind mdecl cdecl p br in
              whd_stack Γ (iota_red (ci_npar ci) args bctx br) stack
            | None => Some (t, stack)
            end
          | _, _ => Some (t, stack)
          end
        | _ => Some (t, stack)
        end
      | tProj p c =>
        let? c' := whd_stack Γ c [] in
        match c' with
        | (tConstruct _ _ _, args) =>
          match nth_error args (proj_npars p + proj_arg p) with
          | Some a => whd_stack Γ a stack
          | None => Some (t, stack)
          end
        | _ => Some (t, stack)
        end
      | _ => Some (t, stack)
      end) n (Γ, t, stack).

  Definition whd (n : int) (Γ : context) (t : term) : option term :=
    option_map zip (whd_stack n Γ t []).

  (** Retyping.subst_type: the type [T] of a function applied to [args] *)
  Fixpoint subst_type (n : int) (Γ : context) (T : term) (args : list term) : option term :=
    match args with
    | [] => Some T
    | a :: args =>
      match T with
      | tProd _ _ B => subst_type n Γ (subst10 a B) args
      | _ =>
        match whd n Γ T with
        | Some (tProd _ _ B) => subst_type n Γ (subst10 a B) args
        | _ => None
        end
      end
    end.

  (** The sort of an arity: Reductionops.dest_arity *)
  Definition arity_sort (fuel n : int) (Γ : context) (T : term) : option Universe.t :=
    ifix (fun _ => None) (fun arity_sort '(Γ, T) =>
      match whd n Γ T with
      | Some (tProd na A B) => arity_sort (Γ ,, vass na A, B)
      | Some (tUniv s) => Some s
      | _ => None
      end) fuel (Γ, T).

  (** The type of a term (Retyping.get_type_of), with the fuel [n] for the depth of
      the recursion and the reductions *)
  Definition type_of (d n : int) (Γ : context) (t : term) : option term :=
    ifix (fun _ => None) (fun rec '(Γ, t) =>
      let type_of Γ t := rec (Γ, t) in
      let sort_of Γ t :=
        let? T := type_of Γ t in
        match whd n Γ T with Some (tUniv s) => Some s | _ => None end in
      match t with
      | tRel i => let? decl := nth_error Γ i in Some (lift0 (S i) (decl_type decl))
      | tUniv s => Some (tUniv (Universe.super s))
      | tProd na A B =>
        let? s1 := sort_of Γ A in
        let? s2 := sort_of (Γ ,, vass na A) B in
        Some (tUniv (Universe.univ_of_product s1 s2))
      | tLambda na A b =>
        let? B := type_of (Γ ,, vass na A) b in Some (tProd na A B)
      | tLetIn na b B t =>
        let? T := type_of (Γ ,, vdef na b B) t in Some (subst10 b T)
      | tApp f args =>
        let? T := type_of Γ f in subst_type n Γ T args
      | tConst kn u =>
        match lookup kn with
        | Some (Env.ConstantDecl cb) => Some (subst_instance u (Env.cst_type cb))
        | _ => None
        end
      | tInd ind u =>
        let? '(_, oib) := lookup_ind ind in Some (subst_instance u (Env.ind_type oib))
      | tConstruct ind k u =>
        let? '(mib, oib) := lookup_ind ind in
        let? cdecl := nth_error (Env.ind_ctors oib) k in
        Some (subst0 (inds (inductive_mind ind) u (Env.ind_bodies mib))
                (subst_instance u (Env.cstr_type cdecl)))
      | tCase ci p c brs =>
        let? T := type_of Γ c in
        let? '(_, args) := whd_stack n Γ T [] in
        let? '(mib, oib) := lookup_ind (ci_ind ci) in
        let pctx := case_predicate_context (ci_ind ci) mib oib p in
        Some (subst (c :: rev (skipn (ci_npar ci) args)) 0 (expand_lets pctx (preturn p)))
      | tProj p c =>
        let? T := type_of Γ c in
        let? '(hd, args) := whd_stack n Γ T [] in
        match hd with
        | tInd ind u =>
          let? '(_, oib) := lookup_ind ind in
          let? pb := nth_error (Env.ind_projs oib) (proj_arg p) in
          Some (subst (c :: rev (firstn (proj_npars p) args)) 0
                  (subst_instance u (Env.proj_type pb)))
        | _ => None
        end
      | tFix mfix i | tCoFix mfix i => option_map dtype (nth_error mfix i)
      | tCast _ _ T => Some T
      | _ => None
      end) d (Γ, t).

  (** The context of the [k] first products of [T], with their let-ins
      (Reductionops.whd_decompose_prod_n_assum) *)
  Definition decompose_prod_n (fuel n : int) (Γ Δ : context) (k : nat) (T : term)
    : option context :=
    ifix (fun _ => None) (fun rec '(Γ, Δ, k, T) =>
      match k with
      | O => Some Δ
      | S k' =>
        let T := match T with tProd _ _ _ | tLetIn _ _ _ _ => Some T | _ => whd n Γ T end in
        match T with
        | Some (tProd na A B) => rec (Γ ,, vass na A, Δ ,, vass na A, k', B)
        | Some (tLetIn na b A B) => rec (Γ ,, vdef na b A, Δ ,, vdef na b A, k, B)
        | _ => None
        end
      end) fuel (Γ, Δ, k, T).

End Retyping.
