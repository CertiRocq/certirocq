(** * Definitions of the readback of unboxed first-order values

    The definitions of [readback_unbox.v] that the plugins use (see [readback_defs.v]). As
    [readback_unbox.v], this file only depends on MetaRocq. *)

From Stdlib Require Import ssreflect ssrbool List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.Erasure Require EAst EProgram EReorderCstrs.
From MetaRocq.ErasurePlugin Require Import Readback.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.

Import ListNotations.

(** An inductive mapping [m] ([Extract Inductive]) reorders the constructors of some
    inductive types ([EReorderCstrs]): the constructor [c] of [ind] in the erased program is
    the constructor [original_ordinal m ind c] of the source program. *)
Definition original_ordinal (m : EProgram.inductives_mapping) (ind : inductive) (c : nat) : nat :=
  match EReorderCstrs.lookup_inductive_assoc m ind with
  | Some (_, tags) => option_get c (EReorderCstrs.old_tag tags c)
  | None => c
  end.

Section ReadbackUnboxed.
  Context (Σ : global_env) (Σer : EAst.global_context) (m : EProgram.inductives_mapping).

  Notation unboxable ind := (ErasureFirstorder.is_unboxable_ctor Σer ind 0).

  (** The readback of the arguments [args] of a constructor of type [ty], with [rb] *)
  Fixpoint readback_args_with {V} (rb : term -> V -> option term) (lfuel : nat)
    (ty : term) (args : list V) : option (list term) :=
    match args with
    | [] => Some []
    | a :: args =>
      match skip_lets lfuel ty with
      | tProd _ A B =>
        match rb A a with
        | Some a' => option_map (cons a') (readback_args_with rb lfuel (subst10 a' B) args)
        | None => None
        end
      | _ => None
      end
    end.

  Fixpoint readback_unboxed_at (fuel : nat) (T : term) (t : EAst.term) : option term :=
    match fuel with
    | 0 => None
    | S fuel =>
      match decompose_app T with
      | (tInd ind u, l) =>
        if unboxable ind then
          (* [t] is the argument of the unboxed constructor *)
          match lookup_constructor Σ ind 0 with
          | Some (mdecl, idecl, cdecl) =>
            let pars := firstn mdecl.(ind_npars) l in
            match skip_lets (cstr_fuel mdecl cdecl) (cstr_args_type mdecl cdecl ind 0 u pars) with
            | tProd _ A _ =>
              option_map (fun a => mkApps (tConstruct ind 0 u) (pars ++ [a]))
                (readback_unboxed_at fuel A t)
            | _ => None
            end
          | None => None
          end
        else
          match t with
          | EAst.tConstruct ind' n' args =>
            let n := original_ordinal m ind' n' in
            match lookup_constructor Σ ind' n with
            | Some (mdecl, idecl, cdecl) =>
              let pars := firstn mdecl.(ind_npars) l in
              option_map (fun args' => mkApps (tConstruct ind' n u) (pars ++ args'))
                (readback_args_with (readback_unboxed_at fuel) (cstr_fuel mdecl cdecl)
                  (cstr_args_type mdecl cdecl ind' n u pars) args)
            | None => None
            end
          | _ => None
          end
      | _ => None
      end
    end.
End ReadbackUnboxed.
