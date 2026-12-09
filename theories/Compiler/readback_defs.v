(** * Definitions of the readback used by the plugins

    The definitions of [readback.v], [readback_raw.v] and [readback_pipeline.v] that the
    plugins use to read back the values in memory of compiled programs (CertiRocq Eval,
    certirocq eval --verified, see [plugins/cplugin/extraction.v]), and those of
    [readback_unbox.v], which [readback_unbox_defs.v] gives: this file imports no proof
    file, so that building the plugins does not check the correctness proofs of the
    readback, nor those of the pipeline. The proof files export it. *)

From Stdlib Require Import ssreflect ssrbool List NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.Erasure Require EAst EPrimitive EProgram.
From MetaRocq.ErasurePlugin Require Import Readback.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From MetaRocq.Template Require AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Require Import Common.Common Common.Pipeline_utils.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env.
Require Import LambdaANF.term LambdaANF.toplevel.
From CertiRocq Require Import pipeline_defs.
From CertiRocq Require Export readback_unbox_defs.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.

Import ListNotations.

(** ** Readback of the constructor tags ([readback.v]) *)

(** The constructor of the tag [tg]: the first constructor of [tgm] that [dcon_to_tag]
    maps to [tg]. *)
Definition has_tag (tgm : conId_map) (tg : ctor_tag) (e : dcon * ind_tag * ctor_tag) : bool :=
  let '(dc, _, _) := e in
  match dcon_to_tag dc tgm with
  | Some tg' => Pos.eqb tg' tg
  | None => false
  end.

Definition tag_to_dcon (tgm : conId_map) (tg : ctor_tag) : option dcon :=
  option_map (fun '(dc, _, _) => dc) (find (has_tag tgm tg) tgm).

Section ReadbackVal.
  Context (tgm : conId_map).

  (** The erased value that the LambdaANF value [v] represents: a tree of constructors.
      Functions are not read back. *)
  Fixpoint readback_val (v : LambdaANF.term.val) : option EAst.term :=
    match v with
    | Vconstr tag vs =>
      match tag_to_dcon tgm tag with
      | Some (ind, c) =>
        let fix readback_vals (vs : list LambdaANF.term.val) : option (list EAst.term) :=
          match vs with
          | [] => Some []
          | v :: vs =>
            match readback_val v, readback_vals vs with
            | Some t, Some ts => Some (t :: ts)
            | _, _ => None
            end
          end in
        option_map (EAst.tConstruct ind (N.to_nat c)) (readback_vals vs)
      | None => None
      end
    | Vprim p => Some (EAst.tPrim (prim_val_of_primitive_value p))
    | _ => None
    end.

  (** The readback of the arguments of a constructor *)
  Fixpoint readback_vals (vs : list LambdaANF.term.val) : option (list EAst.term) :=
    match vs with
    | [] => Some []
    | v :: vs =>
      match readback_val v, readback_vals vs with
      | Some t, Some ts => Some (t :: ts)
      | _, _ => None
      end
    end.
End ReadbackVal.

(** ** Readback of the values in memory ([readback_raw.v]) *)

(** A constructor without arguments is its ordinal, and the others are a block of their
    arguments whose header gives their ordinal *)
Inductive raw : Type :=
| RConst (ord : nat)
| RBlock (ord : nat) (fields : list raw).

(** The depth of a value, which bounds the fuel of its readback when there are no unboxed
    constructors *)
Fixpoint raw_depth (r : raw) : nat :=
  match r with
  | RConst _ => 1
  | RBlock _ rs => S (fold_right (fun r n => Nat.max (raw_depth r) n) 0 rs)
  end.

(** The constructor of ordinal [ord] among those with ([const = true]) or without
    arguments of numbers of arguments [ks], counting from [c] *)
Fixpoint find_ctor (const : bool) (ks : list nat) (ord c : nat) : option nat :=
  match ks with
  | [] => None
  | k :: ks =>
    if Bool.eqb (Nat.eqb k 0) const then
      match ord with
      | 0 => Some c
      | S ord => find_ctor const ks ord (S c)
      end
    else find_ctor const ks ord (S c)
  end.

(** The constructor of the inductive type [ind] of [ie] that the value [r] represents,
    with its arguments *)
Definition decode_raw (ie : ienv) (ind : inductive) (r : raw) : option (nat * list raw) :=
  match lookup_env_east ie (inductive_mind ind) with
  | Some pack =>
    match nth_error pack (inductive_ind ind) with
    | Some ity =>
      match r with
      | RConst ord => option_map (fun c => (c, [])) (find_ctor true (ityp_arities ity) ord 0)
      | RBlock ord rs => option_map (fun c => (c, rs)) (find_ctor false (ityp_arities ity) ord 0)
      end
    | None => None
    end
  | None => None
  end.

Section ReadbackRaw.
  Context (Σ : global_env) (Σer : EAst.global_context) (m : EProgram.inductives_mapping)
    (ie : ienv).

  Notation unboxable ind := (ErasureFirstorder.is_unboxable_ctor Σer ind 0).

  Fixpoint readback_raw_at (fuel : nat) (T : term) (r : raw) : option term :=
    match fuel with
    | 0 => None
    | S fuel =>
      match decompose_app T with
      | (tInd ind u, l) =>
        if unboxable ind then
          (* [r] is the argument of the unboxed constructor *)
          match lookup_constructor Σ ind 0 with
          | Some (mdecl, idecl, cdecl) =>
            let pars := firstn mdecl.(ind_npars) l in
            match skip_lets (cstr_fuel mdecl cdecl) (cstr_args_type mdecl cdecl ind 0 u pars) with
            | tProd _ A _ =>
              option_map (fun a => mkApps (tConstruct ind 0 u) (pars ++ [a]))
                (readback_raw_at fuel A r)
            | _ => None
            end
          | None => None
          end
        else
          match decode_raw ie ind r with
          | Some (n', rs) =>
            (* the constructor of the source program *)
            let n := original_ordinal m ind n' in
            match lookup_constructor Σ ind n with
            | Some (mdecl, idecl, cdecl) =>
              let pars := firstn mdecl.(ind_npars) l in
              option_map (fun args' => mkApps (tConstruct ind n u) (pars ++ args'))
                (readback_args_with (readback_raw_at fuel) (cstr_fuel mdecl cdecl)
                  (cstr_args_type mdecl cdecl ind n u pars) rs)
            | None => None
            end
          | None => None
          end
      | _ => None
      end
    end.
End ReadbackRaw.

(** ** Readback of the values of CertiRocq's pipeline ([readback_pipeline.v]) *)

(** The readback of the LambdaANF value [v] computed by the compilation of [p], at the
    expected type [T], with [fuel] for the unboxed constructors *)
Definition certirocq_readback (o : Options) (p : Ast.Env.program) hwt hmap
  (T : PCUICAst.term) (fuel : nat) (v : LambdaANF.term.val) : option PCUICAst.term :=
  match readback_val (erased_tag_map o p hwt hmap) v with
  | Some t => readback_unboxed_at (pcuic_env p) (erased_program o p hwt hmap).1
    (Pipeline_utils.inductives_mapping o) fuel T t
  | None => None
  end.

(** The inductive types of the erased program, and the table of their constructors, which
    gives their ordinals *)
Definition erased_ienv (o : Options) (p : Ast.Env.program) hwt hmap : ienv :=
  inductive_env_east (erased_program o p hwt hmap).1.

Definition erased_cenv (o : Options) (p : Ast.Env.program) hwt hmap : ctor_env :=
  top_cenv default_ctor_tag default_ind_tag (erased_ienv o p hwt hmap).

(** The readback of the value [r] in the memory of the compiled program, at the expected
    type [T] *)
Definition certirocq_readback_raw (o : Options) (p : Ast.Env.program) hwt hmap
  (T : PCUICAst.term) (fuel : nat) (r : raw) : option PCUICAst.term :=
  readback_raw_at (pcuic_env p) (erased_program o p hwt hmap).1
    (Pipeline_utils.inductives_mapping o) (erased_ienv o p hwt hmap) fuel T r.

(** The values of the type [T] are trees of constructors, which the plugins can read in
    memory without knowing their types: [T] is a first-order inductive type, whose
    constructors only have arguments of first-order inductive types *)
Definition firstorder_value_type (p : Ast.Env.program) (T : Ast.term) : bool :=
  match AstUtils.decompose_app T with
  | (Ast.tInd i _, _) =>
    ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i
  | _ => false
  end.

(** [f fuel], or with twice as much fuel, [tries] times at most *)
Fixpoint readback_retry {A} (f : nat -> option A) (fuel tries : nat) : option A :=
  match f fuel with
  | Some t => Some t
  | None =>
    match tries with
    | 0 => None
    | S tries => readback_retry f (2 * fuel) tries
    end
  end.

(** The readback of the value [r] in memory computed by the program [p] compiled with the
    options [o], at the type [T] of the program, as a Template term. It erases the program
    again, to know its unboxed constructors and the ordinals of its constructors. *)
Definition certirocq_readback_template (o : Options) (p : Ast.Env.program) hwt hmap
  (T : Ast.term) (r : raw) : option Ast.term :=
  let Σ := pcuic_env p in
  let Σer := (erased_program o p hwt hmap).1 in
  let ie := inductive_env_east Σer in
  let T' := pcuic_term p T in
  option_map PCUICToTemplate.trans
    (readback_retry (fun fuel => readback_raw_at Σ Σer (Pipeline_utils.inductives_mapping o) ie
      fuel T' r) (raw_depth r + #|ie| + 1) 4).
