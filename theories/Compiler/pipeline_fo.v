(** * The compiler of [CertiRocq CompileIO]

    The pipelines compiling a program [g] once, to an open LambdaANF program whose single free
    variable is the runtime input: [CertiRocq_pipeline_fun] for [g : String.t -> String.t] and
    [CertiRocq_pipeline_fo] for [g : A -> B] with first-order types [A] and [B]
    ([pipeline_fo_plugin.v] gives the entry point of [CertiRocq CompileIO]).

    This file imports no proof file, so that building the compiler does not check the
    correctness proofs ([pipeline_fun.v], [pipeline_fo_io.v], which export this file). *)
From Stdlib Require Import ZArith List.
From MetaRocq.Common Require Import Transform BasicAst Kernames.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed EProgram.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure CheckWellformed.
From MetaRocq.Template Require TemplateProgram.
From MetaRocq.Utils Require Import utils bytestring.
From compcert Require Import lib.Maps.
From ExtLib Require Import Structures.Monad.
From CertiRocq.Common Require Import AstCommon compM Pipeline_utils.
From CertiRocq.LambdaANF Require Import term ctx set_util identifiers state toplevel.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf anf_convert_env.
From CertiRocq.Codegen Require LambdaANF_to_C.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_defs.
From CertiRocq.Compiler Require Import string_repr fo_sig fo_table.
From CertiRocq.Compiler Require fo_gen.
Import ListNotations Monads MonadNotation.
Import LambdaANF_to_C (functions).
Import fo_gen (fo_gen_checks, wrap_env).

(** * The application of a program to its input *)

(* [x] is the input. A thunk [f0] runs the globals [C_env] and returns the closure [h],
   whose body is the conversion of [e] with [tRel 0] named [y]; [h] is then applied to [x]. *)
Definition app_prog (func_tag : positive) (C_env C : exp_ctx) (r y h f0 k z x : var) : exp :=
  Efun (Fcons f0 func_tag []
          (C_env |[ Efun (Fcons h func_tag [y] (C |[ Ehalt r ]|) Fnil) (Ehalt h) ]|) Fnil)
       (Eletapp k f0 func_tag [] (Eletapp z k func_tag [x] (Ehalt z))).

(** * The pipeline for [g : String.t -> String.t] *)

(** ANF conversion of [main = tLambda na body] applied to the input [x := next_id]. *)
Section ConvertFun.
  Context (func_tag default_tag : positive) (prim_map : M.t primitive) (default_itag : positive)
          (next_id : positive) (prims : list (primitive * positive)).

  Definition fun_vars : var * var * var * var * var * var :=
    (next_id, (next_id + 1)%positive, (next_id + 2)%positive, (next_id + 3)%positive,
     (next_id + 4)%positive, (next_id + 5)%positive).

  Definition convert_fun_prog (tgm : conId_map) (gd : EAst.global_declarations) (main : EAst.term)
    : @compM' unit exp :=
    let '(x, y, h, f0, k, z) := fun_vars in
    '(cm, C_env) <- convert_global_decls func_tag default_tag prim_map tgm prims (fun _ => None) gd [] ;;
    match main with
    | tLambda _ body =>
      '(r, C) <- convert_anf func_tag default_tag prim_map tgm prims cm body
                   (add_var_name new_var_map y) None "main" ;;
      ret (app_prog func_tag C_env C r y h f0 k z x)
    | _ => failwith "convert_fun_anf: the program is not a lambda"
    end.

  Definition convert_fun_anf (ie : ienv) (gd : EAst.global_declarations) (main : EAst.term)
    : error exp * comp_data :=
    let tgm := top_tgm default_tag default_itag ie in
    let '(_, cenv, ctag, itag, _) := convert_env default_tag default_itag ie in
    let ftag := (func_tag + 1)%positive in
    let fenv : fun_env := M.set func_tag (1%N, (0%N::nil)) (M.empty _) in
    let comp_d := pack_data (next_id + 6)%positive ctag itag ftag cenv fenv (M.empty _) (M.empty nat) [] in
    let '(res_err, (comp_d', _)) := run_compM (convert_fun_prog tgm gd main) comp_d tt in
    (res_err, comp_d').
End ConvertFun.

Section Pipeline.
  Context (next_id : positive) (prims : list (primitive * positive)).

  Definition compile_LambdaANF_fun : CertiRocqTrans LambdaBoxEAstTerm LambdaANF_FullTerm :=
    fun src =>
      debug_msg "Translating from LambdaBox (EAst) to LambdaANF (ANF, open)" ;;
      LiftErrorCertiRocqTrans "LambdaANF ANF (open)"
        (fun (p : LambdaBoxEAstTerm) =>
           let prim_env := make_prim_env prims in
           let ie := inductive_env_east (fst p) in
           match convert_fun_anf fun_fun_tag default_ctor_tag prim_env default_ind_tag next_id
                   prims ie (List.rev (fst p)) (snd p) with
           | (compM.Ret e, data) =>
             let (_, ctag, itag, ftag, cenv, fenv, nenv, _, _) := data in
             Ret (M.empty _, prim_env, cenv, ctag, itag, nenv, fenv, M.empty _, e)
           | (compM.Err s, _) => Err s
           end) src.

  (** Code generation with imports needs the top-level functions to be closed. *)
  Definition check_closed_fundefs (p : LambdaANF_FullTerm) : pipelineM LambdaANF_FullTerm :=
    let '(_, _, _, _, _, _, _, _, e) := p in
    if PS.is_empty (fundefs_fv (functions e)) then ret p
    else failwith "The top-level functions are not closed".

  (** The pipeline for [g : String.t -> String.t]: the result is open in [next_id]. *)
  Definition CertiRocq_pipeline_fun (o : Options) (p : Ast.Env.program)
    (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
    (hmap : is_true (wf_template_inductives_mapping (fst p) o.(inductives_mapping)))
    : pipelineM LambdaANF_FullTerm :=
    p <- compile_LambdaBoxEAst prims o.(erasure_config) o.(lbox_optimizations) o.(inductives_mapping) p hwt hmap ;;
    check_axioms prims p ;;
    check_wellformed (certirocq_check_flags (match prims with [] => false | _ => true end)) p ;;
    p <- compile_LambdaANF_fun p ;;
    p <- compile_LambdaANF next_id p ;;
    check_closed_fundefs p.
End Pipeline.

(** * The pipeline for [g : A -> B], [A] and [B] first-order *)

Definition string_tgm (Σ : global_context) : conId_map :=
  top_tgm default_ctor_tag default_ind_tag (inductive_env_east Σ).

(** The open pipeline of [CertiRocq_pipeline_fun] on an erased program. *)
Definition CertiRocq_pipeline_lbox (next_id : positive) (q : LambdaBoxEAstTerm)
  : pipelineM LambdaANF_FullTerm :=
  check_wellformed (certirocq_check_flags false) q ;;
  r <- compile_LambdaANF_fun next_id [] q ;;
  r <- compile_LambdaANF next_id r ;;
  r <- check_closed_fundefs r ;;
  if check_string_layout (string_tgm q.1) (anf_cenv r) then ret r
  else failwith "Unexpected constructor layout of String.t or Byte.byte".

(** The key of a closed type [A] of [p] (e.g. [list nat]) *)
Definition fo_key (p : Ast.Env.program) (A : Ast.term) : fo_ty :=
  root_key (pcuic_env p) (pcuic_term p A).

(** The table of the types reachable from [A] and [B], if both are first-order. *)
Definition fo_table (p : Ast.Env.program) (A B : Ast.term) : option fo_sig :=
  if root_ok (pcuic_env p) (pcuic_term p A) && root_ok (pcuic_env p) (pcuic_term p B)
  then build_sig (pcuic_env p) [fo_key p A; fo_key p B]
  else None.

Section GuardFo.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
#[local] Remove Hints fake_guard_impl : typeclass_instances.

(** Erasure on the untyped route, with the inductives mapping [imap] *)
Definition compile_LambdaBoxEAst_wt (econf : Erasure.erasure_configuration)
  (opts : LboxOptimizations) (imap : EProgram.inductives_mapping) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (wf_template_inductives_mapping (fst p) imap))
  : pipelineM LambdaBoxEAstTerm :=
  debug_msg "Erasing to LambdaBox (EAst)" ;;
  if Erasure.enable_typed_erasure econf then failwith "Typed erasure is not supported"
  else LiftCertiRocqTrans "LambdaBoxEAst" (fun _ => erase_program_wt econf opts imap p hwt hmap) p.

(** [main : A -> B] for closed first-order types [A], [B], with the options [o] (as
    [CertiRocq_pipeline]: [hmap] says that their inductives mapping is well-formed). The table
    of [A] and [B] is reordered by the mapping, as the erased environment ([reorder_sig]). *)
Definition CertiRocq_pipeline_fo (o : Options) (next_id : positive) (A B : Ast.term)
  (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (wf_template_inductives_mapping (fst p) o.(inductives_mapping)))
  : pipelineM LambdaANF_FullTerm :=
  q <- compile_LambdaBoxEAst_wt o.(erasure_config) o.(lbox_optimizations) o.(inductives_mapping)
         p hwt hmap ;;
  check_wellformed (certirocq_check_flags false) q ;;
  match fo_table p A B with
  | Some sg0 =>
    let sg := reorder_sig o.(inductives_mapping) sg0 in
    if fo_gen_checks q.1 sg (fo_key p A) (fo_key p B)
    then CertiRocq_pipeline_lbox next_id (wrap_env q.1, fo_gen.wrap sg (fo_key p A) (fo_key p B) q.2)
    else failwith "Unsupported first-order signature"
  | None => failwith "Unsupported first-order types"
  end.

End GuardFo.
