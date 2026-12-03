From Wasm Require Import binary_format_printer.

Require Export LambdaANF.toplevel Codegen.toplevel CodegenWasm.toplevel.
Require Import compcert.lib.Maps.
From Stdlib Require Import ZArith.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From Stdlib Require Import List.
Require Import maps_util.
Require Import Glue.glue.
Require Import ExtLib.Structures.Monad.
Require Import MetaRocq.Common.BasicAst.
From MetaRocq.Erasure Require Import EAst Erasure.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.ErasurePlugin Require Import CheckWellformed.
From MetaRocq.Utils Require Import MRString.
From CertiRocq Require Import metarocq_pipeline.
Import Monads.
Import MonadNotation.
Import ListNotations.

(* Axioms that are only realized in ocaml *)
Axiom (print_Clight : Clight.program -> Datatypes.unit).
Axiom (print_Clight_names_dest_imports : Clight.program -> list (positive * name) -> String.string -> list String.string -> Datatypes.unit).
Axiom (print : String.string -> Datatypes.unit).

(** * Constants realized in the target code *)

(* Picks an identifier for each primitive for internal representation *)
Fixpoint pick_prim_ident (id : positive) (prs : primitives)
  : list (primitive * positive) * positive :=
  match prs with
  | [] => ([], id)
  | pr :: prs =>
    let next_id := (id + 1)%positive in
    let (prs', id') := pick_prim_ident next_id prs in
    ((pr, id) :: prs', id')
  end.

Definition register_prims (id : positive) (env : Ast.Env.global_declarations) : pipelineM (list (primitive * positive) * positive) :=
  o <- get_options ;;
  ret (pick_prim_ident id (prims o)).

(** * CertiRocq's Compilation Pipeline, without code generation *)

Section Pipeline.

  Axiom assume_wellformed_inductives_mapping :
    forall Σ (ip : EProgram.inductives_mapping),
      is_true (wf_template_inductives_mapping Σ ip).

  Context (next_id : positive)
          (prims : list (primitive * positive))
          (debug : bool).

  Fixpoint find_axioms acc (env : EAst.global_declarations) :=
    match env with
    | [] => acc
    | (kn, EAst.ConstantDecl {| EAst.cst_body := None |}) :: decls =>
        if List.find (fun prim => ReflectEq.eqb kn (fst prim).(prim_name)) prims then find_axioms acc decls
        else find_axioms (kn :: acc) decls
    | _ :: decls => find_axioms acc decls
      end.

  Definition check_axioms (p : toplevel.LambdaBoxEAstTerm) : pipelineM Datatypes.unit :=
    match find_axioms [] (fst p) with
    | [] => ret tt
    | l => failwith ("Axioms found, use Extract Constant to realize them in C: " ++ newline ++
      print_list string_of_kername ", " l)%bs
    end.

  (** Checks that the erased program is well-formed w.r.t. the flags [efl], e.g. that it does
      not use features unsupported by CertiRocq (primitive arrays). *)
  Definition check_wellformed (efl : EWellformed.EEnvFlags) (p : toplevel.LambdaBoxEAstTerm) : pipelineM Datatypes.unit :=
    if check_wf_eprogram efl p then ret tt
    else failwith "The erased program is not well-formed: it uses features unsupported by CertiRocq (e.g. primitive arrays)".

  Program Definition erase_program (econf : Erasure.erasure_configuration) imap
          (p : Ast.Env.program) : EAst.global_declarations * EAst.term :=
    run_erase_program (map (fun pr => (fst pr).(prim_name)) prims) econf (imap, p) _.
  Next Obligation.
    apply certirocq_erasure_pipeline_pre. unfold run_erase_program_pre.
    destruct Erasure.enable_typed_erasure;
    (split;
    [now eapply assume_wellformed_inductives_mapping|];
    split;
    [now eapply assume_that_we_only_erase_on_welltyped_programs|];
    cbv [PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn untyped_normalization_pre];
    pose proof @PCUICSN.normalization;
    split; typeclasses eauto).
  Qed.

  Definition compile_LambdaBoxEAst (econf : Erasure.erasure_configuration) imap
    : CertiRocqTrans (Ast.Env.program) toplevel.LambdaBoxEAstTerm :=
    fun src =>
      debug_msg "Erasing to LambdaBox (EAst)" ;;
      LiftCertiRocqTrans "LambdaBoxEAst" (erase_program econf imap) src.

  Definition CertiRocq_pipeline (p : Ast.Env.program) :=
    o <- get_options ;;
    p <- compile_LambdaBoxEAst o.(erasure_config) o.(inductives_mapping) p ;;
    check_axioms p ;;
    (* Axioms are only allowed when they can be realized by registered primitives *)
    check_wellformed (certirocq_check_flags (match prims with [] => false | _ => true end)) p ;;
    p <- (if direct o
          then compile_LambdaANF_ANF next_id prims p
          else compile_LambdaANF_CPS next_id prims p) ;;
    if debug then compile_LambdaANF_debug next_id p  (* For debugging intermediate states of the λanf pipeline *)
    else compile_LambdaANF next_id p.


End Pipeline.

Definition next_id := 100%positive.

(** * The main CertiRocq pipeline, with MetaRocq's erasure and C-code generation *)

Definition pipeline (p : Template.Ast.Env.program) :=
  let genv := fst p in
  '(prs, next_id) <- register_prims next_id genv.(Ast.Env.declarations) ;;
  p <- CertiRocq_pipeline next_id prs false p ;;
  compile_Clight prs p.

Definition pipeline_Wasm (p : Template.Ast.Env.program) :=
  let genv := fst p in
  '(prs, next_id) <- register_prims next_id genv.(Ast.Env.declarations) ;;
  p <- CertiRocq_pipeline next_id prs false p ;;
  compile_LambdaANF_to_Wasm prs p.

Definition default_opts : Options :=
  {| erasure_config := Erasure.default_erasure_config;
     inductives_mapping := [];
     direct := true;
     c_args := 5;
     anf_variant := 0;
     show_anf := false;
     o_level := 0;
     time := false;
     time_anf := false;
     debug := false;
     Pipeline_utils.body_name := "body";
     prims := [];
  |}.

Definition make_opts
           (erasure_config : Erasure.erasure_configuration)
           (im : EProgram.inductives_mapping)
           (cps : bool)                              (* CPS or direct *)
           (args : nat)                              (* number of C args *)
           (anf_variant : nat)                       (* λ_ANF pipeline variant *)
           (o_level : nat)                           (* optimization level *)
           (time : bool) (time_anf : bool)           (* timing options *)
           (debug : bool)                            (* Debug log *)
           (toplevel_name : string)                  (* Name of the toplevel function ("body" by default) *)
           (prims : list primitive)  (* list of extracted constants *)
  : Options :=
  {| erasure_config := erasure_config;
     inductives_mapping := im;
     direct := negb cps;
     c_args := args;
     anf_variant := anf_variant;
     show_anf := false;
     o_level := o_level;
     time := time;
     time_anf := time_anf;
     debug := debug;
     Pipeline_utils.body_name := toplevel_name;
     prims :=  prims |}.


Definition compile (opts : Options) (p : Template.Ast.Env.program) :=
  run_pipeline _ _ opts p pipeline.


(** * For compiling to λ_ANF and printing out the code *)

Definition show_IR (opts : Options) (p : Template.Ast.Env.program) : (error string * string) :=
  let genv := fst p in
  let ir_term p :=
      '(prims, next_id) <- register_prims next_id genv.(Ast.Env.declarations) ;;
      CertiRocq_pipeline next_id prims false p
  in
  let (perr, log) := run_pipeline _ _ opts p ir_term in
  match perr with
  | Ret p =>
    let '(pr, cenv, _, _, nenv, fenv, _,  e) := p in
    (Ret (cps_show.show_exp nenv cenv false e), log)
  | Err s => (Err s, log)
  end.


(** * For compiling lambda_ANF to Wasm *)
Definition compile_Wasm (opts : Options) (p : Template.Ast.Env.program) : (error string * string) :=
let (perr, log) := run_pipeline _ _ opts p pipeline_Wasm in
  match perr with
  | Ret p => (Ret (String.parse (binary_of_module p)), log)
  | Err s => (Err s, log)
  end.
