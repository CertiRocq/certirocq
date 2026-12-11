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
From MetaRocq.Utils Require Import MRString MRSquash.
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

  Context {guard : PCUICWfEnvImpl.abstract_guard_impl}
          (next_id : positive)
          (prims : list (primitive * positive))
          (debug : bool).

  (** The constants that the program refers to: those of the bodies of its constants and of its
      main term. *)
  Definition program_deps (p : toplevel.LambdaBoxEAstTerm) : KernameSet.t :=
    fold_left (fun s d => match snd d with
                          | EAst.ConstantDecl {| EAst.cst_body := Some b |} =>
                              KernameSet.union (EAstUtils.term_global_deps b) s
                          | _ => s
                          end) (fst p) (EAstUtils.term_global_deps (snd p)).

  (** The axioms of [env] that are referred to ([used]) and not realized by primitives. The
      others are never looked up: these are the axioms on types that the typed erasure keeps,
      e.g. [PrimString.string] when an inductive type has a field of this type. *)
  Fixpoint find_axioms (used : KernameSet.t) acc (env : EAst.global_declarations) :=
    match env with
    | [] => acc
    | (kn, EAst.ConstantDecl {| EAst.cst_body := None |}) :: decls =>
        if List.find (fun prim => ReflectEq.eqb kn (fst prim).(prim_name)) prims then find_axioms used acc decls
        else if KernameSet.mem kn used then find_axioms used (kn :: acc) decls
        else find_axioms used acc decls
    | _ :: decls => find_axioms used acc decls
      end.

  Definition check_axioms (p : toplevel.LambdaBoxEAstTerm) : pipelineM Datatypes.unit :=
    match find_axioms (program_deps p) [] (fst p) with
    | [] => ret tt
    | l => failwith ("Axioms found, use Extract Constant to realize them in C: " ++ newline ++
      print_list string_of_kername ", " l)%bs
    end.

  (** [check_wf_glob], which tells which declaration is not well-formed (in the
      environment of those before it), or declared twice, for the error message of
      [check_wellformed] *)
  Fixpoint wf_glob_error {efl : EWellformed.EEnvFlags} (Σ : EAst.global_declarations) :
    EEnvMap.GlobalContextMap.t + (kername * string) :=
    match Σ with
    | [] => inl EEnvMap.GlobalContextMap.empty
    | (kn, d) :: Σ =>
      match wf_glob_error Σ with
      | inr e => inr e
      | inl m =>
        match option_None_dec (EEnvMap.GlobalContextMap.lookup_env m kn) with
        | left hl =>
          if wf_global_decl_map m d
          then inl (EEnvMap.GlobalContextMap.add m kn d (lookup_env_map_None_fresh m kn hl))
          else inr (kn, "is not well-formed")
        | right _ => inr (kn, "is declared twice")
        end
      end
    end.

  (** Checks that the erased program is well-formed w.r.t. the flags [efl], e.g. that it does
      not use features unsupported by CertiRocq (primitive arrays). *)
  Definition check_wellformed (efl : EWellformed.EEnvFlags) (p : toplevel.LambdaBoxEAstTerm) : pipelineM Datatypes.unit :=
    if check_wf_eprogram efl p then ret tt
    else
      let what := match wf_glob_error (efl := efl) (fst p) with
        | inr (kn, why) => ("the declaration " ++ string_of_kername kn ++ " " ++ why)%bs
        | inl _ => "the term of the program is not"%bs
        end in
      failwith ("The erased program is not well-formed (" ++ what ++ "): it uses features unsupported by CertiRocq (e.g. primitive arrays), or a remapping (CertiRocq Extract Inductive To Constants) made it refer to declarations that come after it")%bs.

  (* Erasure needs [hwt] and [hmap]. Extraction drops these proofs. *)
  Program Definition erase_program (econf : Erasure.erasure_configuration)
          (opts : LboxOptimizations) imap
          (p : Ast.Env.program)
          (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
          (hmap : is_true (wf_template_inductives_mapping (fst p) imap))
    : EAst.global_declarations * EAst.term :=
    run_erase_program (map (fun pr => (fst pr).(prim_name)) prims) econf opts (imap, p) _.
  Next Obligation.
    apply certirocq_erasure_pipeline_pre. unfold run_erase_program_pre.
    destruct Erasure.enable_typed_erasure;
    (split; [exact hmap|]; split; [exact hwt|];
    cbv [PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn untyped_normalization_pre];
    pose proof @PCUICSN.normalization;
    split; typeclasses eauto).
  Qed.

  Definition compile_LambdaBoxEAst (econf : Erasure.erasure_configuration)
    (opts : LboxOptimizations) imap
    (p : Ast.Env.program)
    (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
    (hmap : is_true (wf_template_inductives_mapping (fst p) imap))
    : pipelineM toplevel.LambdaBoxEAstTerm :=
    debug_msg "Erasing to LambdaBox (EAst)" ;;
    LiftCertiRocqTrans "LambdaBoxEAst" (fun _ => erase_program econf opts imap p hwt hmap) p.

  Definition CertiRocq_pipeline (o : Options) (p : Ast.Env.program)
    (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
    (hmap : is_true (wf_template_inductives_mapping (fst p) o.(inductives_mapping))) :=
    p <- compile_LambdaBoxEAst o.(erasure_config) o.(lbox_optimizations) o.(inductives_mapping) p hwt hmap ;;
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

Definition pipeline (o : Options) (p : Template.Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (wf_template_inductives_mapping (fst p) o.(inductives_mapping))) :=
  let genv := fst p in
  '(prs, next_id) <- register_prims next_id genv.(Ast.Env.declarations) ;;
  p <- CertiRocq_pipeline next_id prs false o p hwt hmap ;;
  compile_Clight prs p.

Definition pipeline_Wasm (o : Options) (p : Template.Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (wf_template_inductives_mapping (fst p) o.(inductives_mapping))) :=
  let genv := fst p in
  '(prs, next_id) <- register_prims next_id genv.(Ast.Env.declarations) ;;
  p <- CertiRocq_pipeline next_id prs false o p hwt hmap ;;
  compile_LambdaANF_to_Wasm prs p.

Definition default_opts : Options :=
  {| erasure_config := Erasure.default_erasure_config;
     lbox_optimizations := no_lbox_optimizations;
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
     unboxed_ctors := [];
     anf_overrides := [];
  |}.

Definition make_opts
           (erasure_config : Erasure.erasure_configuration)
           (lbox_optimizations : LboxOptimizations) (* λ□ optimisations *)
           (im : EProgram.inductives_mapping)
           (cps : bool)                              (* CPS or direct *)
           (args : nat)                              (* number of C args *)
           (anf_variant : nat)                       (* λ_ANF pipeline variant *)
           (o_level : nat)                           (* optimization level *)
           (time : bool) (time_anf : bool)           (* timing options *)
           (debug : bool)                            (* Debug log *)
           (toplevel_name : string)                  (* Name of the toplevel function ("body" by default) *)
           (prims : list primitive)  (* list of extracted constants *)
           (unboxed : list (string * string))        (* constructors to unbox *)
           (anf_overrides : list (AnfFlag * bool))   (* λANF settings turned on/off, in order *)
  : Options :=
  {| erasure_config := erasure_config;
     lbox_optimizations := lbox_optimizations;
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
     prims :=  prims;
     unboxed_ctors := unboxed;
     anf_overrides := anf_overrides |}.


Definition compile (opts : Options) (p : Template.Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (wf_template_inductives_mapping (fst p) opts.(inductives_mapping))) :=
  run_pipeline _ _ opts p (fun _ => pipeline opts p hwt hmap).


(** * For compiling to λ_ANF and printing out the code *)

Definition show_IR (opts : Options) (p : Template.Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (wf_template_inductives_mapping (fst p) opts.(inductives_mapping)))
  : (error string * string) :=
  let genv := fst p in
  let ir_term (_ : Template.Ast.Env.program) :=
      '(prims, next_id) <- register_prims next_id genv.(Ast.Env.declarations) ;;
      CertiRocq_pipeline next_id prims false opts p hwt hmap
  in
  let (perr, log) := run_pipeline _ _ opts p ir_term in
  match perr with
  | Ret p =>
    let '(pr, cenv, _, _, nenv, fenv, _,  e) := p in
    (Ret (cps_show.show_exp nenv cenv false e), log)
  | Err s => (Err s, log)
  end.


(** * For compiling lambda_ANF to Wasm *)
Definition compile_Wasm (opts : Options) (p : Template.Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (wf_template_inductives_mapping (fst p) opts.(inductives_mapping)))
  : (error string * string) :=
let (perr, log) := run_pipeline _ _ opts p (fun _ => pipeline_Wasm opts p hwt hmap) in
  match perr with
  | Ret p => (Ret (String.parse (binary_of_module p)), log)
  | Err s => (Err s, log)
  end.
