(** * Entry point [compile_fo_io] of [CertiRocq CompileIO] *)

From Stdlib Require Import List PArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Template Require Ast ReflectAst TemplateProgram.
From MetaRocq.Common Require config.
From MetaRocq.Utils Require Import MRSquash.
From MetaRocq.ErasurePlugin Require Erasure.
From Stdlib Require ProofIrrelevance.
From compcert Require Clight Ctypes Maps.
From ExtLib Require Import Structures.Monad.
From CertiRocq.Common Require Import AstCommon compM Pipeline_utils.
From CertiRocq.LambdaANF Require Import term_util.
From CertiRocq.Codegen Require Import LambdaANF_to_C Harness Harness_input.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_defs.
From CertiRocq.Compiler Require Import fo_sig pipeline_fo fo_io_checks.
Import ListNotations MonadNotation.

Local Open Scope bs_scope.

(** Unfolds the constants (with beta and zeta) of a type, e.g. [T := list nat] *)
Fixpoint unfold_ty (Σ : Ast.Env.global_env) (fuel : nat) (t : Ast.term) : Ast.term :=
  match fuel with
  | 0 => t
  | S fuel =>
    match t with
    | Ast.tConst kn u =>
      match Ast.Env.lookup_env Σ kn with
      | Some (Ast.Env.ConstantDecl {| Ast.Env.cst_body := Some b |}) =>
        unfold_ty Σ fuel (Ast.subst_instance_constr u b)
      | _ => t
      end
    | Ast.tApp f args =>
      let args := map (unfold_ty Σ fuel) args in
      match unfold_ty Σ fuel f, args with
      | Ast.tLambda _ _ b, a :: args => unfold_ty Σ fuel (Ast.mkApps (Ast.subst10 a b) args)
      | f, _ => Ast.mkApps f args
      end
    | Ast.tLetIn _ b _ t => unfold_ty Σ fuel (Ast.subst10 b t)
    | Ast.tCast t _ _ => unfold_ty Σ fuel t
    | _ => t
    end
  end.

Definition unfold_fuel := 1000.

(** [A] and [B] of the constant [f : A -> B] ([B] closed, i.e. a non-dependent arrow) *)
Definition const_arrow_types (Σ : Ast.Env.global_env) (kn : kername) : option (Ast.term * Ast.term) :=
  match Ast.Env.lookup_env Σ kn with
  | Some (Ast.Env.ConstantDecl cb) =>
    match cb.(Ast.Env.cst_type) with
    | Ast.tProd _ A B => if Ast.closedn 0 A && Ast.closedn 0 B then Some (A, B) else None
    | _ => None
    end
  | _ => None
  end.

(** The body [let _ := c_1 in ... let _ := c_n in f (tRel n)] of the wrapper, with [n]
    the number of [let]s: the constant [f] *)
Fixpoint wrapper_head (k : nat) (t : Ast.term) : option kername :=
  match t with
  | Ast.tLetIn _ _ _ t => wrapper_head (S k) t
  | Ast.tApp (Ast.tConst kn _) [Ast.tRel n] => if n =? k then Some kn else None
  | _ => None
  end.

(** [A] and [B] of the main term (constant or the plugin's wrapper), constants unfolded. *)
Definition fo_arrow_types (p : Ast.Env.program) : option (Ast.term * Ast.term) :=
  let unf '(A, B) := (unfold_ty p.1 unfold_fuel A, unfold_ty p.1 unfold_fuel B) in
  match p.2 with
  | Ast.tConst kn _ => option_map unf (const_arrow_types p.1 kn)
  | Ast.tLambda _ A' t =>
    match wrapper_head 0 t with
    | Some kn =>
      match const_arrow_types p.1 kn with
      | Some (A, B) => if A == A' then Some (unf (A, B)) else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

(** The names of the identifiers of the harness, for printing *)
Definition add_names (l : list (AST.ident * string)) (nenv : name_env) : name_env :=
  fold_left (fun m '(x, s) => Maps.PTree.set x (nNamed s) m) l nenv.

(** The names of the runtime helpers of [Harness.helper_defs], which CompCert provides *)
Definition helper_names : list (AST.ident * string) :=
  map (fun '(x, d) => (x, match d with
                          | AST.Gfun (Ctypes.External (AST.EF_runtime s _) _ _ _) => bytestring.String.of_string s
                          | _ => "unknown_helper"
                          end)) helper_defs.

(** The compiler of [certirocq_fo_io], for [next_id], [nparam := c_args o] and
    [prims := the primitives of r] *)
Definition compile_fo_io_after (r : LambdaANF_FullTerm)
  : pipelineM (name_env * Clight.program) :=
  o <- get_options ;;
  let '(_, prims, _, _, _, nenv, _, _, _) := r in
  if Nat.eqb (c_args o) 0 then failwith "CompileIO needs at least one C argument (--c-args)"
  else
  match LambdaANF_to_C.compile (body_name o) bodyId [next_id] (c_args o) prims (anf_exp r) (anf_cenv r) (Maps.PTree.empty unit) nenv with
  | compM.Ret (names, _, prog) =>
    match make_harness_input_program (Ctypes.prog_defs prog) with
    | compM.Ret pc => ret (add_names (helper_names ++ harness_names ++ harness_input_names) names, pc)
    | compM.Err s => failwith ("Input harness: " ++ s)
    end
  | compM.Err s => failwith s
  end.

(** The decidable hypotheses of [certirocq_fo_io] (see [fo_io_checks.v]). *)
Definition fo_io_hyp_checks (p : Ast.Env.program) : pipelineM unit :=
  o <- get_options ;;
  if negb (options_check (erasure_config o)) then
    failwith "CompileIO: needs untyped erasure without unsafe passes"
  else match unboxed_ctors o with
  | _ :: _ => failwith "CompileIO: does not support unboxed constructors"
  | [] =>
    if negb (axiom_free_b p.1) then failwith "CompileIO: the program depends on axioms"
    else if negb (expanded_check p) then
      failwith "CompileIO: the main term is not eta-expanded"
    else ret tt
  end.

Section GuardPlugin.
Context {guard : PCUICWfEnvImpl.abstract_guard_impl}.
#[local] Remove Hints Erasure.fake_guard_impl : typeclass_instances.

Definition compile_fo_io_verified (o : Options) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (Erasure.wf_template_inductives_mapping (fst p) o.(inductives_mapping)))
  : pipelineM (name_env * Clight.program) :=
  match fo_arrow_types p with
  | Some (A, B) =>
    fo_io_hyp_checks p ;;
    r <- CertiRocq_pipeline_fo o next_id A B p hwt hmap ;;
    compile_fo_io_after r
  | None => failwith "CompileIO expects a constant of type A -> B (B not depending on the argument)"
  end.

(** The verified compiler, for a typing proof [hwt] of [p] and a proof [hmap] that the
    inductives mapping of [opts] is well-formed (see [compile_io_correct.v]) *)
Definition compile_fo_io_wt (opts : Options) (p : Ast.Env.program)
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
  (hmap : is_true (Erasure.wf_template_inductives_mapping (fst p) opts.(inductives_mapping)))
  : error (name_env * Clight.program) * string :=
  run_pipeline _ _ opts p (fun _ => compile_fo_io_verified opts p hwt hmap).
End GuardPlugin.

(** ** Entry point: typing from [assume_that_we_only_erase_on_welltyped_programs],
    guard [fake_guard_impl] *)

Definition compile_fo_io (opts : Options) (p : Ast.Env.program)
  (hmap : is_true (Erasure.wf_template_inductives_mapping (fst p) opts.(inductives_mapping)))
  : error (name_env * Clight.program) * string :=
  @compile_fo_io_wt Erasure.fake_guard_impl opts p
    (@Erasure.assume_that_we_only_erase_on_welltyped_programs config.extraction_checker_flags p)
    hmap.

(** The plugin runs [compile_fo_io_wt] (proof irrelevance; uses the axiom). *)
Lemma compile_fo_io_eq opts p hwt hmap :
  compile_fo_io opts p hmap = @compile_fo_io_wt Erasure.fake_guard_impl opts p hwt hmap.
Proof. unfold compile_fo_io. f_equal. apply ProofIrrelevance.proof_irrelevance. Qed.
