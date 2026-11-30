From Stdlib Require Import ZArith.
From CertiRocq Require Import LambdaANF.toplevel.
From CertiRocq Require Codegen.LambdaANF_to_C.
Require Import Common.Common Common.compM Common.Pipeline_utils.
Require Import ExtLib.Structures.Monad.

Import MonadNotation.

Definition Cprogram := (term_util.name_env * Clight.program * Clight.program)%type.

Definition add_prim_names (prims : list (primitive * positive)) (nenv : term_util.name_env) : term_util.name_env :=
  List.fold_left (fun map '(prim, p) => term.M.set p (nNamed prim.(prim_target)) map) prims nenv.

(* Runs the C code generator on the LambdaANF program, and names the registered primitives *)
Definition compile_Clight prims : CertiRocqTrans toplevel.LambdaANF_FullTerm Cprogram :=
  fun s =>
    debug_msg "Translating from LambdaANF to C" ;;
    opts <- get_options ;;
    LiftErrorLogCertiRocqTrans "Codegen"
      (fun '(_, pr_env, cenv, _, _, nenv, _, _, prog) =>
         match LambdaANF_to_C.compile opts.(body_name) LambdaANF_to_C.bodyId nil (c_args opts)
                                      pr_env prog cenv nenv with
         | Ret (nenv, header, prog) => (Ret (add_prim_names prims nenv, header, prog), ""%bs)
         | Err msg => (Err msg, ""%bs)
         end) s.
