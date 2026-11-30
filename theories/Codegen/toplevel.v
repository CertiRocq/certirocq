From Stdlib Require Import ZArith.
From CertiRocq Require Import LambdaANF.toplevel.
From CertiRocq Require Codegen.LambdaANF_to_C.
Require Import Common.Common Common.compM Common.Pipeline_utils.
Require Import ExtLib.Structures.Monad.

Import MonadNotation.

Definition Cprogram := (term_util.name_env * Clight.program * Clight.program)%type.

Definition add_prim_names (prims : list (primitive * positive)) (nenv : term_util.name_env) : term_util.name_env :=
  List.fold_left (fun map '(prim, p) => term.M.set p (nNamed prim.(prim_target)) map) prims nenv.

Definition Clight_trans_C bodyName prims (args : nat) (t : toplevel.LambdaANF_FullTerm) : error Cprogram * string :=
  let '(_, pr_env, cenv, _, _, nenv, _, _, prog) := t in
  match LambdaANF_to_C.compile bodyName LambdaANF_to_C.bodyId nil args pr_env prog cenv nenv with
  | Ret (nenv, header, prog) => (Ret (add_prim_names prims nenv, header, prog), ""%bs)
  | Err s => (Err s, ""%bs)
  end.


Definition compile_Clight prims : CertiRocqTrans toplevel.LambdaANF_FullTerm Cprogram :=
  fun s =>
    debug_msg "Translating from LambdaANF to C" ;;
    opts <- get_options ;;
    let args := c_args opts in
    LiftErrorLogCertiRocqTrans "Codegen" (Clight_trans_C opts.(body_name) prims args) s.
