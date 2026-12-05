From Stdlib Require Import ZArith.
From CertiRocq Require Import LambdaANF.toplevel.
From CertiRocq Require Codegen.LambdaANF_to_C.
Require Import Common.Common Common.compM Common.Pipeline_utils.
Require Import ExtLib.Structures.Monad.

Import MonadNotation.

Definition Cprogram := (term_util.name_env * Clight.program * Clight.program)%type.

Definition add_prim_names (prims : list (primitive * positive)) (nenv : term_util.name_env) : term_util.name_env :=
  List.fold_left (fun map '(prim, p) => term.M.set p (nNamed prim.(prim_target)) map) prims nenv.

(* The constructors of [cenv] with the names [names], of an inductive and a constructor. A
   name that is not in [cenv] is ignored, and one that two inductives have is an error. *)
Definition unboxed_tags (names : list (string * string)) (cenv : term.ctor_env)
  : error (term.M.t unit) :=
  let named (n : BasicAst.name) (s : string) :=
    match n with
    | nNamed s' => String.eqb s s'
    | nAnon => false
    end in
  List.fold_left
    (fun acc '(ind, c) =>
       m <- acc ;;
       let ts := term.M.fold (fun ts t info =>
                                if andb (named (term.ctor_ind_name info) ind)
                                        (named (term.ctor_name info) c)
                                then (t, term.ctor_ind_tag info) :: ts else ts) cenv [] in
       match ts with
       | [] => Ret m
       | [(t, _)] => Ret (term.M.set t tt m)
       | _ => Err ("Codegen: the unboxed constructor " ++ ind ++ "." ++ c ++
                   " has the name of several constructors")
       end) names (Ret (term.M.empty unit)).

(* Runs the C code generator on the LambdaANF program, and names the registered primitives *)
Definition compile_Clight prims : CertiRocqTrans toplevel.LambdaANF_FullTerm Cprogram :=
  fun s =>
    debug_msg "Translating from LambdaANF to C" ;;
    opts <- get_options ;;
    LiftErrorLogCertiRocqTrans "Codegen"
      (fun '(_, pr_env, cenv, _, _, nenv, _, _, prog) =>
         match unboxed_tags opts.(unboxed_ctors) cenv with
         | Err msg => (Err msg, ""%bs)
         | Ret unboxed =>
         match LambdaANF_to_C.compile opts.(body_name) LambdaANF_to_C.bodyId nil (c_args opts)
                                      pr_env prog cenv unboxed nenv with
         | Ret (nenv, header, prog) => (Ret (add_prim_names prims nenv, header, prog), ""%bs)
         | Err msg => (Err msg, ""%bs)
         end end) s.
