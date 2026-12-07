(**********************************************************************)
(* CertiRocq                                                           *)
(* Copyright (c) 2022                                                 *)
(**********************************************************************)

open Pp
open Printer
open Metarocq_template_plugin.Ast_quoter
open AstCommon
open Plugin_utils

type flag = Eta | Indices_matter | Type_in_type | No_prop_sub_type | Quote_sharing

let quote_sharing flags = List.mem Quote_sharing flags

let checker_flags flags =
  let open Config0 in
  List.fold_left (fun f -> function
      | Eta -> { f with with_eta = true }
      | Indices_matter -> { f with indices_matter = true }
      | Type_in_type -> { f with check_univs = false }
      | No_prop_sub_type -> { f with prop_sub_type = false }
      | Quote_sharing -> f)
    { check_univs = true; prop_sub_type = true; indices_matter = false;
      lets_in_constructor_types = true; with_eta = false }
    flags

let quote ~opaque_access gr =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, c = Evd.fresh_global env sigma gr in
  (* As MetaRocq's SafeCheck: the fresh universes of the instance of [gr], when
     it is universe polymorphic, are declared in the environment of the quoted
     program, which only has the universes the term needs. *)
  let env =
    Environ.push_context_set ~strict:true (Evd.universe_context_set sigma) env in
  let term = Plugin_utils.quote_term_rec
               ~bypass:true ~opaque_access ~prims:[] env sigma (EConstr.to_constr sigma c) in
  term

let run_checker ~flags ~env_only ?library p =
  let b = Certirocqchk_plugin_wrapper.check ~flags ~env_only ?library
            (Obj.magic p) (* Go through a type equality *) in
  if b then () else CErrors.user_err Pp.(str"The program does not typecheck")

let check ~opaque_access ~flags gr =
  run_checker ~flags ~env_only:false (quote ~opaque_access gr)

(* The environment of the globals [grs]: their declarations and those of their
   dependencies, each once, in the order of their dependencies, quoted together. The
   quoted term, the application of the first global to the others (with fresh instances
   of their universes, declared as in [quote]), only collects them: it is not checked. The
   verified quotation (--quoting verified) quotes only globals, and its quotation of any
   global is the environment of the whole library, with those of its dependencies. *)
let quote_environment ~opaque_access grs =
  match grs with
  | [] -> assert false
  | gr :: _ when Plugin_utils.verified_quoting () -> quote ~opaque_access gr
  | _ ->
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, cs = List.fold_left_map (fun sigma gr -> Evd.fresh_global env sigma gr) sigma grs in
  let env =
    Environ.push_context_set ~strict:true (Evd.universe_context_set sigma) env in
  let term = match cs with
    | [] -> assert false
    | c :: cs -> EConstr.mkApp (c, Array.of_list cs) in
  Plugin_utils.quote_term_rec
    ~bypass:true ~opaque_access ~prims:[] env sigma (EConstr.to_constr sigma term)

(* The declarations that the check of a library checks, in its environment:
   - [Closure]: those of the library and of its dependencies that it needs, the
     environment that MetaRocq's quotation gives (with the verified quotation, as
     [All]);
   - [Library]: those of the library, the others being trusted, as Rocq's kernel when it
     compiles the library, and rocqchk -norec;
   - [All]: those of the library and of all its dependencies, as rocqchk. Only the
     verified quotation (--quoting verified) gives that environment. *)
type scope = Bootstrapped.scope = Closure | Library | All

let library_of_modpath mp =
  let rec root = function
    | Names.ModPath.MPfile dp -> dp
    | Names.ModPath.MPbound _ -> CErrors.anomaly Pp.(str "Checking a functor parameter")
    | Names.ModPath.MPdot (mp, _) -> root mp in
  root mp

(* Checks the globals [grs] and their dependencies, as rocqchk: their environment is
   checked once, from the empty one, each declaration in the environment of the ones
   before it; with [library], only the declarations of that library *)
let check_globals ~opaque_access ~flags ?library grs =
  if grs <> [] then begin
    let p = quote_environment ~opaque_access grs in
    if not (Plugin_utils.is_raw_program p) then begin
      let ({ Metarocq_template_plugin.Ast0.Env.declarations; _ }, _) =
        (Obj.magic p : Metarocq_template_plugin.Ast0.Env.program) in
      Feedback.msg_info
        Pp.(str "Checking an environment of " ++ int (List.length declarations) ++
            str " declarations")
    end;
    run_checker ~flags ~env_only:true ?library p
  end

(* The globals of the module [mp], with the declarations the scope checks *)
let check_scope ~opaque_access ~flags ~scope mp globals =
  if scope = All && not (Plugin_utils.verified_quoting ()) then
    CErrors.user_err
      Pp.(str "Checking all the dependencies of a library needs the verified quotation\
              \ (--quoting verified)");
  let library = match scope with
    | Library -> Some (library_of_modpath mp)
    | Closure | All -> None in
  check_globals ~opaque_access ~flags ?library globals

(* The constants and inductive types of the module [mp] and of its submodules, in the
   order of their declarations, with the names the kernel knows them by. Functors are
   skipped, but not the modules that applying them produces (their signature is a
   structure, of the definitions instantiated with the arguments). Module types and
   rewrite rules are skipped too. *)
let rec structure_globals mp struc =
  let open Names in
  List.concat_map (fun (l, field) ->
      let kn = KerName.make mp l in
      match field with
      | Declarations.SFBconst _ -> [GlobRef.ConstRef (Global.constant_of_delta_kn kn)]
      | Declarations.SFBmind _ -> [GlobRef.IndRef (Global.mind_of_delta_kn kn, 0)]
      | Declarations.SFBmodule _ -> module_globals (MPdot (mp, l))
      | Declarations.SFBrules _ | Declarations.SFBmodtype _ -> [])
    struc

(* The globals of a module, or of the library being defined (by the certirocq command,
   which interprets a source file), whose structure the kernel keeps in reverse
   order *)
and module_globals mp =
  if Names.ModPath.equal mp (Global.current_modpath ()) then
    structure_globals mp
      (List.rev (Safe_typing.structure_body_of_safe_env (Global.safe_env ())))
  else
  match Mod_declarations.mod_type (Global.lookup_module mp) with
  | Declarations.NoFunctor struc -> structure_globals mp struc
  | Declarations.MoreFunctor _ -> []

let check_module ~opaque_access ~flags ?(scope=Closure) mp =
  let globals = module_globals mp in
  check_scope ~opaque_access ~flags ~scope mp globals;
  Feedback.msg_notice
    Pp.(str "Checked " ++ int (List.length globals) ++ str " definitions of " ++
        Names.ModPath.print mp ++ str ".")

(* For the certirocq command, which does not link this plugin *)
let () = Bootstrapped.register_checker { Bootstrapped.module_globals; check; check_scope }
