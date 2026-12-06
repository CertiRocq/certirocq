(**********************************************************************)
(* CertiRocq                                                           *)
(* Copyright (c) 2022                                                 *)
(**********************************************************************)

open Pp
open Printer
open Metarocq_template_plugin.Ast_quoter
open AstCommon
open Plugin_utils

type flag = Eta | Indices_matter | Type_in_type | No_prop_sub_type

let checker_flags flags =
  let open Config0 in
  List.fold_left (fun f -> function
      | Eta -> { f with with_eta = true }
      | Indices_matter -> { f with indices_matter = true }
      | Type_in_type -> { f with check_univs = false }
      | No_prop_sub_type -> { f with prop_sub_type = false })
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
  let term = Metarocq_template_plugin.Ast_quoter.quote_term_rec
               ~bypass:true ~opaque_access env sigma (EConstr.to_constr sigma c) in
  term

let check ~opaque_access ~flags gr =
  (* Quote Coq term *)
  let p = quote ~opaque_access gr in
  let b = Certirocqchk_plugin_wrapper.check ~flags (Obj.magic p) (* Go through a type equality *) in
  if b then () else CErrors.user_err Pp.(str"The program does not typecheck")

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

let check_module ~opaque_access ~flags mp =
  let globals = module_globals mp in
  let failures =
    List.filter (fun gr ->
        let name = Printer.pr_global gr in
        match check ~opaque_access ~flags gr with
        | () -> Feedback.msg_notice Pp.(name ++ str ": ok"); false
        | exception e when CErrors.noncritical e ->
          let e = Exninfo.capture e in
          Feedback.msg_warning Pp.(name ++ str ": " ++ CErrors.iprint e); true)
      globals
  in
  let n = List.length globals in
  match failures with
  | [] ->
    Feedback.msg_notice
      Pp.(str "Checked " ++ int n ++ str " definitions of " ++ Names.ModPath.print mp ++ str ".")
  | _ ->
    CErrors.user_err
      Pp.(int (List.length failures) ++ str " of the " ++ int n ++ str " definitions of " ++
          Names.ModPath.print mp ++ str " do not typecheck: " ++
          prlist_with_sep pr_comma Printer.pr_global failures ++ str ".")

(* For the certirocq command, which does not link this plugin *)
let () = Bootstrapped.register_checker { Bootstrapped.module_globals; check }
