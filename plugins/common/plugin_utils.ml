open Metarocq_template_plugin.Ast_quoter
open Pp

type import =
    FromRelativePath of string
  | FromAbsolutePath of string
  | FromLibrary of string * string option
  | LibraryPath of string
  | Link of string

let debug_opt =
  let open Goptions in
  let key = ["CertiRocq"; "Debug"] in
  match get_option_value key with
  | Some get -> fun () ->
      begin match get () with
      | BoolValue b -> b
      | _ -> assert false
      end
  | None ->
     (declare_bool_option_and_ref ~key ~value:false ()).get

let debug (m : unit -> Pp.t) =
  if debug_opt () then
    Feedback.(msg_debug (m ()))
  else
    ()

let string_of_bytestring = Caml_bytestring.caml_string_of_bytestring
let bytestring_of_string = Caml_bytestring.bytestring_of_caml_string

let extract_constant (g : Names.GlobRef.t) (s : string) : Kernames.kername * Kernames.ident =
  match g with
  | Names.GlobRef.ConstRef c ->
      (Obj.magic (quote_kn (Names.Constant.canonical c)), bytestring_of_string s)
  | Names.GlobRef.VarRef _ ->
      CErrors.user_err (str "Expected a constant but found a variable. Only constants can be realized in C.")
  | Names.GlobRef.IndRef _ ->
      CErrors.user_err (str "Expected a constant but found an inductive type. Only constants can be realized in C.")
  | Names.GlobRef.ConstructRef _ ->
      CErrors.user_err (str "Expected a constant but found a constructor. Only constants can be realized in C. ")

let rec debug_mappings (ms : (Kernames.kername * Kernames.ident) list) : unit =
  match ms with
  | [] -> ()
  | (k, s) :: ms ->
      Feedback.msg_debug (str ("Kername: " ^ string_of_bytestring (Kernames.string_of_kername k) ^ " C: " ^ string_of_bytestring s));
      debug_mappings ms

let make_help_msg ~supports_wasm : string =
  let wasm_help =
    if supports_wasm then
      "To compile a Gallina definition named <gid> to Wasm type:\n\
         CertiRocq Compile Wasm <options> <gid>.\n\n\
"
    else
      ""
  in
  "Usage:\n\
To compile a Gallina definition named <gid> to C type:\n\
   CertiRocq Compile <options> <gid>.\n\n\
"
  ^ wasm_help
  ^ "To evaluate a Gallina definition named <gid> type:\n\
   CertiRocq Eval <options> <gid>.\n\n\
To show this help message type:\n\
   CertiRocq --help.\n\n\
To produce an .ir file with the last IR (lambda-anf) of the compiler type:\n\
   CertiRocq Show IR <options> <gid>.\n\n\
Valid options:\n"
  ^ String.concat "" (List.map (fun o ->
      Printf.sprintf "%-26s : %s\n" (Certirocq_registry.option_usage o) o.Certirocq_registry.doc)
      Certirocq_registry.compiler_options)
  ^ "\n\n\
To compile Gallina constants to specific C functions use:\n\
   CertiRocq Compile <options> <gid> Extract Constants [ constant1 => \"c_function1\", ... , constantN => \"c_functionN\" ] Include [ \"file1.h\" , Library \"runtime_header.h\", ... , Absolute \"fileM.h\" ].\n\
\n\
To represent a constructor with one argument by its argument when that argument is an integer\n\
(a primitive integer, or a constructor without arguments), and by a one-field block otherwise, use:\n\
   CertiRocq Unbox Constructors [ constructor1, ..., constructorN ].\n\
No other constructor of the inductive may be unboxed or take no arguments.\n\
\n\
To represent the values of inductive types without parameters nor indices by those of\n\
target types T1, ..., Tn (with --allow-unverified-remappings), use:\n\
   CertiRocq Extract Inductive To Constants [ ind1 => [ T1 [ c1 ... ck | elim | \"readback\" | lits ] ], ... ] Include [ \"file.h\", ... ].\n\
The constants c1 ... ck have the types of the constructors and elim the type\n\
forall P : Type, T1 -> B1 -> ... -> Bk -> P, where Bj is (arguments of the constructor j) -> P,\n\
or unit -> P for a constructor without arguments, the remapped inductives standing for their\n\
targets. The optional C function readback (constr readback(value v), see rocq_readback.h,\n\
defined in the included files) reads back their values in CertiRocq Eval. The optional\n\
constant lits, of type CertiRocq.Compiler.ERemapLiteralSpec.type_literals, describes the\n\
values of the constructors, so that closed values become primitive literals.\n\
C functions that take or return the values of remapped inductive types are registered with\n\
   CertiRocq Register Remapped [ ... ] Include [ ... ].\n\
(the same syntax as CertiRocq Register): they are used only with --allow-unverified-remappings.\n\
\n\
See https://github.com/CertiRocq/certirocq/wiki/The-CertiRocq-plugin for more detailed information."

(** The constants that [CertiRocq Extract Inductive To Constants] maps constructors and
    eliminators to are bound in front of the program to compile, as
    [let _ := fun xs1 => c1 xs1 in ... let _ := fun xsn => cn xsn in p], when the
    remapping is enabled (--allow-unverified-remappings). Each constant is applied to
    all its arguments: typed erasure removes the type arguments of constants, such as
    the motive of an eliminator, only if they are applied to them everywhere (otherwise
    it leaves the program as it is, and the remapping, which leaves the motive out,
    calls the eliminator with the wrong arguments).

    The remapping happens after erasure, which keeps only the declarations that the
    program uses: without these bindings, constants that the program does not mention
    are missing, and the remapping declares them as axioms. Moreover, the backend
    requires each constant to be declared before it is used, while the remapping
    replaces the constructors and the [match]es of the program by these constants
    without moving declarations. Quotation declares the constants that a term uses
    before the term, in the order in which it meets them: as the bindings come first,
    the constants and what they use come before all the other declarations of the
    program, and hence before the code that the remapping makes refer to them.

    Constants without a body (axioms, constants implemented in C, given in [exclude])
    are left out: the remapping declares them where the remapped inductive was
    declared, if the program does not use them already. *)
let bind_remapping_constants env sigma ~(exclude : Kernames.kername list)
    (extr : Certirocq_options.extract_inductives) (c : EConstr.t) : Evd.evar_map * EConstr.t =
  let to_constant (kn : Kernames.kername) : Names.Constant.t =
    Names.Constant.make1
      (Metarocq_template_plugin.Ast_denoter.BaseExtractionDenoter.unquote_kn (Obj.magic kn))
  in
  let exclude = List.map to_constant exclude in
  (* In the order of the registrations ([extr] has the latest first): the constants of a
     library can use types that earlier registrations remap (RemapString's use bytes and
     numbers, which RemapBig remaps), whose constants must then be declared before them *)
  let kns =
    List.concat_map (fun (_, inds) ->
      List.concat_map (fun { Certirocq_options.cstrs; elim } -> cstrs @ [elim]) inds)
      (List.rev extr)
  in
  let csts = List.fold_left (fun acc kn ->
    let cst = to_constant kn in
    if CList.mem_f Names.Constant.CanOrd.equal cst acc
       || CList.mem_f Names.Constant.CanOrd.equal cst exclude
       || not (Environ.mem_constant cst env)
       || not (Declareops.constant_has_body (Environ.lookup_constant cst env))
    then acc else cst :: acc) [] kns
  in
  (* [csts] is reversed: the first constant ends up in the outermost binding *)
  List.fold_left (fun (sigma, body) cst ->
    let sigma, f = Evd.fresh_global env sigma (Names.GlobRef.ConstRef cst) in
    let ty = Retyping.get_type_of env sigma f in
    let ctx, _ = Reductionops.whd_decompose_prod_decls env sigma ty in
    let args = Context.Rel.instance EConstr.mkRel 0 ctx in
    let f = EConstr.it_mkLambda_or_LetIn (EConstr.mkApp (f, args)) ctx in
    sigma, EConstr.mkLetIn (EConstr.annotR Names.Anonymous, f, ty, EConstr.Vars.lift 1 body))
    (sigma, c) csts

(* Quotation *)

type quoter = bypass:bool -> opaque_access:Global.indirect_accessor ->
  prims:Pipeline_utils.primitives ->
  Environ.env -> Evd.evar_map -> Constr.t -> Metarocq_template_plugin.Ast0.Env.program

let verified_quoter : quoter option ref = ref None
let register_verified_quoter q = verified_quoter := Some q

(* --quoting verified and --quote-sharing of the certirocq command: settings of the
   process, in the library that the plugins and the command share *)
let set_verified_quoting b = Certirocq_registry.verified_quoting := b
let verified_quoting () = !Certirocq_registry.verified_quoting
let set_quote_sharing b = Certirocq_registry.quote_sharing := b

(* MetaRocq's option [MetaRocq Quotation Sharing] (MetaRocq#1387), set locally around
   the quotations of the commands given [--quote-sharing] *)
let with_quote_sharing = Certirocq_registry.with_quote_sharing

let quote_term_rec ~bypass ~opaque_access ~prims env sigma c =
  if not (verified_quoting ()) then
    Metarocq_template_plugin.Ast_quoter.quote_term_rec ~bypass ~opaque_access env sigma c
  else
    match !verified_quoter with
    | Some q -> q ~bypass ~opaque_access ~prims env sigma c
    | None ->
      CErrors.user_err
        Pp.(str "The verified quotation is not loaded (the plugin rocq-voreader-plugin.plugin).")

(* The variables of the section, or of the goal of certirocq_eval, that [c] depends on,
   directly or through the constants that it uses, are free in its quotation (tVar),
   which erasure cannot handle (#278): an error, naming the constant [gr] if [c] is one *)
let check_closed ?gr env sigma c =
  let vars = Names.Id.Set.elements (Environ.global_vars_set env (EConstr.to_constr sigma c)) in
  if vars <> [] then
    let pr_vars =
      Pp.(str (if List.length vars = 1 then "variable " else "variables ")
          ++ prlist_with_sep pr_comma Names.Id.print vars) in
    match gr with
    | Some gr ->
      CErrors.user_err Pp.(Printer.pr_global gr ++ str " depends on the section " ++ pr_vars
        ++ str ": it can be compiled only once the section is closed.")
    | None ->
      CErrors.user_err Pp.(str "The term depends on the " ++ pr_vars
        ++ str " of the section or of the goal: only closed terms can be compiled.")

(* Raw programs are custom blocks (runtime/certirocq_raw.h) *)
let is_raw_program p =
  Obj.is_block (Obj.repr p) && Obj.tag (Obj.repr p) = Obj.custom_tag

let raw_to_ml : (Obj.t -> Obj.t) option ref = ref None

let register_raw_to_ml f = raw_to_ml := Some f

let ml_program p =
  if not (is_raw_program p) then p
  else match !raw_to_ml with
    | Some f -> Obj.obj (f (Obj.repr p))
    | None -> CErrors.anomaly Pp.(str "A raw program, but no conversion of raw programs.")
