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
Valid options:\n\
--output S                 : Use S as the output name stem. Default: the fully qualified name of <gid>.\n\
--output-suffix S          : Append S to generated output names.\n\
-O N                       : Control closure-allocation optimization. N=0 disables lambda lifting; N=1 optimizes closures with lambda lifting. N=2 also runs the passes that reduce allocation (unthunk, literals, case, eta, spec, apply of --anf-opt). N=3 is N=2 with all the LambdaBox optimisations but cse (see --lbox-opt; --lbox-opt options after it adjust them).\n\
--debug                    : Show debugging information.\n\
--c-args N                 : Set the C-argument threshold used by lambda lifting and C translation.\n\
--cps                      : Compile through continuation-passing style (default: direct style).\n\
--time                     : Time the main compilation phases.\n\
--time-anf                 : Time LambdaANF optimization subphases.\n\
--anf-variant N            : Select an experimental LambdaANF pipeline variant.\n\
--anf-opt NAME             : Turn a setting of the LambdaANF pipeline on, or off with noNAME, on top of the defaults of -O and --anf-variant (repeatable, applied in order, the last one wins): lambda_lift (lambda lifting, on from -O 1), inline_wrappers (inline the wrappers of lambda lifted functions at known calls), inline_known (inline known calls inside wrappers), inline_before / inline_after (the inline/shrink loop before / after closure conversion), dpe (dead parameter elimination), unthunk (evaluate constants once), literals (lift literal data), case (inline case functions, tail calls), eta (sink recursive calls, eta expansion), spec (specialize recursive functions), apply (unknown calls with two arguments), or all / noall. The last six are on from -O 2. For bisecting the LambdaANF passes; all settings are verified.\n\
--allow-unverified-remappings : Allow remapping inductive types to constants (CertiRocq Extract Inductive To Constants). That the constants behave as the constructors and eliminators of the inductive type is not verified.\n\
--typed-erasure            : Use MetaRocq typed erasure and dearging.\n\
--lbox-opt NAME            : Enable a verified LambdaBox optimisation after erasure (repeatable): recursors (inlining of the recursors I_rect/I_rec of the program), specialize (instance specialisation), cse (common subexpression elimination), iota (generalised iota), case_id (identity cases), fix_eta, case_fun, let_fun (LambdaBox simplifications), lift_constants (lifting closed constructor values to constants), or all; noNAME turns NAME off. All are allowed with --verified. cse is slow on large terms (e.g. unary numbers).\n\
--bypass-qed               : Allow quotation to inspect Qed-opaque constants.\n\
--quote-sharing            : Quote a subterm that the kernel shares once, and share its quoted value (MetaRocq's option MetaRocq Quotation Sharing, which needs MetaRocq#1387): much faster on large proofs, a bit slower on small terms.\n\
--build-dir DIR            : Write generated files under DIR.\n\
--entry-point S            : Use S as the generated top-level function name.\n\
--verified                 : Use only the verified passes (direct style, untyped and safe erasure), without the constants implemented in C and the unboxed constructors registered with the plugin (the reorderings of constructors of CertiRocq Extract Inductives are verified, and kept). To compile and link, CompCert is required.\n\
\n\n\
To compile Gallina constants to specific C functions use:\n\
   CertiRocq Compile <options> <gid> Extract Constants [ constant1 => \"c_function1\", ... , constantN => \"c_functionN\" ] Include [ \"file1.h\" , Library \"runtime_header.h\", ... , Absolute \"fileM.h\" ].\n\
\n\
To represent a constructor with one argument by its argument when that argument is an integer\n\
(a primitive integer, or a constructor without arguments), and by a one-field block otherwise, use:\n\
   CertiRocq Unbox Constructors [ constructor1, ..., constructorN ].\n\
No other constructor of the inductive may be unboxed or take no arguments.\n\
\n\
See https://github.com/CertiRocq/certirocq/wiki/The-CertiRocq-plugin for more detailed information."

(** The constants that [CertiRocq Extract Inductive To Constants] maps constructors and
    eliminators to are bound in front of the program to compile, as
    [let _ := c1 in ... let _ := cn in p], when the remapping is enabled
    (--allow-unverified-remappings).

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
  let kns =
    List.concat_map (fun (_, inds) ->
      List.concat_map (fun { Certirocq_options.cstrs; elim } -> cstrs @ [elim]) inds) extr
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
    sigma, EConstr.mkLetIn (EConstr.annotR Names.Anonymous, f, ty, EConstr.Vars.lift 1 body))
    (sigma, c) csts

(* Quotation *)

type quoter = bypass:bool -> opaque_access:Global.indirect_accessor ->
  prims:Pipeline_utils.primitives ->
  Environ.env -> Evd.evar_map -> Constr.t -> Metarocq_template_plugin.Ast0.Env.program

let verified_quoter : quoter option ref = ref None
let verified_quoting = ref false

let register_verified_quoter q = verified_quoter := Some q
let set_verified_quoting b = verified_quoting := b
let verified_quoting () = !verified_quoting

(* MetaRocq's option [MetaRocq Quotation Sharing] (MetaRocq#1387), set locally around
   the quotations of the commands given [--quote-sharing] *)
let quote_sharing_option = ["MetaRocq"; "Quotation"; "Sharing"]
let quote_sharing = ref false
let set_quote_sharing b = quote_sharing := b

let with_quote_sharing sharing f =
  if not (sharing || !quote_sharing) then f () else
  match Goptions.get_option_value quote_sharing_option with
  | None ->
    CErrors.user_err
      Pp.(str "Option --quote-sharing: this MetaRocq does not share the quoted values of\
              \ shared subterms (the option MetaRocq Quotation Sharing, from MetaRocq#1387).")
  | Some get ->
    let was = match get () with Goptions.BoolValue b -> b | _ -> false in
    let set b =
      Goptions.set_bool_option_value_gen ~locality:Goptions.OptLocal quote_sharing_option b in
    set true;
    Fun.protect ~finally:(fun () -> set was) f

let quote_term_rec ~bypass ~opaque_access ~prims env sigma c =
  if not (verified_quoting ()) then
    Metarocq_template_plugin.Ast_quoter.quote_term_rec ~bypass ~opaque_access env sigma c
  else
    match !verified_quoter with
    | Some q -> q ~bypass ~opaque_access ~prims env sigma c
    | None ->
      CErrors.user_err
        Pp.(str "The verified quotation is not loaded (the plugin rocq-voreader-plugin.plugin).")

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
