type command_args =
 | TYPED_ERASURE
 | NO_INLINING
 | UNVERIFIED_REMAPPINGS
 | BYPASS_QED
 | CPS
 | TIME
 | TIMEANF
 | OPT of int
 | DEBUG
 | CARGS of int
 | ANFVARIANT of int
 | BUILD_DIR of string
 | OUTPUT_SUFFIX of string
 | ENTRY_POINT of string
 | OUTPUT of string
 | C_BACKEND
 | LBOX_OPT of string
 | ANF_OPT of string
 | VERIFIED
 | QUOTE_SHARING

(* A constant implemented by a C function: its name and the function's, the number of
   arguments of its wrapper with those that the function does not take (types and proofs,
   see [Pipeline_utils.primitive]), and whether the function takes the thread info *)
type prim = ((Kernames.kername * Kernames.ident) * (int * bool list) * bool)

type inductive_mapping = Kernames.inductive * (string * int list)
type inductives_mapping = inductive_mapping list

type extract_inductive = { cstrs : Kernames.kername list; elim : Kernames.kername }
type extract_inductives = (Kernames.kername * extract_inductive list) list

(** The optional λ□ optimisations ([recursor_inlining.LboxOptimizations]), all off by default:
    MetaRocq's ([Optimizations.optimizations]) and the inlining of the recursors *)
type lbox_optimizations =
  { inline_recursors : bool;
    specialize_instances : bool;
    common_subexpressions : bool;
    lbox_iota : bool;
    lbox_case_id : bool;
    lbox_fix_eta : bool;
    lbox_case_fun : bool;
    lbox_let_fun : bool;
    lift_constants : bool;
  }

(** The settings of the λANF pipeline that [--anf-opt] turns on or off
    ([Pipeline_utils.AnfFlag]) *)
type anf_flag =
  | Anf_lambda_lift
  | Anf_inline_wrappers
  | Anf_inline_known
  | Anf_inline_before
  | Anf_inline_after
  | Anf_dpe
  | Anf_unthunk
  | Anf_literals
  | Anf_case
  | Anf_eta
  | Anf_spec
  | Anf_apply

type options =
  { typed_erasure : bool;
    no_inlining : bool;
    unverified_remappings : bool;
    bypass_qed : bool;
    cps : bool;
    time : bool;
    time_anf : bool;
    olevel : int;
    debug : bool;
    args : int;
    anf_variant : int;
    build_dir : string;
    overwrite : bool;
    (* The commands may write over existing files: only in a build directory that was
       given ([Set CertiRocq Build Directory] or --build-dir), see [output_file] *)
    output_given : bool;
    (* --output named the files, which the commands write as given, see [output_file] *)
    filename : string;
    ext : string;
    toplevel_name : string;
    prims : prim list;
    inductives_mapping : inductives_mapping;
    extracted_inductives : extract_inductives;
    c_backend : bool; (* CompileIO: print C even with COMPCERT_BACKEND=1 *)
    lbox_opts : lbox_optimizations;
    anf_opts : (anf_flag * bool) list;
    (* The λANF settings turned on (true) or off (false) by --anf-opt, in order, on top of
       the defaults of -O and --anf-variant ([Pipeline_utils.anf_overrides]) *)
    verified : bool;
    quote_sharing : bool; (* MetaRocq's quotation shares the quoted values of shared subterms *)
  }

let no_lbox_optimizations =
  { inline_recursors = false;
    specialize_instances = false;
    common_subexpressions = false;
    lbox_iota = false;
    lbox_case_id = false;
    lbox_fix_eta = false;
    lbox_case_fun = false;
    lbox_let_fun = false;
    lift_constants = false;
  }

let all_lbox_optimizations =
  { inline_recursors = true;
    specialize_instances = true;
    common_subexpressions = true;
    lbox_iota = true;
    lbox_case_id = true;
    lbox_fix_eta = true;
    lbox_case_fun = true;
    lbox_let_fun = true;
    lift_constants = true;
  }


(* The λ□ optimisations, by name (Certirocq_registry.lbox_opt_passes) *)
let lbox_opt_names = Certirocq_registry.lbox_opt_names

let set_lbox_pass (o : lbox_optimizations) (name : string) (b : bool) : lbox_optimizations option =
  match name with
  | "recursors" -> Some { o with inline_recursors = b }
  | "specialize" -> Some { o with specialize_instances = b }
  | "cse" -> Some { o with common_subexpressions = b }
  | "iota" -> Some { o with lbox_iota = b }
  | "case_id" -> Some { o with lbox_case_id = b }
  | "fix_eta" -> Some { o with lbox_fix_eta = b }
  | "case_fun" -> Some { o with lbox_case_fun = b }
  | "let_fun" -> Some { o with lbox_let_fun = b }
  | "lift_constants" -> Some { o with lift_constants = b }
  | _ -> None

(* [--lbox-opt P] turns the optimisation P on, [--lbox-opt noP] off, [--lbox-opt all] all of
   them on, in the order of the options: [--lbox-opt all --lbox-opt nocse] turns on all but
   the common subexpression elimination *)
let set_lbox_opt (o : lbox_optimizations) (name : string) : lbox_optimizations =
  let set =
    if name = "all" then Some all_lbox_optimizations
    else if String.length name > 2 && String.sub name 0 2 = "no" then
      set_lbox_pass o (String.sub name 2 (String.length name - 2)) false
    else set_lbox_pass o name true
  in
  match set with
  | Some o -> o
  | None ->
    CErrors.user_err Pp.(str "Unknown LambdaBox optimisation " ++ str name ++ str ", expected one of: " ++
      prlist_with_sep (fun () -> str ", ") str lbox_opt_names ++ str ".")

(* The settings of the λANF pipeline, by name *)
let anf_opt_flags =
  [ "lambda_lift", Anf_lambda_lift;
    "inline_wrappers", Anf_inline_wrappers;
    "inline_known", Anf_inline_known;
    "inline_before", Anf_inline_before;
    "inline_after", Anf_inline_after;
    "dpe", Anf_dpe;
    "unthunk", Anf_unthunk;
    "literals", Anf_literals;
    "case", Anf_case;
    "eta", Anf_eta;
    "spec", Anf_spec;
    "apply", Anf_apply ]

let () = assert (List.map fst anf_opt_flags = Certirocq_registry.anf_opt_passes)

let anf_opt_names = Certirocq_registry.anf_opt_names

(* [--anf-opt P] turns the λANF setting P on, [--anf-opt noP] off, [--anf-opt all] /
   [--anf-opt noall] all of them on / off, in the order of the options, after the
   defaults of -O and --anf-variant: [-O 2 --anf-opt nospec] is -O 2 without the
   specialization *)
let add_anf_opt (l : (anf_flag * bool) list) (name : string) : (anf_flag * bool) list =
  let set b n =
    if n = "all" then Some (List.map (fun (_, f) -> (f, b)) anf_opt_flags)
    else Option.map (fun f -> [f, b]) (List.assoc_opt n anf_opt_flags)
  in
  let set =
    if String.length name > 2 && String.sub name 0 2 = "no" then
      set false (String.sub name 2 (String.length name - 2))
    else set true name
  in
  match set with
  | Some fs -> l @ fs
  | None ->
    CErrors.user_err Pp.(str "Unknown LambdaANF setting " ++ str name ++ str ", expected one of: " ++
      prlist_with_sep (fun () -> str ", ") str anf_opt_names ++ str ".")

(* The options given by name ([Certirocq_registry.options]), as the certirocq command
   gives them: [Certirocq_registry.compiler_options] has their names and arguments *)
let args_of_named l =
  let arg (n, v) =
    ignore (Certirocq_registry.check_option (n, v));
    match n with
    | "output" -> OUTPUT v
    | "output-suffix" -> OUTPUT_SUFFIX v
    | "O" -> OPT (int_of_string v)
    | "debug" -> DEBUG
    | "c-args" -> CARGS (int_of_string v)
    | "cps" -> CPS
    | "time" -> TIME
    | "time-anf" -> TIMEANF
    | "anf-variant" -> ANFVARIANT (int_of_string v)
    | "anf-opt" -> ANF_OPT v
    | "allow-unverified-remappings" -> UNVERIFIED_REMAPPINGS
    | "typed-erasure" -> TYPED_ERASURE
    | "lbox-opt" -> LBOX_OPT v
    | "bypass-qed" -> BYPASS_QED
    | "quote-sharing" -> QUOTE_SHARING
    | "build-dir" -> BUILD_DIR v
    | "entry-point" -> ENTRY_POINT v
    | "c-backend" -> C_BACKEND
    | "verified" -> VERIFIED
    | _ -> invalid_arg ("CertiRocq: option " ^ n)
  in
  List.map arg l

let check_build_dir d =
  if d = "" then "." else
  let isdir =
    try Unix.((stat d).st_kind = S_DIR)
    with Unix.Unix_error (Unix.ENOENT, _, _) ->
      CErrors.user_err Pp.(str "Could not compile: build directory " ++ str d ++ str " not found.")
  in
  if not isdir then
    CErrors.user_err Pp.(str "Could not compile: " ++ str d ++ str " is not a directory.")
  else d

(* The files that the commands of this process wrote, or are writing: they may write them
   again, e.g. when a command is run again in an editor, or for the runtime objects that
   each CompileIO command builds *)
let written_files : (string, unit) Hashtbl.t = Hashtbl.create 17

(* The existing file [path] is under the directory [dir], once the symbolic links and the
   ".." of both are resolved: the name of [path], made of the build directory and of
   --output and --output-suffix, may lead out of it, as a symbolic link in it may *)
let in_directory dir path =
  match Unix.realpath dir, Unix.realpath path with
  | d, p -> String.starts_with ~prefix:(Filename.concat d "") p
  | exception Unix.Unix_error _ -> false

(* The generated files are named after the constants (#294): a constant [v] of a file
   [T.v] compiled without a logical path gives an executable [T.v]. The files that
   --output names ([named]: the files of the program) are written as the user gave them. *)
let output_file ?(named = false) o path =
  if not (named && o.output_given) && Sys.file_exists path
     && not (Hashtbl.mem written_files path)
     && not (o.overwrite && in_directory o.build_dir path) then
    CErrors.user_err Pp.(str "CertiRocq: not overwriting " ++ str path ++
      if o.overwrite then
        str ", which already exists and is not in the build directory " ++
        str o.build_dir ++ str "."
      else
        str ", which already exists. Remove it, or give a build directory, where the \
             commands write over existing files (Set CertiRocq Build Directory \"dir\" \
             or --build-dir \"dir\").");
  Hashtbl.replace written_files path ();
  path

(* A constant implemented in C (Extract Constants, Register) for which another C function
   was registered: the last one is used (#299). The plugin and the vanilla plugin may both
   be loaded: the second one finds the warning that the first one created. *)
let override_warning =
  let name = "certirocq-override-registration" in
  match CWarnings.get_warning name with
  | CWarnings.There w -> w
  | CWarnings.NotThere | CWarnings.OtherType -> CWarnings.create_warning ~name ()

let warn_override =
  let str_bs s = Pp.str (Caml_bytestring.caml_string_of_bytestring s) in
  CWarnings.create_in override_warning (fun (what, kn, c, c') ->
    Pp.(str "CertiRocq " ++ str what ++ str ": " ++ str_bs (Kernames.string_of_kername kn) ++
        str " => \"" ++ str_bs c ++ str "\" overrides its registration with \"" ++
        str_bs c' ++ str "\"."))

let warn_overridden ~what ~(registered : prim list) (prims : prim list) =
  List.iter (fun (((kn, c), _, _) : prim) ->
    match List.find_opt (fun (((kn', _), _, _) : prim) -> Kernames.Kername.eqb kn kn')
            registered with
    | Some ((_, c'), _, _) when c' <> c -> warn_override (what, kn, c, c')
    | _ -> ()) prims

let check_eval_args l =
  let refuse o = CErrors.user_err Pp.(str "CertiRocq Eval does not take the option " ++
    str o ++ str ": it names the files and the functions that it generates itself.") in
  List.iter (function
    | OUTPUT _ -> refuse "--output"
    | OUTPUT_SUFFIX _ -> refuse "--output-suffix"
    | ENTRY_POINT _ -> refuse "--entry-point"
    | _ -> ()) l

(* The options of the verified pipeline: [verified_options] of
   theories/Codegen/pipeline_correctness_C.v. The constants implemented in C and the
   unboxed constructors that are registered globally (the loaders of the plugins register
   the primitive operations) are not used; given in the command, they are refused, as the
   unverified passes. The reorderings of constructors ([CertiRocq Extract Inductives], e.g.
   of booleans in Loader.v) are kept: the theorems hold for any well-formed mapping, which
   the command checks. *)
let check_verified o =
  let refuse what =
    CErrors.user_err Pp.(str "Option --verified: " ++ str what ++ str " is not verified.")
  in
  if o.cps then refuse "the CPS translation (--cps)";
  if o.typed_erasure then refuse "the typed erasure (--typed-erasure)";
  if o.unverified_remappings then
    refuse "the remapping of inductive types to constants (--allow-unverified-remappings)";
  if o.prims <> [] then refuse "extracting constants to C (Extract Constants)";
  o

let default_options ~build_dir ~inductives_mapping ~extracted_inductives () : options =
  { typed_erasure = false;
    no_inlining = false;
    unverified_remappings = false;
    bypass_qed = false;
    cps = false;
    time = false;
    time_anf = false;
    olevel = 1;
    debug = false;
    args = 5;
    anf_variant = 0;
    build_dir = check_build_dir (Option.default "." build_dir);
    overwrite = Option.has_some build_dir;
    filename = "";
    output_given = false;
    ext = "";
    toplevel_name = "body";
    prims = [];
    inductives_mapping;
    extracted_inductives;
    c_backend = false;
    lbox_opts = no_lbox_optimizations;
    anf_opts = [];
    verified = false;
    quote_sharing = false;
  }

let make_options ~build_dir ~inductives_mapping ~extracted_inductives
    (l : command_args list) (pr : prim list) (fname : string) : options =
  let rec aux (o : options) l =
    match l with
    | [] -> o
    | TYPED_ERASURE :: xs -> aux {o with typed_erasure = true} xs
    | NO_INLINING :: xs -> aux {o with no_inlining = true} xs
    | UNVERIFIED_REMAPPINGS :: xs -> aux {o with unverified_remappings = true} xs
    | BYPASS_QED :: xs -> aux {o with bypass_qed = true} xs
    | CPS :: xs -> aux {o with cps = true} xs
    | TIME :: xs -> aux {o with time = true} xs
    | TIMEANF :: xs -> aux {o with time_anf = true} xs
    (* -O 3: -O 2 for λANF, with the λ□ optimisations but the common subexpression
       elimination (slow on large programs), whose setting is kept; [--lbox-opt]
       options after it adjust them *)
    | OPT n :: xs when n >= 3 ->
      aux {o with olevel = n;
                  lbox_opts = { all_lbox_optimizations with
                                common_subexpressions = o.lbox_opts.common_subexpressions } } xs
    | OPT n :: xs -> aux {o with olevel = n} xs
    | DEBUG :: xs -> aux {o with debug = true} xs
    | CARGS n :: xs -> aux {o with args = n} xs
    | ANFVARIANT n :: xs -> aux {o with anf_variant = n} xs
    | BUILD_DIR s :: xs -> aux {o with build_dir = check_build_dir s; overwrite = true} xs
    | OUTPUT_SUFFIX s :: xs -> aux {o with ext = s} xs
    | ENTRY_POINT s :: xs -> aux {o with toplevel_name = s} xs
    | OUTPUT s :: xs -> aux {o with filename = s; output_given = true} xs
    | C_BACKEND :: xs -> aux {o with c_backend = true} xs
    | LBOX_OPT s :: xs -> aux {o with lbox_opts = set_lbox_opt o.lbox_opts s} xs
    | ANF_OPT s :: xs -> aux {o with anf_opts = add_anf_opt o.anf_opts s} xs
    | VERIFIED :: xs -> aux {o with verified = true} xs
    | QUOTE_SHARING :: xs -> aux {o with quote_sharing = true} xs
  in
  let opts =
    { (default_options ~build_dir ~inductives_mapping ~extracted_inductives ())
      with filename = fname }
  in
  let opts = aux opts l in
  let opts = { opts with prims = pr } in
  if opts.verified then check_verified opts else opts
