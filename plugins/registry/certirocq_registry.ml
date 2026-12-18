type option_kind =
  | Flag
  | Nat of string
  | String of string
  | Name of string * string list

type option_spec = { name : string; kind : option_kind; doc : string }

let lbox_opt_passes =
  ["recursors"; "specialize"; "cse"; "iota"; "case_id"; "fix_eta"; "case_fun"; "let_fun"; "lift_constants"]

let lbox_opt_names =
  lbox_opt_passes @ ["all"] @ List.map (fun n -> "no" ^ n) lbox_opt_passes

let anf_opt_passes =
  ["lambda_lift"; "inline_wrappers"; "inline_known"; "inline_before"; "inline_after"; "dpe";
   "unthunk"; "literals"; "case"; "eta"; "spec"; "apply"]

let anf_opt_names =
  anf_opt_passes @ ["all"; "noall"] @ List.map (fun n -> "no" ^ n) anf_opt_passes

(* The grammar of the CertiRocq commands ([cargs] in certirocq_commands.mlg) parses the
   same options, written there by hand: keep the two in step *)
let compiler_options = [
  { name = "output"; kind = String "S";
    doc = "Use S as the output name stem. Default: the fully qualified name of the definition." };
  { name = "output-suffix"; kind = String "S";
    doc = "Append S to the names of the generated files." };
  { name = "O"; kind = Nat "N";
    doc = "Optimization level. 0 disables lambda lifting; 1 optimizes closures with lambda \
           lifting; 2 also runs the passes that reduce allocation (unthunk, literals, case, \
           eta, spec, apply of --anf-opt); 3 is 2 with all the LambdaBox optimisations but \
           cse (see --lbox-opt; --lbox-opt options after it adjust them)." };
  { name = "debug"; kind = Flag; doc = "Show debugging information." };
  { name = "c-args"; kind = Nat "N";
    doc = "Set the threshold of C arguments used by lambda lifting and the C translation." };
  { name = "cps"; kind = Flag;
    doc = "Compile through continuation-passing style (default: direct style)." };
  { name = "time"; kind = Flag; doc = "Time the main compilation phases." };
  { name = "time-anf"; kind = Flag; doc = "Time the passes of the LambdaANF pipeline." };
  { name = "anf-variant"; kind = Nat "N";
    doc = "Select an experimental variant of the LambdaANF pipeline." };
  { name = "anf-opt"; kind = Name ("NAME", anf_opt_names);
    doc = "Turn a setting of the LambdaANF pipeline on, or off with noNAME, on top of the \
           defaults of -O and --anf-variant (repeatable, applied in order, the last one \
           wins): lambda_lift (lambda lifting, on from -O 1), inline_wrappers (inline the \
           wrappers of lambda lifted functions at known calls), inline_known (inline known \
           calls inside wrappers), inline_before / inline_after (the inline/shrink loop \
           before / after closure conversion), dpe (dead parameter elimination), unthunk \
           (evaluate constants once), literals (lift literal data), case (inline case \
           functions, tail calls), eta (sink recursive calls, eta expansion), spec \
           (specialize recursive functions), apply (unknown calls with two arguments), or \
           all / noall. The last six are on from -O 2. For bisecting the LambdaANF passes; \
           all settings are verified." };
  { name = "allow-unverified-remappings"; kind = Flag;
    doc = "Allow remapping inductive types to constants (CertiRocq Extract Inductive To \
           Constants). That the constants behave as the constructors and eliminators of the \
           inductive type is not verified." };
  { name = "typed-erasure"; kind = Flag; doc = "Use MetaRocq's typed erasure and dearging." };
  { name = "lbox-opt"; kind = Name ("NAME", lbox_opt_names);
    doc = "Enable a verified LambdaBox optimisation after erasure (repeatable): recursors \
           (inlining of the recursors I_rect/I_rec of the program), specialize (instance \
           specialisation), cse (common subexpression elimination), iota (generalised \
           iota), case_id (identity cases), fix_eta, case_fun, let_fun (LambdaBox \
           simplifications), lift_constants (lifting closed constructor values to \
           constants), or all; noNAME turns NAME off. All are allowed with --verified. cse \
           is slow on large terms (e.g. unary numbers)." };
  { name = "bypass-qed"; kind = Flag;
    doc = "Also compile the bodies of opaque definitions (closed with Qed): by default they \
           are axioms, which is enough for proofs, which erasure removes, but not for a \
           computation." };
  { name = "quote-sharing"; kind = Flag;
    doc = "Quote a subterm that the kernel shares once, and share its quoted value \
           (MetaRocq's option MetaRocq Quotation Sharing, which needs MetaRocq#1387): much \
           faster on large proofs, a bit slower on small terms." };
  { name = "build-dir"; kind = String "DIR";
    doc = "Write the generated files under DIR." };
  { name = "entry-point"; kind = String "S";
    doc = "Use S as the name of the generated top-level function." };
  { name = "c-backend"; kind = Flag;
    doc = "CompileIO, with a plugin built with CompCert's backend (COMPCERT_BACKEND=1): \
           print and compile C instead of generating assembly with that backend." };
  { name = "verified"; kind = Flag;
    doc = "Use only the verified passes (direct style, untyped and safe erasure), without \
           the constants implemented in C and the unboxed constructors registered with the \
           plugin (the reorderings of constructors of CertiRocq Extract Inductives are \
           verified, and kept). To compile and link, CompCert is required." };
]

let option_flag s = (if String.length s.name = 1 then "-" else "--") ^ s.name

let option_usage s =
  option_flag s ^ (match s.kind with
      | Flag -> ""
      | Nat v | String v | Name (v, _) -> " " ^ v)

type options = (string * string) list

let check_option (n, v) =
  let bad () = invalid_arg (Printf.sprintf "CertiRocq: option %s %S" n v) in
  match List.find_opt (fun s -> s.name = n) compiler_options with
  | None -> bad ()
  | Some s ->
    (match s.kind with
     | Flag -> if v <> "" then bad ()
     | Nat _ -> (match int_of_string_opt v with Some i when i >= 0 -> () | _ -> bad ())
     | String _ -> ()
     | Name (_, names) -> if not (List.mem v names) then bad ());
    s

let verified_quoting = ref false
let quote_sharing = ref false

(* MetaRocq's option MetaRocq Quotation Sharing (MetaRocq#1387), set locally *)
let quote_sharing_option = ["MetaRocq"; "Quotation"; "Sharing"]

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

type compiler = {
  compile_only : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
  glue : opaque_access:Global.indirect_accessor -> options -> unit;
  build_C : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
  eval_gr : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> Constr.t;
  show_ir : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
  compile_wasm : opaque_access:Global.indirect_accessor -> options -> Names.GlobRef.t -> string;
}

let make_compiler ~options ~c_file ~get_name ~compile_only ~glue ~build_C ~eval_gr ~show_ir
    ~compile_wasm =
  { compile_only = (fun ~opaque_access args gr ->
        let o = options args (get_name gr) in
        compile_only ~opaque_access o gr;
        c_file o);
    glue = (fun ~opaque_access args -> glue ~opaque_access (options args "glue") []);
    build_C = (fun ~opaque_access args gr -> build_C ~opaque_access (options args (get_name gr)) gr);
    eval_gr = (fun ~opaque_access args gr -> eval_gr ~opaque_access (options args (get_name gr)) gr);
    show_ir = (fun ~opaque_access args gr ->
        let o = options args (get_name gr) in
        show_ir ~opaque_access o gr;
        Filename.remove_extension (c_file o) ^ ".ir");
    compile_wasm = (fun ~opaque_access args gr ->
        let o = options args (get_name gr) in
        compile_wasm ~opaque_access o gr;
        Filename.remove_extension (c_file o) ^ ".wasm") }

let compilers : (string, compiler) Hashtbl.t = Hashtbl.create 3

let register_compiler name c = Hashtbl.replace compilers name c

let compiler name =
  match Hashtbl.find_opt compilers name with
  | Some c -> c
  | None -> CErrors.user_err Pp.(str "The compiler " ++ str name ++ str " is not loaded.")

type checker_flags = {
  check_univs : bool;
  prop_sub_type : bool;
  indices_matter : bool;
  with_eta : bool;
}

type scope = Closure | Library | All

type checker = {
  module_globals : Names.ModPath.t -> Names.GlobRef.t list;
  check_scope : opaque_access:Global.indirect_accessor ->
                flags:checker_flags -> scope:scope ->
                Names.ModPath.t -> Names.GlobRef.t list -> unit;
}

let the_checker = ref None

let register_checker c = the_checker := Some c

let checker () =
  match !the_checker with
  | Some c -> c
  | None -> CErrors.user_err Pp.(str "The checker is not loaded.")

let the_vo_report = ref None

let register_vo_report f = the_vo_report := Some f

let vo_report () =
  match !the_vo_report with
  | Some f -> f
  | None -> CErrors.user_err Pp.(str "The reader of .vo files is not loaded.")
