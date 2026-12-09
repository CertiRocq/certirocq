(* certirocq: compile, check and evaluate the definitions of a Rocq library with the
   bootstrapped compiler (certirocqc) and checker (certirocqchk).

   The command is a custom Rocq toplevel. It loads the library: preferably compiled,
   a .vo file or a module of the load path, which it requires, or else the source
   file FILE.v, which it interprets (without writing a .vo). It also requires the
   theory that loads the plugin of the compiler or of the checker, and calls the
   functions that the plugin registers in the vanilla plugin ([Bootstrapped]). It
   links the vanilla plugin, but not the plugins of the compiler and of the
   checker, whose C code defines the same symbols. *)

open Certirocq_vanilla_plugin
module T = Certirocq_toolchain
module O = Certirocq_options

let prog = "certirocq"

let usage = {|Usage:
  certirocq compile [OPTIONS] LIB [NAME]  compile the definition NAME of LIB (default:
                                          main) to an executable, linked with the
                                          runtime of CertiRocq
  certirocq check [OPTIONS] LIB           check the definitions of LIB, including the
                                          bodies of the opaque ones (closed with Qed)
  certirocq eval [OPTIONS] LIB NAME       evaluate the definition NAME of LIB and
                                          print its value (a first-order value)
  certirocq emit [OPTIONS] LIB NAME...    write the C code of the definitions NAME...
                                          of LIB, without building an executable: for
                                          the definition M.NAME, where M is the module
                                          of LIB, the files M.NAME.c and M.NAME.h
                                          (e.g. Stdlib.Lists.List.map.c), or FILE.c
                                          and FILE.h with -o FILE, in the directory of
                                          -d

LIB is a compiled library, FILE.vo or a module of the load path (e.g.
Stdlib.Lists.List), or a source file FILE.v: the command loads FILE.vo instead when
it is not older, and else interprets FILE.v. The command requires and imports LIB:
the registrations of the libraries that it imports (CertiRocq Register, Extract
Inductive, Unbox Constructors) apply to the compilation.

Load path (as rocq):
  -Q DIR LIB       map DIR and its subdirectories to the logical path LIB
  -R DIR LIB       as -Q, and allow partially qualified names
  -I DIR           add DIR to the OCaml load path
  -ri LIB          require and import the library LIB first, for its registrations

Options:|}

(* Options *)

let verbose = ref false
let rocq_flags = ref []         (* -Q, -R and -I, in order *)
let output = ref None
let cc = ref None
let verified = ref false
let keep = ref None             (* the directory to keep the generated files in *)
let verified_quoting = ref false (* --quoting verified *)
let quote_sharing = ref false   (* --quote-sharing *)
let remap = ref false           (* --bootstrap unverified-remap *)
(* The flags of check, MetaRocq's checker_flags: Rocq's by default *)
let check_univs = ref true
let prop_sub_type = ref true
let indices_matter = ref false
let eta = ref false
let scope = ref Bootstrapped.Closure (* --scope *)
let build_dir = ref "."         (* the directory of the C code of emit *)
let glue = ref None             (* the file name of the glue code of emit *)
(* The options of the compiler, in order: a later one overrides an earlier one, as
   -O N the default -O 2 *)
let compiler_args = ref [O.OPT 2]
let anon = ref []

let absolute d = if Filename.is_relative d then Filename.concat (Sys.getcwd ()) d else d

(* The canonical path of an existing directory, to compare directories *)
let canonical d = try Unix.realpath d with Unix.Unix_error _ -> absolute d

(* The path of a file in the canonical path of its directory, without following a
   link to the file itself (as dune makes, in its sandboxes) *)
let canonical_file f = Filename.concat (canonical (Filename.dirname f)) (Filename.basename f)

let add_compiler_arg a = compiler_args := !compiler_args @ [a]

let common = [
  "--keep", Arg.String (fun d -> keep := Some (absolute d)),
  "DIR  keep the generated files (C code, objects) in DIR";
  "-v", Arg.Set verbose, " print the commands run and the messages of Rocq";
  "--quoting", Arg.Symbol (["metarocq"; "verified"], fun q -> verified_quoting := (q = "verified")),
  " how the definitions are read: by MetaRocq's quotation of Rocq's environment\
  \ (metarocq, the default), or by the verified reader of .vo files (verified), which\
  \ reads the library LIB, compiled, and its dependencies from their files, and\
  \ quotes only constants and inductive types (giving a universe polymorphic one an\
  \ instance of its own); check then checks the whole environment of LIB and of its\
  \ dependencies at once";
  "--quote-sharing", Arg.Set quote_sharing,
  " MetaRocq's quotation (--quoting metarocq) quotes a subterm that the kernel shares once,\
  \ and shares its quoted value (the option MetaRocq Quotation Sharing, which needs\
  \ MetaRocq#1387): much faster on large proofs, a bit slower on small terms";
  "--bootstrap", Arg.Symbol (["verified"; "unverified-remap"], fun b -> remap := (b = "unverified-remap")),
  " which bootstrapped compiler and checker run: the ones compiled by the verified\
  \ pipeline of CertiRocq (verified, the default), or the ones whose numbers (nat,\
  \ positive, N, Z) are integers of arbitrary size, with an arithmetic in C, on GMP,\
  \ which is trusted (unverified-remap: CertiRocq.Plugin.RemapBig)";
]

let compile_options = [
  "-O", Arg.Int (fun n -> add_compiler_arg (O.OPT n)),
  "N  optimization level of CertiRocq (default: 2); 3 adds the LambdaBox optimisations but\
  \ the common subexpression elimination; --anf-opt adjusts its LambdaANF passes";
  "--anf-opt", Arg.String (fun s -> add_compiler_arg (O.ANF_OPT s)),
  "NAME  turn the setting NAME of the LambdaANF pipeline on, or off with noNAME, on top of\
  \ the defaults of -O (repeatable, applied in order): lambda_lift, inline_wrappers,\
  \ inline_known, inline_before, inline_after, dpe, unthunk, literals, case, eta, spec,\
  \ apply, all; to bisect the LambdaANF passes";
  "--cps", Arg.Unit (fun () -> add_compiler_arg O.CPS), " compile through CPS";
  "--typed-erasure", Arg.Unit (fun () -> add_compiler_arg O.TYPED_ERASURE),
  " use typed erasure";
  "--bypass-qed", Arg.Unit (fun () -> add_compiler_arg O.BYPASS_QED),
  " also compile the bodies of opaque definitions (closed with Qed): by default they\
  \ are axioms, which is enough for proofs, which erasure removes, but not for a\
  \ computation (check always checks them, with their bodies)";
  "--time", Arg.Unit (fun () -> add_compiler_arg O.TIME), " time the phases of CertiRocq";
  "--allow-unverified-remappings", Arg.Unit (fun () -> add_compiler_arg O.UNVERIFIED_REMAPPINGS),
  " allow remapping inductive types to constants (CertiRocq Extract Inductive To Constants):\
  \ that the constants behave as the constructors and eliminators of the inductive type is not\
  \ verified";
]

let cc_options = [
  "--cc", Arg.String (fun s -> cc := Some s),
  "CC  the C compiler: clang, gcc, compcert, or the path of one (default: clang, or gcc)";
  "--verified", Arg.Unit (fun () -> verified := true; add_compiler_arg O.VERIFIED),
  " use only the verified passes of CertiRocq (direct style, untyped and safe erasure),\
  \ without the constants implemented in C, with CompCert, which compiles the\
  \ runtime too (the default --cc)";
]

let only_compile = [
  "-o", Arg.String (fun s -> output := Some s),
  "EXE  the executable (default: NAME); with emit, of one definition: FILE, the base\
  \ name of the C files";
]

let only_check = [
  "--eta", Arg.Set eta,
  " the eta rules for functions and primitive records, as MetaRocq UnsafeCheck: they\
  \ are not verified, but Rocq's libraries need them";
  "--indices-matter", Arg.Set indices_matter,
  " the indices of inductive types count in their universes, as Rocq's -indices-matter";
  "--type-in-type", Arg.Clear check_univs,
  " do not check the universes, as Rocq's -type-in-type";
  "--no-check-univs", Arg.Clear check_univs, " the same as --type-in-type";
  "--no-prop-sub-type", Arg.Clear prop_sub_type, " Prop is not a subtype of Type";
  "--scope", Arg.Symbol (["closure"; "library"; "all"], fun s ->
      scope := (match s with
          | "library" -> Bootstrapped.Library
          | "all" -> Bootstrapped.All
          | _ -> Bootstrapped.Closure)),
  " the declarations checked: closure, those of the library and of its dependencies\
  \ that it needs (the default; with --quoting verified, as all); library, only those\
  \ of the library, the others being trusted, as Rocq when it compiles the library and\
  \ rocqchk -norec; all, those of the library and of all its dependencies, as rocqchk\
  \ (needs --quoting verified)";
]

let checker_flags () =
  { Config0.check_univs = !check_univs;
    prop_sub_type = !prop_sub_type; indices_matter = !indices_matter;
    lets_in_constructor_types = true; with_eta = !eta }

let only_emit = [
  "-d", Arg.String (fun d -> build_dir := d), "DIR  the directory of the C code (default: .)";
  "--glue", Arg.String (fun f -> glue := Some f),
  "FILE  also write the glue code that applies closures and reads values, to FILE.c\
  \ and FILE.h of the directory of -d";
]

(* -Q, -R, -I and -ri (in the usage text) take two arguments or start with a single
   dash, which Arg cannot express: they are taken out of the arguments before Arg
   parses them *)
let rec extract_rocq_flags = function
  | ("-Q" | "-R" as f) :: d :: lib :: rest ->
    rocq_flags := !rocq_flags @ [f, [canonical d; lib]]; extract_rocq_flags rest
  | "-I" :: d :: rest -> rocq_flags := !rocq_flags @ ["-I", [canonical d]]; extract_rocq_flags rest
  | "-ri" :: lib :: rest -> rocq_flags := !rocq_flags @ ["-ri", [lib]]; extract_rocq_flags rest
  | a :: rest -> a :: extract_rocq_flags rest
  | [] -> []

let die fmt = Printf.ksprintf (fun s -> prerr_endline (prog ^ ": " ^ s); exit 1) fmt

let log s = if !verbose then prerr_endline s

(* The compiled compiler and checker need a large C stack: as the tests of CertiRocq,
   the command runs with the hard limit of the stack as its soft limit. It sets it
   with the shell, and runs itself again. *)
let stack_variable = "CERTIROCQ_LARGE_STACK"

let ensure_large_stack () =
  if Sys.getenv_opt stack_variable = None && not Sys.win32 then begin
    Unix.putenv stack_variable "1";
    let script = {|ulimit -Ss "$(ulimit -Hs)" 2>/dev/null; exec "$0" "$@"|} in
    let args = Array.append [| "/bin/sh"; "-c"; script; Sys.executable_name |]
        (Array.sub Sys.argv 1 (Array.length Sys.argv - 1)) in
    (try Unix.execv "/bin/sh" args
     with Unix.Unix_error _ -> ())  (* runs with the current stack *)
  end

(* Libraries *)

type library =
  | Compiled of string           (* the logical name of a compiled library *)
  | Source of string * string    (* a source file and its logical name *)

(* The logical name of a file: from the last -Q/-R that covers its directory (or one
   of its ancestors, whose subdirectories they map too), or else, with a -Q of its
   directory to the empty logical path, its base name *)
let logical_name file =
  let dir = Filename.dirname file in
  let base = Filename.remove_extension (Filename.basename file) in
  let rec rel_path root d acc =
    if d = root then Some acc
    else
      let parent = Filename.dirname d in
      if parent = d then None else rel_path root parent (Filename.basename d :: acc)
  in
  let covered =
    List.find_map (fun (f, args) ->
        match f, args with
        | ("-Q" | "-R"), [root; lib] -> Option.map (fun rel -> lib, rel) (rel_path root dir [])
        | _ -> None)
      (List.rev !rocq_flags)
  in
  match covered with
  | Some (lib, rel) -> String.concat "." (List.filter ((<>) "") ((lib :: rel) @ [base]))
  | None ->
    rocq_flags := !rocq_flags @ ["-Q", [dir; ""]];
    base

(* The library of the argument LIB: a .vo is preferred to its source file *)
let library arg =
  let mtime f = (Unix.stat f).Unix.st_mtime in
  if Filename.check_suffix arg ".vo" then begin
    if not (Sys.file_exists arg) then die "%s: no such file" arg;
    Compiled (logical_name (canonical_file arg))
  end else if Filename.check_suffix arg ".v" then begin
    if not (Sys.file_exists arg) then die "%s: no such file" arg;
    let file = canonical_file arg in
    let vo = file ^ "o" in
    if Sys.file_exists vo && mtime vo >= mtime file then begin
      log (Printf.sprintf "loading %s" vo);
      Compiled (logical_name file)
    end else begin
      log (Printf.sprintf "interpreting %s%s" file
             (if Sys.file_exists vo then " (" ^ vo ^ " is older)" else ""));
      Source (file, logical_name file)
    end
  end else if Sys.file_exists arg then
    die "%s: expected a file FILE.v or FILE.vo, or a module of the load path" arg
  else Compiled arg

(* The toplevel *)

(* The results of the command. The compiled compiler and checker, and the plugins,
   print traces on the standard output, which C buffers: the command sends it to the
   standard error (-v) or drops it, for good, and prints its results on a copy of
   the original one. *)
let results = ref stdout

let redirect_stdout () =
  flush_all ();
  let out = Unix.dup Unix.stdout in
  let target =
    if !verbose then Unix.stderr else Unix.openfile "/dev/null" [Unix.O_WRONLY] 0 in
  Unix.dup2 target Unix.stdout;
  results := Unix.out_channel_of_descr out;
  (* The formatter of Rocq, with its geometry, on the results *)
  Format.pp_set_formatter_out_channel !Topfmt.std_ft !results

let result s = output_string !results s; output_char !results '\n'; flush !results

(* [pp], as Rocq prints it in a message, in a box *)
let render pp =
  let b = Buffer.create 256 in
  let ft = Format.formatter_of_buffer b and std = !Topfmt.std_ft in
  Format.pp_set_margin ft (Format.pp_get_margin std ());
  Format.pp_set_max_indent ft (Format.pp_get_max_indent std ());
  Format.pp_set_max_boxes ft (Format.pp_get_max_boxes std ());
  Format.pp_set_ellipsis_text ft (Format.pp_get_ellipsis_text std ());
  Format.fprintf ft "%a@?" Pp.pp_with (Pp.hov 0 pp);
  Buffer.contents b

(* The messages of Rocq: errors and warnings, and the others with -v *)
let feeder fb =
  match fb.Feedback.contents with
  | Feedback.Message (level, loc, qf, msg) ->
    let shown = match level with
      | Feedback.Error | Feedback.Warning -> true
      | Feedback.Notice | Feedback.Info -> !verbose
      | Feedback.Debug -> !verbose
    in
    if shown then begin
      let pre_hdr = Option.map (fun l -> Pp.(Loc.pr l ++ str ":" ++ fnl ())) loc in
      Topfmt.std_logger ~qf ?pre_hdr level msg
    end
  | _ -> ()

(* The theories that load the plugins of the bootstrapped compiler and checker, of the
   variant of --bootstrap *)
let compiler_loader () =
  (if !remap then "CertiRocq.CertiRocqC.Remap" else "CertiRocq.CertiRocqC"), "Loader"
let checker_loader () =
  (if !remap then "CertiRocq.CertiRocqCheck.Remap" else "CertiRocq.CertiRocqCheck"), "Loader"
(* The plugin of the verified quoter (bootstrap/voreader/plugin) *)
let reader_loader = "CertiRocq.VoReader.Plugin", "Loader"

(* The arguments of Rocq: the load path and the libraries of -ri, the loader of the
   plugin, and the library, required and imported or, for a source file, the name of
   the library that the toplevel defines *)
let rocq_args ~loader lib =
  let root, file = loader in
  List.concat_map (fun (f, args) -> f :: args) !rocq_flags @
  ["-rifrom"; root; file] @
  (if !verified_quoting then ["-rifrom"; fst reader_loader; snd reader_loader] else []) @
  (match lib with
   | Compiled name -> ["-ri"; name]
   | Source (_, name) -> ["-top"; (if name = "" then "Top" else name)])

let print_error e =
  Topfmt.print_err_exn e;
  flush_all ();
  exit 1

(* Starts Rocq, loads the library and runs [f] on it *)
let with_library ~loader lib f =
  let toplevel = {
    Coqtop.parse_extra = (fun _ extra -> ((), Stm.AsyncOpts.default_opts ~spawn_args:[]), extra);
    usage = { Boot.Usage.executable_name = prog; extra_args = ""; extra_options = "" };
    initial_args = Coqargs.default;
    init_extra = (fun _ injections ~opts ->
        Flags.quiet := not !verbose;
        let doc, sid =
          Stm.new_doc { Stm.doc_type = Stm.Interactive opts.Coqargs.config.logic.toplevel_name;
                        injections } in
        { Vernac.State.doc; sid; proof = None; time = None });
    run = (fun _ ~opts:_ state ->
        ignore (Feedback.add_feeder feeder);
        try
          (match lib with
           | Compiled _ -> ()
           | Source (file, _) -> ignore (Vernac.load_vernac ~echo:false ~check:true ~state file));
          Plugin_utils.set_verified_quoting !verified_quoting;
          Plugin_utils.set_quote_sharing !quote_sharing;
          f lib;
          Format.pp_print_flush !Topfmt.std_ft ();
          flush_all ()
        with e when CErrors.noncritical e -> print_error e);
  } in
  let args = rocq_args ~loader lib in
  log (String.concat " " ("rocq" :: List.map Filename.quote args));
  redirect_stdout ();
  Coqtop.start_coq toplevel args

(* The global [name] of the library *)
let global lib name =
  let qualified = match lib with
    | Compiled lib when lib <> "" -> lib ^ "." ^ name
    | _ -> name
  in
  Nametab.global (Libnames.qualid_of_string qualified)

(* The command reads the bodies of opaque definitions, as the CertiRocq commands do
   with their "opaque_access" state *)
let opaque_access = (Library.indirect_accessor [@alert "-deprecated"])


(* A fresh directory in the temporary directory, as [Filename.temp_dir] makes it, which
   is OCaml 5.1 or later: the toolbox of the CI builds with OCaml 4.14 *)
let temp_dir prefix =
  let rng = Random.State.make_self_init () in
  let rec attempt n =
    let name = Printf.sprintf "%s%06x" prefix (Random.State.bits rng land 0xffffff) in
    let d = Filename.concat (Filename.get_temp_dir_name ()) name in
    match Sys.mkdir d 0o700 with
    | () -> d
    | exception Sys_error _ when n < 1000 -> attempt (n + 1)
  in
  attempt 0

(* The directory of the generated files *)
let with_work_dir f =
  match !keep with
  | Some d ->
    if not (Sys.file_exists d) then Sys.mkdir d 0o755;
    f d
  | None ->
    let d = temp_dir "certirocq" in
    Fun.protect ~finally:(fun () -> ignore (Sys.command ("rm -rf " ^ Filename.quote d)))
      (fun () -> f d)

(* The C compiler of --cc, which the compiler uses *)
let set_cc () =
  match !cc with
  | None -> None
  | Some s ->
    let compiler =
      try
        match T.compiler_kind_of_string s with
        | Some kind -> T.c_compiler ~kind None
        | None -> T.c_compiler (Some s)
      with T.Failed msg -> die "%s" msg
    in
    Some compiler

let use_cc compiler =
  Option.iter (fun c -> Goptions.set_string_option_value ["CertiRocq"; "CC"] c.T.path) compiler

let options dir gr =
  Certirocq.make_options (O.BUILD_DIR dir :: !compiler_args) [] (Certirocq.get_name gr)

let copy src dst =
  ignore (T.execute_exn ~log ("cp " ^ Filename.quote src ^ " " ^ Filename.quote dst))

(* The C compiler: the verified pipeline goes with CompCert *)
let resolve_compiler () =
  if !verified && !cc = None then cc := Some "compcert";
  let compiler = set_cc () in
  (match compiler with
   | Some { T.kind; path } when !verified && kind <> T.CompCert ->
     die "--verified compiles the C code with CompCert, not %s" path
   | _ -> ());
  compiler

(* Commands *)

let compile lib name =
  let compiler = resolve_compiler () in
  let exe = absolute (match !output with Some o -> o | None -> name) in
  with_library ~loader:(compiler_loader ()) lib (fun lib ->
      use_cc compiler;
      let gr = global lib name in
      with_work_dir (fun dir ->
          let opts = options dir gr in
          let built = (Bootstrapped.compiler ()).build_C ~opaque_access opts gr in
          copy built exe;
          result ("certirocq: wrote " ^ exe)))

(* Checks the definitions of the library, as [CertiRocqCheck Module] *)
let check lib =
  with_library ~loader:(checker_loader ()) lib (fun lib ->
      let mp = match lib with
        | Compiled name -> Names.ModPath.MPfile (Libnames.dirpath_of_string name)
        | Source _ -> Global.current_modpath ()
      in
      let checker = Bootstrapped.checker () in
      let globals = checker.module_globals mp in
      let lib_name = Names.ModPath.to_string mp in
      (* One check of the environment of the library: its declarations and those of its
         dependencies, each once *)
      match Plugin_utils.with_quote_sharing !quote_sharing (fun () ->
          checker.check_scope ~opaque_access ~flags:(checker_flags ()) ~scope:!scope mp globals) with
      | () -> result (Printf.sprintf "Checked %d definitions of %s." (List.length globals) lib_name)
      | exception e when CErrors.noncritical e ->
        let e = Exninfo.capture e in
        Feedback.msg_warning (CErrors.iprint e);
        die "the definitions of %s, or their dependencies, do not typecheck" lib_name)

let eval lib def =
  let compiler = resolve_compiler () in
  with_library ~loader:(compiler_loader ()) lib (fun lib ->
      use_cc compiler;
      let gr = global lib def in
      with_work_dir (fun dir ->
          let value = (Bootstrapped.compiler ()).eval_gr ~opaque_access (options dir gr) gr in
          (* As Rocq prints the value of Eval, without the leading space *)
          let pp = Pp.(str " = " ++ Printer.pr_constr_env (Global.env ()) Evd.empty value) in
          let s = render pp in
          result (String.sub s 1 (String.length s - 1))))

(* Compiles the definitions of the library to C, as [CertiRocqC Compile], and
   generates the glue code, as [CertiRocqC Generate Glue] *)
let emit lib names =
  let dir = absolute !build_dir in
  if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
  with_library ~loader:(compiler_loader ()) lib (fun lib ->
      let compiler = Bootstrapped.compiler () in
      List.iter (fun name ->
          let gr = global lib name in
          let opts = options dir gr in
          let opts = match !output with Some f -> { opts with O.filename = f } | None -> opts in
          compiler.compile_only ~opaque_access opts gr;
          result ("certirocq: wrote " ^ Filename.concat dir (opts.O.filename ^ opts.O.ext ^ ".c")))
        names;
      Option.iter (fun file ->
          let opts = Certirocq.make_options [O.BUILD_DIR dir; O.OUTPUT file] [] file in
          compiler.glue ~opaque_access opts [];
          result ("certirocq: wrote " ^ Filename.concat dir (file ^ ".c")))
        !glue)

let () =
  let argv = Array.to_list Sys.argv in
  let help () =
    print_endline (Arg.usage_string
                     (Arg.align (common @ compile_options @ cc_options @ only_compile @ only_emit @ only_check))
                     usage);
    exit 0
  in
  match argv with
  | _ :: ("compile" | "check" | "eval" | "emit" as cmd) :: rest ->
    let rest = extract_rocq_flags rest in
    let specs =
      Arg.align
        (common @
         (match cmd with
          | "compile" -> compile_options @ cc_options @ only_compile
          | "eval" -> compile_options @ cc_options
          | "emit" -> compile_options @ only_compile @ only_emit
          | _ -> only_check))
    in
    (try
       Arg.parse_argv ~current:(ref 0) (Array.of_list (prog :: rest)) specs
         (fun a -> anon := !anon @ [a]) usage
     with
     | Arg.Bad msg -> prerr_string msg; exit 2
     | Arg.Help msg -> print_string msg; exit 0);
    ensure_large_stack ();
    (match cmd, !anon with
     | "compile", [lib] -> compile (library lib) "main"
     | "compile", [lib; name] -> compile (library lib) name
     | "check", [lib] -> check (library lib)
     | "eval", [lib; def] -> eval (library lib) def
     | "emit", lib :: (_ :: _ as names) ->
       if !output <> None && List.length names > 1 then die "-o: only one definition";
       emit (library lib) names
     | _ -> die "wrong arguments; see %s --help" prog)
  | _ :: ("-h" | "-help" | "--help") :: _ | [_] -> help ()
  | _ :: cmd :: _ -> die "unknown command %s; see %s --help" cmd prog
  | [] -> help ()
