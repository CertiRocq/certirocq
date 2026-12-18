(* certirocq: compile, check and evaluate the definitions of a Rocq library with the
   bootstrapped compiler (certirocqc) and checker (certirocqchk).

   The command is a custom Rocq toplevel. It loads the library: preferably compiled,
   a .vo file or a module of the load path, which it requires, or else the source
   file FILE.v, which it interprets (without writing a .vo). It also requires the
   theory that loads the plugin of the compiler or of the checker, and calls the
   functions that the plugin registers in [Certirocq_registry]. It links no plugin:
   CertiRocq.Plugin and the vanilla plugin (on which the bootstrapped compiler and
   checker build) register the same commands of Rocq, and the C code of the
   bootstrapped compiler and of the checker defines the same symbols, so that a
   process loads one of them. *)

module T = Certirocq_toolchain
module O = Certirocq_registry

let prog = "certirocq"

(* The manual: the libraries and the load path, which Cmdliner does not parse (see
   [extract_rocq_flags]) *)
let man_library = [
  `S "LIBRARIES";
  `P "LIB is a compiled library, FILE.vo or a module of the load path (e.g. \
      Stdlib.Lists.List), or a source file FILE.v: the command loads FILE.vo instead when \
      it is not older, and else interprets FILE.v. The command requires and imports LIB: \
      the registrations of the libraries that it imports (CertiRocq Register, Extract \
      Inductive, Unbox Constructors) apply to the compilation.";
  `S "LOAD PATH";
  `P "As rocq, before or among the other options:";
  `I ("$(b,-Q) $(i,DIR) $(i,LIB)", "map DIR and its subdirectories to the logical path LIB");
  `I ("$(b,-R) $(i,DIR) $(i,LIB)", "as -Q, and allow partially qualified names");
  `I ("$(b,-I) $(i,DIR)", "add DIR to the OCaml load path");
  `I ("$(b,-ri) $(i,LIB)", "require and import the library LIB first, for its registrations");
]

(* Options *)

let verbose = ref false
let rocq_flags = ref []         (* -Q, -R and -I, in order *)
let output = ref None
let cc = ref None
let verified = ref false
let keep = ref None             (* the directory to keep the generated files in *)
let verified_quoting = ref false (* --quoting verified *)
let quote_sharing = ref false   (* --quote-sharing *)
(* --compiler: an extracted compiler, CertiRocq.Plugin or the vanilla plugin, or the
   bootstrapped one, compiled by the verified pipeline or with remapped numbers; each
   is a plugin, which the command loads (see [compiler_loader]) *)
type compiler_choice = Ocaml | Vanilla_ocaml | Bootstrapped_verified | Bootstrapped_remap
let compiler_choice = ref Bootstrapped_verified
(* --target: what the definitions are compiled to, C code or a WebAssembly module *)
type target = C | Wasm
let target = ref C
let checker_remap = ref false   (* --checker unverified-remap *)
(* The flags of check, MetaRocq's checker_flags: Rocq's by default *)
let check_univs = ref true
let prop_sub_type = ref true
let indices_matter = ref false
let eta = ref false
let scope = ref O.Closure (* --scope *)
let build_dir = ref "."         (* the directory of the C code of emit *)
let glue = ref None             (* the file name of the glue code of emit *)
(* The options of the compiler, by name as in the table of the plugins
   ([Certirocq_registry.options]): -O first, then the others ([compiler_args_t]) *)
let compiler_args = ref ["O", "2"]

let absolute d =
  if d = Filename.current_dir_name then Sys.getcwd ()
  else if Filename.is_relative d then Filename.concat (Sys.getcwd ()) d else d

(* The canonical path of an existing directory, to compare directories *)
let canonical d = try Unix.realpath d with Unix.Unix_error _ -> absolute d

(* The path of a file in the canonical path of its directory, without following a
   link to the file itself (as dune makes, in its sandboxes) *)
let canonical_file f = Filename.concat (canonical (Filename.dirname f)) (Filename.basename f)

let checker_flags () =
  { O.check_univs = !check_univs;
    prop_sub_type = !prop_sub_type; indices_matter = !indices_matter; with_eta = !eta }

(* -Q, -R, -I and -ri (in the manual) take two arguments or start with a single
   dash, which Cmdliner cannot express: they are taken out of the arguments before
   Cmdliner parses them *)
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

(* --time or --time-anf: the compiler prints the time of its phases, in messages *)
let timing () = List.mem_assoc "time" !compiler_args || List.mem_assoc "time-anf" !compiler_args

(* With --time, [f ()], whose wall-clock time, as Rocq's Time gives it, goes to the
   standard error: the compilation without the loading of the library *)
let timed what f =
  if not (List.mem_assoc "time" !compiler_args) then f ()
  else begin
    let start = Unix.gettimeofday () in
    let r = f () in
    Printf.eprintf "certirocq: %s in %.3f s\n%!" what (Unix.gettimeofday () -. start);
    r
  end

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

(* The messages of Rocq: errors and warnings, and the others with -v or --time (the
   compiler prints the times of its phases in debug messages) *)
let feeder fb =
  match fb.Feedback.contents with
  | Feedback.Message (level, loc, qf, msg) ->
    let shown = match level with
      | Feedback.Error | Feedback.Warning -> true
      | Feedback.Notice | Feedback.Info | Feedback.Debug -> !verbose || timing ()
    in
    if shown then begin
      let pre_hdr = Option.map (fun l -> Pp.(Loc.pr l ++ str ":" ++ fnl ())) loc in
      match level with
      | Feedback.Error | Feedback.Warning -> Topfmt.std_logger ~qf ?pre_hdr level msg
      | _ ->
        (* On the standard error: the standard output has only the results *)
        let msg = match pre_hdr with Some hdr -> Pp.(hdr ++ msg) | None -> msg in
        Format.fprintf !Topfmt.err_ft "@[%a@]@." Pp.pp_with msg
    end
  | _ -> ()

(* The theories that load the plugins of the compiler (--compiler) and of the checker
   (--checker) *)
let compiler_loader () =
  match !compiler_choice with
  | Ocaml ->
    (* The verified reader is a plugin on the vanilla plugin *)
    if !verified_quoting then
      die "--quoting verified goes with the compilers of the vanilla plugin, not with --compiler ocaml";
    "CertiRocq.Plugin", "CertiRocq"
  | Vanilla_ocaml -> "CertiRocq.VanillaPlugin", "CertiRocqVanilla"
  | Bootstrapped_verified -> "CertiRocq.CertiRocqC", "Loader"
  | Bootstrapped_remap -> "CertiRocq.CertiRocqC.Remap", "Loader"
let checker_loader () =
  (if !checker_remap then "CertiRocq.CertiRocqCheck.Remap" else "CertiRocq.CertiRocqCheck"), "Loader"

(* The compiler of --compiler, which its plugin registers when its theory loads it *)
let the_compiler () : O.compiler =
  O.compiler (match !compiler_choice with
      | Ocaml -> "ocaml"
      | Vanilla_ocaml -> "vanilla-ocaml"
      | Bootstrapped_verified | Bootstrapped_remap -> "bootstrapped")

(* The plugin of the verified quoter (bootstrap/voreader/plugin) *)
let reader_loader = "CertiRocq.VoReader.Plugin", "Loader"

(* The arguments of Rocq: the load path and the libraries of -ri, the loader of the
   plugin, and the library, if any, required and imported or, for a source file, the
   name of the library that the toplevel defines *)
let rocq_args ~loader lib =
  let root, file = loader in
  List.concat_map (fun (f, args) -> f :: args) !rocq_flags @
  ["-rifrom"; root; file] @
  (if !verified_quoting then ["-rifrom"; fst reader_loader; snd reader_loader] else []) @
  (match lib with
   | None -> []
   | Some (Compiled name) -> ["-ri"; name]
   | Some (Source (_, name)) -> ["-top"; (if name = "" then "Top" else name)])

let print_error e =
  Topfmt.print_err_exn e;
  flush_all ();
  exit 1

(* Starts Rocq, loads the plugin of [loader] and the library [lib], if any, and runs [f] *)
let start_rocq ~loader lib f =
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
           | None | Some (Compiled _) -> ()
           | Some (Source (file, _)) ->
             ignore (Vernac.load_vernac ~echo:false ~check:true ~state file));
          O.verified_quoting := !verified_quoting;
          O.quote_sharing := !quote_sharing;
          (* With --time, MetaRocq's timings too (its erasure) *)
          if List.mem_assoc "time" !compiler_args then
            (try Goptions.set_bool_option_value ["MetaRocq"; "Timing"] true
             with e when CErrors.noncritical e -> ());
          f ();
          Format.pp_print_flush !Topfmt.std_ft ();
          flush_all ()
        with e when CErrors.noncritical e -> print_error e);
  } in
  let args = rocq_args ~loader lib in
  log (String.concat " " ("rocq" :: List.map Filename.quote args));
  redirect_stdout ();
  Coqtop.start_coq toplevel args

(* Runs [f] on the library [lib], once loaded *)
let with_library ~loader lib f = start_rocq ~loader (Some lib) (fun () -> f lib)

(* Runs [f] once the plugin of [loader] is loaded, without a library *)
let with_loader ~loader f = start_rocq ~loader None f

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

let options dir = ("build-dir", dir) :: !compiler_args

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

(* Compiles the definition [name] of the library to a WebAssembly module: as there is
   nothing to link, the module is the result *)
let compile_wasm lib name =
  if !cc <> None then die "--cc: a WebAssembly module is not compiled by a C compiler";
  let out = absolute (match !output with Some o -> o | None -> name ^ ".wasm") in
  with_library ~loader:(compiler_loader ()) lib (fun lib ->
      let gr = global lib name in
      with_work_dir (fun dir ->
          let built = timed ("compiled " ^ name) (fun () ->
              (the_compiler ()).compile_wasm ~opaque_access (options dir) gr) in
          copy built out;
          result ("certirocq: wrote " ^ out)))

let compile lib name =
  match !target with
  | Wasm -> compile_wasm lib name
  | C ->
  let compiler = resolve_compiler () in
  let exe = absolute (match !output with Some o -> o | None -> name) in
  with_library ~loader:(compiler_loader ()) lib (fun lib ->
      use_cc compiler;
      let gr = global lib name in
      with_work_dir (fun dir ->
          let built = timed ("built " ^ name) (fun () ->
              (the_compiler ()).build_C ~opaque_access (options dir) gr) in
          copy built exe;
          result ("certirocq: wrote " ^ exe)))

(* Checks the definitions of the library, as [CertiRocqCheck Module] *)
let check lib =
  with_library ~loader:(checker_loader ()) lib (fun lib ->
      let mp = match lib with
        | Compiled name -> Names.ModPath.MPfile (Libnames.dirpath_of_string name)
        | Source _ -> Global.current_modpath ()
      in
      let checker = O.checker () in
      let globals = checker.module_globals mp in
      let lib_name = Names.ModPath.to_string mp in
      (* One check of the environment of the library: its declarations and those of its
         dependencies, each once *)
      match O.with_quote_sharing !quote_sharing (fun () ->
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
          let value = timed ("evaluated " ^ def) (fun () ->
              (the_compiler ()).eval_gr ~opaque_access (options dir) gr) in
          (* As Rocq prints the value of Eval, without the leading space *)
          let pp = Pp.(str " = " ++ Printer.pr_constr_env (Global.env ()) Evd.empty value) in
          let s = render pp in
          result (String.sub s 1 (String.length s - 1))))

(* check vo: the report of the verified reader of .vo files (the plugin of
   bootstrap/voreader, Reports.v of MetaRocq/vo-checker), as the program bootstrap/voreader/programs/voreader.v
   prints it *)
type vo_report = Vo_file | Vo_translate | Vo_deps | Vo_rewrite
let vo_report = ref Vo_file
let vo_hashes = ref []          (* [] or the option -h or -v of the reader *)

(* The lines of the reader that tell that a file cannot be read, decoded or written back
   as it is *)
let vo_failure line =
  let rec contains s i =
    i + String.length s <= String.length line
    && (String.sub line i (String.length s) = s || contains s (i + 1)) in
  List.exists (fun s -> String.ends_with ~suffix:s line)
    [": cannot be read"; ": not a .vo file"; ": cannot be parsed"; ": cannot be decoded";
     ": no segment"; ": cannot be rewritten"]
  || contains ": differs at byte " 0 || contains ": cannot write " 0
  || String.ends_with ~suffix:", md5 differs" line

let vo files =
  List.iter (fun f -> if not (Sys.file_exists f) then die "%s: no such file" f) files;
  let args = match !vo_report, files with
    | (Vo_file | Vo_translate | Vo_deps), _ when !output <> None ->
      die "check vo: -o goes with --rewrite"
    | Vo_file, [file] -> file :: !vo_hashes
    | Vo_file, _ -> die "check vo: one file, but with --translate"
    | (Vo_translate | Vo_deps | Vo_rewrite), _ when !vo_hashes <> [] ->
      die "check vo: --hashes and --all-hashes go without --translate, --deps and --rewrite"
    | Vo_translate, _ -> "-t" :: files
    | Vo_deps, [file] -> ["-d"; file]
    | Vo_deps, _ -> die "check vo --deps: one file"
    | Vo_rewrite, [file] ->
      "-w" :: file :: (match !output with Some out -> ["-o"; out] | None -> [])
    | Vo_rewrite, _ -> die "check vo --rewrite: one file"
  in
  with_loader ~loader:reader_loader (fun () ->
      let lines = (O.vo_report ()) args in
      List.iter result lines;
      if List.exists vo_failure lines then exit 1;
      (* With -o, the file written back is compared with FILE.vo by cmp, outside the
         reader *)
      match !output, files with
      | Some out, [file] ->
        if !verbose then Printf.eprintf "%s\n%!" (Filename.quote_command "cmp" [file; out]);
        (* On the results: the standard output is redirected (redirect_stdout) *)
        let pid = Unix.create_process "cmp" [|"cmp"; file; out|] Unix.stdin
            (Unix.descr_of_out_channel !results) Unix.stderr in
        (match Unix.waitpid [] pid with
         | _, Unix.WEXITED 0 -> result (file ^ ": identical to " ^ out)
         | _ -> exit 1)
      | _ -> ())

(* Compiles the definitions of the library to C, as [CertiRocqC Compile], and
   generates the glue code, as [CertiRocqC Generate Glue]; or, with --target wasm, to
   WebAssembly modules, as [CertiRocqC Compile Wasm] *)
let emit lib names =
  if !target = Wasm && !glue <> None then die "--glue: the glue code is C code, of --target c";
  let dir = absolute !build_dir in
  if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
  with_library ~loader:(compiler_loader ()) lib (fun lib ->
      let compiler = the_compiler () in
      List.iter (fun name ->
          let gr = global lib name in
          let opts = options dir @ (match !output with Some f -> ["output", f] | None -> []) in
          let compile = match !target with
            | C -> compiler.compile_only
            | Wasm -> compiler.compile_wasm in
          let file = timed ("compiled " ^ name) (fun () -> compile ~opaque_access opts gr) in
          result ("certirocq: wrote " ^ file))
        names;
      Option.iter (fun file ->
          compiler.glue ~opaque_access ["build-dir", dir; "output", file];
          result ("certirocq: wrote " ^ Filename.concat dir (file ^ ".c")))
        !glue)

(* Writes the last IR (λANF) of the definitions of the library, as [CertiRocq Show IR] *)
let show_ir lib names =
  let dir = absolute !build_dir in
  if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
  with_library ~loader:(compiler_loader ()) lib (fun lib ->
      let compiler = the_compiler () in
      List.iter (fun name ->
          let gr = global lib name in
          let opts = options dir @ (match !output with Some f -> ["output", f] | None -> []) in
          let file = timed ("compiled " ^ name) (fun () -> compiler.show_ir ~opaque_access opts gr) in
          result ("certirocq: wrote " ^ file))
        names)

(* The command line, with Cmdliner. A term sets the references of its options; the
   functions of the commands run after them. *)

open Cmdliner

let set r t = Term.(const (fun v -> r := v) $ t)
let ( &&& ) t1 t2 = Term.(const (fun () () -> ()) $ t1 $ t2)
let all ts = List.fold_left ( &&& ) (Term.const ()) ts

let common_t = all [
    Term.(const (fun d -> keep := Option.map absolute d) $
          Arg.(value & opt (some string) None & info ["keep"] ~docv:"DIR"
                 ~doc:"Keep the generated files (C code, objects) in $(docv)."));
    set verbose Arg.(value & flag & info ["v"] ~doc:"Print the commands run and the messages of Rocq.");
    set verified_quoting Arg.(value & opt (enum ["metarocq", false; "verified", true]) false &
                              info ["quoting"] ~docv:"QUOTING" ~doc:
      "How the definitions are read: by MetaRocq's quotation of Rocq's environment \
       ($(b,metarocq), the default), or by the verified reader of .vo files \
       ($(b,verified)), which reads the library LIB, compiled, and its dependencies from \
       their files, and quotes only constants and inductive types (giving a universe \
       polymorphic one an instance of its own); check then checks the whole environment \
       of LIB and of its dependencies at once.");
    set quote_sharing Arg.(value & flag & info ["quote-sharing"] ~doc:
      "MetaRocq's quotation ($(b,--quoting metarocq)) quotes a subterm that the kernel \
       shares once, and shares its quoted value (the option MetaRocq Quotation Sharing, \
       which needs MetaRocq#1387): much faster on large proofs, a bit slower on small \
       terms.");
  ]

(* The options of the compiler, from the table of the plugin, but those that the command
   sets itself (the build directory, the file names), those among the common ones, and
   c-backend, which only CompileIO reads *)
let cli_excluded = ["output"; "build-dir"; "quote-sharing"; "c-backend"]

(* An option of the table, by name with its argument, as the plugins take them *)
let term_of_spec (s : O.option_spec) : (string * string) list Term.t =
  let n = s.O.name in
  let spec_info docv = Arg.info [n] ?docv ~doc:s.O.doc in
  let named = List.map (fun v -> n, v) in
  match s.O.kind with
  | O.Flag -> Term.(const (fun l -> if List.mem true l then [n, ""] else []) $ Arg.(value & flag_all (spec_info None)))
  | O.Nat v ->
    Term.(const (List.map (fun i -> n, string_of_int i)) $ Arg.(value & opt_all int [] (spec_info (Some v))))
  | O.String v -> Term.(const named $ Arg.(value & opt_all string [] (spec_info (Some v))))
  | O.Name (v, names) ->
    Term.(const named $ Arg.(value & opt_all (enum (List.map (fun n -> n, n) names)) [] (spec_info (Some v))))

(* -O first, as the default -O 2, then the others, each in the order of its occurrences:
   Cmdliner does not keep the order of different options, and -O 3 sets the λ□
   optimisations that --lbox-opt adjusts. Without the options [excluded] as well *)
let compiler_args_t ?(excluded = []) () =
  let excluded = excluded @ cli_excluded in
  let specs = List.filter (fun s -> not (List.mem s.O.name excluded)) O.compiler_options in
  let args = List.fold_right (fun s acc -> Term.(const ( @ ) $ term_of_spec s $ acc))
      specs (Term.const []) in
  Term.(const (fun l ->
      let opt, rest = List.partition (fun (n, _) -> n = "O") l in
      compiler_args := ("O", "2") :: opt @ rest;
      verified := List.mem_assoc "verified" l) $ args)

let compiler_choice_t =
  set compiler_choice Arg.(value & opt (enum ["ocaml", Ocaml;
                                             "vanilla-ocaml", Vanilla_ocaml;
                                             "verified", Bootstrapped_verified;
                                             "unverified-remap", Bootstrapped_remap])
                             Bootstrapped_verified & info ["compiler"] ~docv:"COMPILER" ~doc:
    "Which compiler runs: one extracted to OCaml, or one bootstrapped, compiled to C. \
     $(b,ocaml) is the plugin CertiRocq.Plugin, as its $(b,CertiRocq \
     Compile): its extraction maps strings, integers and floats to OCaml's own. \
     $(b,vanilla-ocaml) is the plugin CertiRocq.VanillaPlugin, whose extraction keeps the data \
     representation of CertiRocq's C code, which the bootstrapped compilers share. \
     $(b,verified) (the default) is the bootstrapped compiler compiled by the verified \
     pipeline of CertiRocq, and $(b,unverified-remap) the one compiled with its numbers (nat, \
     positive, N, Z) as integers of arbitrary size, with an arithmetic in C, on GMP, \
     which is trusted (CertiRocq.Plugin.RemapBig). The registrations of the libraries \
     (CertiRocq Register, Extract Inductives...) are those made for the plugin of the \
     compiler that runs.")

let cc_t =
  Term.(const (fun c -> cc := c) $ Arg.(value & opt (some string) None & info ["cc"] ~docv:"CC" ~doc:
    "The C compiler: clang, gcc, compcert, or the path of one (default: clang, or gcc; \
     compcert with $(b,--verified))."))

let target_t = set target Arg.(value & opt (enum ["c", C; "wasm", Wasm]) C &
                               info ["target"] ~docv:"TARGET" ~doc:
    "What the definitions are compiled to: C code ($(b,c), the default), or a WebAssembly \
     module ($(b,wasm)), by the backend of theories/CodegenWasm, whose correctness is \
     proved. The compilers of the vanilla plugin ($(b,--compiler vanilla-ocaml)) have no \
     backend to WebAssembly.")

let output_t doc = Term.(const (fun o -> output := o) $ Arg.(value & opt (some string) None & info ["o"] ~docv:"FILE" ~doc))

let lib_t = Arg.(required & pos 0 (some string) None & info [] ~docv:"LIB" ~doc:"The library (see LIBRARIES).")

let checker_t = all [
    set checker_remap Arg.(value & opt (enum ["verified", false; "unverified-remap", true]) false &
                           info ["checker"] ~docv:"CHECKER" ~doc:
      "Which bootstrapped checker runs: the one compiled by the verified pipeline \
       ($(b,verified), the default), or the one whose numbers are integers of arbitrary \
       size, with an arithmetic in C, on GMP, which is trusted ($(b,unverified-remap)).");
    set eta Arg.(value & flag & info ["eta"] ~doc:
      "The eta rules for functions and primitive records, as MetaRocq UnsafeCheck: they \
       are not verified, but Rocq's libraries need them.");
    set indices_matter Arg.(value & flag & info ["indices-matter"] ~doc:
      "The indices of inductive types count in their universes, as Rocq's -indices-matter.");
    Term.(const (fun b -> check_univs := not b) $ Arg.(value & flag & info ["type-in-type"; "no-check-univs"] ~doc:
      "Do not check the universes, as Rocq's -type-in-type."));
    Term.(const (fun b -> prop_sub_type := not b) $ Arg.(value & flag & info ["no-prop-sub-type"] ~doc:
      "Prop is not a subtype of Type."));
    set scope Arg.(value & opt (enum ["closure", O.Closure; "library", O.Library;
                                      "all", O.All]) O.Closure &
                   info ["scope"] ~docv:"SCOPE" ~doc:
      "The declarations checked: $(b,closure), those of the library and of its \
       dependencies that it needs (the default; with $(b,--quoting verified), as all); \
       $(b,library), only those of the library, the others being trusted, as Rocq when it \
       compiles the library and rocqchk -norec; $(b,all), those of the library and of all \
       its dependencies, as rocqchk (needs $(b,--quoting verified)).");
  ]

let build_dir_t doc =
  Term.(const (fun d -> build_dir := d) $ Arg.(value & opt string "." & info ["d"] ~docv:"DIR" ~doc))

let emit_t = all [
    build_dir_t "The directory of the C code, or of the WebAssembly modules.";
    Term.(const (fun g -> glue := g) $ Arg.(value & opt (some string) None & info ["glue"] ~docv:"FILE" ~doc:
      "Also write the glue code that applies closures and reads values, to $(docv).c and \
       $(docv).h of the directory of $(b,-d)."));
  ]

(* A command: its options set the references, then it runs *)
let command_term options run =
  Term.(const (fun () f -> ensure_large_stack (); f ()) $ all options $ run)

let command name ~doc options run =
  Cmd.v (Cmd.info name ~doc ~man:man_library) (command_term options run)

let show_ir_cmd =
  command "show-ir" ~doc:"Write, instead of an executable, the last intermediate \
                          representation (λANF, after its optimisations) of the \
                          definitions NAME... of LIB, as $(b,CertiRocq Show IR): for the \
                          definition M.NAME, where M is the module of LIB, the file \
                          M.NAME.ir, or FILE.ir with $(b,-o) FILE, in the directory of \
                          $(b,-d)."
    [common_t; compiler_choice_t; compiler_args_t ();
     build_dir_t "The directory of the IR files.";
     output_t "Of one definition: the base name of the IR file."]
    Term.(const (fun lib names () ->
        if !output <> None && List.length names > 1 then die "-o: only one definition";
        show_ir (library lib) names) $ lib_t $
          Arg.(non_empty & pos_right 0 string [] & info [] ~docv:"NAME"))

(* compile LIB [NAME], and its subcommand show-ir *)
let compile_cmd =
  Cmd.group
    (Cmd.info "compile" ~man:man_library
       ~doc:"Compile the definition NAME of LIB (default: main) to an executable, linked \
             with the runtime of CertiRocq, or with $(b,--target wasm) to a WebAssembly \
             module; $(b,compile show-ir) writes its last intermediate representation \
             instead.")
    ~default:(command_term
      [common_t; compiler_choice_t; compiler_args_t (); cc_t; target_t;
       output_t "The executable (default: NAME), or the WebAssembly module (default: \
                 NAME.wasm)."]
      Term.(const (fun lib name () -> compile (library lib) name) $ lib_t $
            Arg.(value & pos 1 string "main" & info [] ~docv:"NAME")))
    [show_ir_cmd]

let check_doc = "Check the definitions of LIB, including the bodies of the opaque ones \
                 (closed with Qed). $(b,certirocq check vo) reads .vo files with the \
                 verified reader instead (see $(b,certirocq check vo --help))."

let check_cmd =
  command "check" ~doc:check_doc [common_t; checker_t]
    Term.(const (fun lib () -> check (library lib)) $ lib_t)

let vo_t = all [
    set verbose Arg.(value & flag & info ["v"] ~doc:"Print the commands run and the messages of Rocq.");
    set vo_report Arg.(value & vflag Vo_file [
        Vo_translate, info ["translate"] ~doc:
          "Translate the libraries FILE.vo... to MetaRocq, in this order, each in the \
           environment of those before it (their dependencies first), and print a line \
           for each declaration of the last one: its name and three hashes, of the \
           declaration, of the declaration without the universe instances of inductive \
           types, and of the declaration without the names of binders, to compare with \
           MetaRocq's quotation (ref/quoteref.sh of MetaRocq/vo-checker).";
        Vo_deps, info ["deps"] ~doc:
          "Print the logical names of the direct dependencies of the library FILE.vo.";
        Vo_rewrite, info ["rewrite"] ~doc:
          "Write FILE.vo back from the values that the reader parses, with the verified \
           writer of marshalled values and of .vo files (VoWrite.v), and compare: print, \
           for each segment and then for the whole file, whether the bytes written are \
           identical, or the first byte where they differ. Fails if they differ. With \
           $(b,-o), writes the file to OUT instead, and compares it with FILE.vo with \
           $(b,cmp)."]);
    set vo_hashes Arg.(value & vflag [] [
        ["-h"], info ["hashes"] ~doc:
          "Also print a hash of the decoded opaque proofs and one of the decoded library, \
           to compare with those of Rocq's kernel (ref/refterms.ml of MetaRocq/vo-checker).";
        ["-v"], info ["all-hashes"] ~doc:
          "As $(b,--hashes), and also the hash of each opaque proof and of each field of \
           the library."]);
    output_t "With $(b,--rewrite): write the file written back to $(docv), and compare \
              it with FILE.vo with $(b,cmp) (not in memory).";
  ]

(* A subcommand of check, which Cmdliner cannot add to check: a group of commands takes
   no positional argument of its own, such as the LIB of check. The command line
   [check vo ...] is parsed with check as a group (see below). *)
let vo_cmd =
  Cmd.v (Cmd.info "vo" ~doc:
           "Read the .vo file FILE.vo with the verified reader of .vo files (the plugin of \
            bootstrap/voreader, CertiRocq.VoReader.Plugin), through all its layers, and \
            print, for each segment of the file, its number of objects, a digest of its \
            heap and the schemas it is valid for; then whether the opaque proofs and the \
            library decode. Fails if the file cannot be read, parsed or decoded. The \
            options give the reports of bootstrap/voreader/programs/voreader.v."
           ~man:[`S "LOAD PATH";
                 `P "As rocq, $(b,-Q), $(b,-R) and $(b,-I), for the plugin of the reader."])
    Term.(const (fun () files -> ensure_large_stack (); vo files) $ vo_t $
          Arg.(non_empty & pos_all file [] & info [] ~docv:"FILE.vo"))

let eval_cmd =
  command "eval" ~doc:"Evaluate the definition NAME of LIB and print its value (a \
                       first-order value)."
    (* Eval names the files and the functions that it generates itself *)
    [common_t; compiler_choice_t; compiler_args_t ~excluded:["output-suffix"; "entry-point"] ();
     cc_t]
    Term.(const (fun lib def () -> eval (library lib) def) $ lib_t $
          Arg.(required & pos 1 (some string) None & info [] ~docv:"NAME"))

let emit_cmd =
  command "emit" ~doc:"Write the C code of the definitions NAME... of LIB, without \
                       building an executable: for the definition M.NAME, where M is the \
                       module of LIB, the files M.NAME.c and M.NAME.h (e.g. \
                       Stdlib.Lists.List.map.c), or FILE.c and FILE.h with $(b,-o) FILE, \
                       in the directory of $(b,-d); with $(b,--target wasm), the \
                       WebAssembly module M.NAME.wasm, or FILE.wasm."
    [common_t; compiler_choice_t; compiler_args_t (); emit_t; target_t;
     output_t "Of one definition: the base name of the C files."]
    Term.(const (fun lib names () ->
        if !output <> None && List.length names > 1 then die "-o: only one definition";
        emit (library lib) names) $ lib_t $
          Arg.(non_empty & pos_right 0 string [] & info [] ~docv:"NAME"))

let () =
  let argv = Array.of_list (prog :: extract_rocq_flags (List.tl (Array.to_list Sys.argv))) in
  let info = Cmd.info prog ~man:man_library
      ~doc:"Compile, check and evaluate the definitions of a Rocq library with the \
            extracted or bootstrapped compiler (certirocqc) and checker (certirocqchk)" in
  let check = match Array.to_list argv with
    | _ :: "check" :: "vo" :: _ -> Cmd.group (Cmd.info "check" ~doc:check_doc) [vo_cmd]
    | _ -> check_cmd
  in
  exit (Cmd.eval ~argv (Cmd.group ~default:Term.(ret (const (`Help (`Auto, None)))) info
                          [compile_cmd; check; eval_cmd; emit_cmd]))
