exception Failed of string

type log = string -> unit

let no_log _ = ()

(* Commands *)

type line =
  | EOF
  | Info of string
  | Error of string

(* Reads standard output to its end, then standard error *)
let read_line stdout stderr =
  try Info (input_line stdout)
  with End_of_file ->
    try Error (input_line stderr)
    with End_of_file -> EOF

let push_line buf line =
  Buffer.add_string buf line;
  Buffer.add_string buf "\n"

let execute ?(log = no_log) cmd =
  log ("Executing: " ^ cmd);
  let (stdout, stdin, stderr) = Unix.open_process_full cmd (Unix.environment ()) in
  let continue = ref true in
  let outbuf, errbuf = Buffer.create 100, Buffer.create 100 in
  while !continue do
    match read_line stdout stderr with
    | EOF -> log "Program terminated"; continue := false
    | Info s -> push_line outbuf s
    | Error s -> push_line errbuf s
  done;
  let status = Unix.close_process_full (stdout, stdin, stderr) in
  status, Buffer.contents outbuf, Buffer.contents errbuf

let execute_exn ?log cmd =
  let status, out, err = execute ?log cmd in
  let fail what =
    raise (Failed (Printf.sprintf "Command %s %s.\nstdout: %s\nstderr: %s" cmd what out err))
  in
  match status with
  | Unix.WEXITED 0 -> out, err
  | Unix.WEXITED n -> fail (Printf.sprintf "exited with code %d" n)
  | Unix.WSIGNALED n | Unix.WSTOPPED n -> fail (Printf.sprintf "was signaled with code %d" n)

let find_executable ?(log = no_log) ~what cmd =
  let whichcmd = Unix.open_process_in cmd in
  let result = try input_line whichcmd with End_of_file -> "" in
  match Unix.close_process_in whichcmd with
  | Unix.WEXITED 0 when result <> "" ->
    log (Printf.sprintf "%s is %s" what result);
    result
  | _ -> raise (Failed (what ^ " not found"))

(* C compilers *)

type compiler_kind = Clang | Gcc | CompCert

type compiler = { path : string; kind : compiler_kind }

let compiler_kind_of_string = function
  | "clang" -> Some Clang
  | "gcc" -> Some Gcc
  | "compcert" | "ccomp" -> Some CompCert
  | _ -> None

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec at i = i + m <= n && (String.sub s i m = sub || at (i + 1)) in
  at 0

let compiler_kind_of_path path =
  let name = Filename.basename path in
  if contains name "ccomp" then CompCert
  else if contains name "gcc" then Gcc
  else Clang

let executable_of_kind = function
  | Clang -> "clang"
  | Gcc -> "gcc"
  | CompCert -> "ccomp"

let c_compiler ?log ?kind path =
  match path, kind with
  | Some path, Some kind -> { path; kind }
  | Some path, None -> { path; kind = compiler_kind_of_path path }
  | None, Some kind ->
    let exe = executable_of_kind kind in
    { path = find_executable ?log ~what:exe ("command -v " ^ exe); kind }
  | None, None ->
    let path =
      find_executable ?log ~what:"C compiler"
        "command -v clang || command -v clang-11 || command -v gcc"
    in
    { path; kind = compiler_kind_of_path path }

let ocamlfind ?log = function
  | Some s -> s
  | None -> find_executable ?log ~what:"ocamlfind" "command -v ocamlfind"

(* The runtime *)

let find_runtime_dir dirs =
  List.find_opt Sys.file_exists (List.map (fun d -> Filename.concat d "runtime") dirs)

let runtime_file = Filename.concat

(* Compiling and linking *)

(* Frame pointers are kept so that profilers (e.g. macOS [sample]) see the call
   stacks of the generated code. TODO: a released version should use
   -fomit-frame-pointer instead, here, in the dune files of bootstrap/ and in
   tests/*/run.sh. gcc's tracking of where variables live, for -g, grows faster than
   linearly with the size of a function, and the top-level function of the generated C
   can be large (at -O 2, it builds the lifted literals): -fno-var-tracking-assignments
   turns it off, as in the dune files of bootstrap/. *)
let c_flags = function
  | Clang -> "-fPIC -Wno-everything -O2 -fno-omit-frame-pointer -g"
  | Gcc -> "-fPIC -w -O2 -fno-omit-frame-pointer -g -fno-var-tracking-assignments"
  | CompCert -> "-fpic -O -g"

(* Linking: CompCert passes the objects and libraries to the system's linker *)
let link_flags = function
  | Clang -> "-fPIC -Wno-everything -g"
  | Gcc -> "-fPIC -w -g"
  | CompCert -> "-g"

let compile_c ?log ?(output = ignore) ~compiler ?flags ~include_dirs src obj =
  output obj;
  let flags = match flags with Some f -> f | None -> c_flags compiler.kind in
  let includes = String.concat " " (List.map (fun d -> "-I " ^ Filename.quote d) include_dirs) in
  let cmd =
    Printf.sprintf "%s %s %s -c -o %s %s"
      (Filename.quote compiler.path) flags includes (Filename.quote obj) (Filename.quote src)
  in
  ignore (execute_exn ?log cmd)

let library_args name =
  match execute ("pkg-config --libs " ^ Filename.quote name) with
  | Unix.WEXITED 0, out, _ ->
    List.filter ((<>) "") (String.split_on_char ' ' (String.trim out))
  | _ -> ["-l" ^ name]

let link_executable ?log ?(output = ignore) ~compiler ~lib_dirs args exe =
  output exe;
  (* -Ldir: CompCert does not accept -L dir *)
  let lib_dirs = String.concat " " (List.map (fun d -> "-L" ^ Filename.quote d) lib_dirs) in
  (* -lm, after the objects: the primitive floats of the runtime (prim_floats.c) use libm,
     which is not part of the C library on Linux *)
  let cmd =
    Printf.sprintf "%s %s %s -o %s %s -lm"
      (Filename.quote compiler.path) (link_flags compiler.kind) lib_dirs
      (Filename.quote exe) (String.concat " " args)
  in
  ignore (execute_exn ?log cmd)

(* The object file of the runtime file [name ^ ".c"]: the installed one, or, with
   [compile_runtime], the one compiled from its source in [build_dir] *)
let runtime_object ?log ?output ~compiler ~runtime_dir ~build_dir ~compile_runtime name =
  if compile_runtime then begin
    let obj = Filename.concat build_dir (name ^ ".o") in
    compile_c ?log ?output ~compiler ~include_dirs:[runtime_dir]
      (runtime_file runtime_dir (name ^ ".c")) obj;
    obj
  end
  else runtime_file runtime_dir (name ^ ".o")

let gc_objects runtime_object = List.map runtime_object ["gc_stack"; "certirocq_gc"]

let gc_runtime ?log ?output ~compiler ~runtime_dir ~build_dir ?(compile_runtime = false) () =
  gc_objects (runtime_object ?log ?output ~compiler ~runtime_dir ~build_dir ~compile_runtime)

let build_executable ?log ?output ~compiler ~runtime_dir ~build_dir ?(compile_runtime = false) ?main
    link_args name =
  let runtime_object = runtime_object ?log ?output ~compiler ~runtime_dir ~build_dir ~compile_runtime in
  let main =
    match main with
    | Some m -> m
    | None -> runtime_object "certirocq_run_main"
  in
  let gc = gc_objects runtime_object in
  compile_c ?log ?output ~compiler ~include_dirs:[build_dir; runtime_dir] (name ^ ".c") (name ^ ".o");
  link_executable ?log ?output ~compiler ~lib_dirs:[build_dir; runtime_dir]
    (List.map Filename.quote gc @ Filename.quote (name ^ ".o") :: Filename.quote main :: link_args)
    name

(* Running programs *)

let run_program ~on_stdout ~on_stderr exe =
  let exe = if Filename.is_implicit exe then Filename.concat Filename.current_dir_name exe else exe in
  let (stdout, stdin, stderr) = Unix.open_process_full (Filename.quote exe) (Unix.environment ()) in
  let continue = ref true in
  while !continue do
    match read_line stdout stderr with
    | EOF -> continue := false
    | Info s -> on_stdout s
    | Error s -> on_stderr s
  done;
  ignore (Unix.close_process_full (stdout, stdin, stderr))
