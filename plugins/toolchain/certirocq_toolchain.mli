(** The C toolchain of CertiRocq: finding the C compiler, compiling the C code that
    CertiRocq generates, linking it with the runtime and running the result.

    It does not depend on Rocq, so that the plugins and the [certirocq] command share
    it. Logging goes through the [log] argument of each function (nothing by default),
    and failures raise [Failed]. *)

exception Failed of string
(** A command failed, or a program was not found. The message says which. *)

type log = string -> unit

(** The functions that write files take [output], called on the path of each file before
    they write it (e.g. to refuse to overwrite a file). *)

(** {1 Commands} *)

val execute : ?log:log -> string -> Unix.process_status * string * string
(** [execute cmd] runs the shell command [cmd], and returns its status and what it
    printed on its standard output and error. *)

val execute_exn : ?log:log -> string -> string * string
(** As [execute], but raises [Failed] unless the command exits with code 0. *)

val find_executable : ?log:log -> what:string -> string -> string
(** [find_executable ~what cmd] runs the shell command [cmd] (e.g. [command -v clang]),
    and returns the first line it prints: the path of the program [what]. *)

(** {1 C compilers} *)

type compiler_kind = Clang | Gcc | CompCert

type compiler = { path : string; kind : compiler_kind }

val compiler_kind_of_string : string -> compiler_kind option
(** ["clang"], ["gcc"] or ["compcert"] (or ["ccomp"]). *)

val compiler_kind_of_path : string -> compiler_kind
(** The kind of a C compiler, from the name of its executable: CompCert's is
    [ccomp], gcc's contains [gcc], others are taken to be clang-compatible. *)

val c_compiler : ?log:log -> ?kind:compiler_kind -> string option -> compiler
(** The C compiler: the given executable, of the given kind or else of the kind its
    name says; or the executable of the given kind ([clang], [gcc] or [ccomp]) in the
    [PATH]; or else clang, or else gcc. *)

val ocamlfind : ?log:log -> string option -> string
(** [ocamlfind]: the given one, or else the one of the [PATH]. *)

(** {1 The runtime} *)

val find_runtime_dir : string list -> string option
(** [find_runtime_dir dirs] is the first [runtime] subdirectory, of the given
    directories of the [CertiRocq.Plugin] library, that exists. The runtime is
    installed there. *)

val runtime_file : string -> string -> string
(** [runtime_file runtime_dir name]: the file [name] of the runtime. *)

(** {1 Compiling and linking} *)

val c_flags : compiler_kind -> string
(** The flags of the C compiler for the generated code: position-independent and
    optimized code, without warnings (the generated code stores function pointers in
    values without casts). Position-independent code can be linked into the shared
    libraries that [CertiRocq Eval] loads, with any of the compilers. *)

val compile_c :
  ?log:log -> ?output:(string -> unit) -> compiler:compiler -> ?flags:string ->
  include_dirs:string list -> string -> string -> unit
(** [compile_c ~compiler ~include_dirs src obj] compiles the C file [src] to the
    object file [obj], with [flags] ([c_flags compiler.kind] by default). *)

val library_args : string -> string list
(** The linker arguments for the C library [name]: those that [pkg-config] gives, or
    [-lname] if it is not installed or does not know the library. *)

val link_executable :
  ?log:log -> ?output:(string -> unit) -> compiler:compiler -> lib_dirs:string list ->
  string list -> string -> unit
(** [link_executable ~compiler ~lib_dirs args exe] links the object files and linker
    arguments [args], and the math library ([-lm]), into the executable [exe]. *)

val gc_runtime :
  ?log:log -> ?output:(string -> unit) -> compiler:compiler -> runtime_dir:string ->
  build_dir:string -> ?compile_runtime:bool -> unit -> string list
(** The object files of the garbage collector of the runtime: the installed ones, or,
    with [compile_runtime], the ones that [compiler] compiles from their sources, into
    [build_dir]. *)

val build_executable :
  ?log:log -> ?output:(string -> unit) -> compiler:compiler -> runtime_dir:string ->
  build_dir:string -> ?compile_runtime:bool -> ?main:string ->
  string list -> string -> unit
(** [build_executable ~compiler ~runtime_dir ~build_dir link_args name] compiles
    [name ^ ".c"], the C code of a program generated in [build_dir], and links it with
    the garbage collector of the runtime, the object file [main] of a [main] function
    calling the program ([certirocq_run_main.o] of the runtime by default) and
    [link_args], into the executable [name]. With [compile_runtime], the garbage
    collector and the default [main] are compiled from their sources, installed with
    the runtime, by [compiler] (e.g. CompCert, for a program compiled by verified
    compilers only), into [build_dir]. *)

(** {1 Running programs} *)

val run_program : on_stdout:log -> on_stderr:log -> string -> unit
(** [run_program ~on_stdout ~on_stderr exe] runs the executable [exe], passing each
    line it prints to [on_stdout] or [on_stderr]. *)
