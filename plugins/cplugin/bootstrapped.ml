type compiler = {
  compile_only : opaque_access:Global.indirect_accessor ->
                 Certirocq.options -> Names.GlobRef.t -> unit;
  glue : opaque_access:Global.indirect_accessor ->
         Certirocq.options -> Names.GlobRef.t list -> unit;
  build_C : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> string;
  eval_gr : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> Constr.t;
}

type scope = Closure | Library | All

type checker = {
  module_globals : Names.ModPath.t -> Names.GlobRef.t list;
  check : opaque_access:Global.indirect_accessor ->
          flags:Config0.checker_flags -> Names.GlobRef.t -> unit;
  check_scope : opaque_access:Global.indirect_accessor ->
                flags:Config0.checker_flags -> scope:scope ->
                Names.ModPath.t -> Names.GlobRef.t list -> unit;
}

let the_compiler = ref None
let the_checker = ref None

let register_compiler c = the_compiler := Some c
let register_checker c = the_checker := Some c

let not_loaded what plugin =
  CErrors.anomaly Pp.(str "The plugin of the bootstrapped " ++ str what ++ str " (" ++
                      str plugin ++ str ") is not loaded.")

let compiler () =
  match !the_compiler with
  | Some c -> c
  | None -> not_loaded "compiler" "rocq-certirocqc.plugin"

let checker () =
  match !the_checker with
  | Some c -> c
  | None -> not_loaded "checker" "rocq-certirocqchk.plugin"
