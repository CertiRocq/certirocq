type compiler = {
  compile_only : opaque_access:Global.indirect_accessor ->
                 Certirocq.options -> Names.GlobRef.t -> unit;
  glue : opaque_access:Global.indirect_accessor ->
         Certirocq.options -> Names.GlobRef.t list -> unit;
  build_C : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> string;
  eval_gr : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> Constr.t;
  show_ir : opaque_access:Global.indirect_accessor ->
            Certirocq.options -> Names.GlobRef.t -> unit;
  compile_wasm : opaque_access:Global.indirect_accessor ->
                 Certirocq.options -> Names.GlobRef.t -> unit;
}

type scope = Certirocq_registry.scope = Closure | Library | All

type checker = {
  module_globals : Names.ModPath.t -> Names.GlobRef.t list;
  check : opaque_access:Global.indirect_accessor ->
          flags:Config0.checker_flags -> Names.GlobRef.t -> unit;
  check_scope : opaque_access:Global.indirect_accessor ->
                flags:Config0.checker_flags -> scope:scope ->
                Names.ModPath.t -> Names.GlobRef.t list -> unit;
}

let register_compiler (c : compiler) =
  Certirocq_registry.register_compiler "bootstrapped"
    (Certirocq_registry.make_compiler
       ~options:(fun args name -> Certirocq.make_options (Certirocq_options.args_of_named args) [] name)
       ~c_file:(fun (o : Certirocq.options) ->
           Filename.concat o.Certirocq_options.build_dir
             (o.Certirocq_options.filename ^ o.Certirocq_options.ext ^ ".c"))
       ~get_name:Certirocq.get_name
       ~compile_only:c.compile_only ~glue:c.glue ~build_C:c.build_C ~eval_gr:c.eval_gr
       ~show_ir:c.show_ir ~compile_wasm:c.compile_wasm)

let register_checker (c : checker) =
  let flags { Certirocq_registry.check_univs; prop_sub_type; indices_matter; with_eta } =
    { Config0.check_univs; prop_sub_type; indices_matter; lets_in_constructor_types = true;
      with_eta } in
  Certirocq_registry.register_checker
    { Certirocq_registry.module_globals = c.module_globals;
      check_scope = (fun ~opaque_access ~flags:f ~scope mp globals ->
          c.check_scope ~opaque_access ~flags:(flags f) ~scope mp globals) }
