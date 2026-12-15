(**********************************************************************)
(* CertiRocq                                                           *)
(* Copyright (c) 2017                                                 *)
(**********************************************************************)

open Pp
open Printer
open Metarocq_template_plugin.Ast_quoter
open AstCommon
open Plugin_utils

module MLCompiler : Certirocq.CompilerInterface with
  type name_env = BasicAst.name Term0.M.t
  = struct
  type name_env = BasicAst.name Term0.M.t
  let compile = Certirocqc_plugin_wrapper.compile
  let printProg prog names (dest : string) (imports : import list) =
    let imports' = List.filter_map (fun i -> match i with
      | FromRelativePath s -> Some ("#include \"" ^ s ^ "\"")
      | FromLibrary (s, _) -> Some ("#include <" ^ s ^ ">")
      | LibraryPath _ -> None
      | Link _ -> None
      | FromAbsolutePath s ->
          failwith "Import with absolute path should have been filled") imports in
    PrintClight.print_dest_names_imports prog (Term0.M.elements names) dest imports'

  let generate_glue = Glue.generate_glue

  (* The second pipeline of the compiled compiler *)
  let compile_wasm = Some Certirocqc_plugin_wrapper.compile_wasm
end

module CCompile = Certirocq.CompileFunctor (MLCompiler)
include CCompile

(* For the certirocq command, which does not link this plugin *)
let () =
  Bootstrapped.register_compiler
    { Bootstrapped.compile_only = (fun ~opaque_access opts gr -> compile_only ~opaque_access opts gr []);
      glue = glue_command;
      build_C = (fun ~opaque_access opts gr -> build_C ~opaque_access opts gr []);
      eval_gr = (fun ~opaque_access opts gr -> eval_gr ~opaque_access opts gr []);
      show_ir;
      compile_wasm }
