(**********************************************************************)
(* CertiRocq                                                           *)
(* Copyright (c) 2017                                                 *)
(**********************************************************************)

open Printer
open Metarocq_template_plugin.Ast_quoter
open AstCommon
open Plugin_utils
open Caml_nat
open Certirocq_options

type command_args = Certirocq_options.command_args
type prim = Certirocq_options.prim
type inductive_mapping = Certirocq_options.inductive_mapping
type inductives_mapping = Certirocq_options.inductives_mapping
type extract_inductive = Certirocq_options.extract_inductive
type extract_inductives = Certirocq_options.extract_inductives
type options = Certirocq_options.options

let get_stringopt_option key =
  let open Goptions in
  match get_option_value key with
  | Some get -> fun () ->
      begin match get () with
      | StringOptValue b -> b
      | _ -> assert false
      end
  | None ->
    (declare_stringopt_option_and_ref ~key ~value:None ()).get

let get_build_dir_opt =
  get_stringopt_option ["CertiRocq"; "Build"; "Directory"]

let get_ocamlfind =
  get_stringopt_option ["CertiRocq"; "ocamlfind"]

let get_c_compiler =
  get_stringopt_option ["CertiRocq"; "CC"]

(* Taken from Coq's increment_subscript, but works on strings rather than idents *)
let increment_subscript id =
  let len = String.length id in
  let rec add carrypos =
    let c = id.[carrypos] in
    if Util.is_digit c then
      if Int.equal (Char.code c) (Char.code '9') then begin
        assert (carrypos>0);
        add (carrypos-1)
      end
      else begin
        let newid = Stdlib.Bytes.of_string id in
        Stdlib.Bytes.fill newid (carrypos+1) (len-1-carrypos) '0';
        Stdlib.Bytes.set newid carrypos (Char.chr (Char.code c + 1));
        newid
      end
    else begin
      let newid = Stdlib.Bytes.of_string (id^"0") in
      if carrypos < len-1 then begin
        Stdlib.Bytes.fill newid (carrypos+1) (len-1-carrypos) '0';
        Stdlib.Bytes.set newid (carrypos+1) '1'
      end;
      newid
    end
  in String.of_bytes (add (len-1))

let debug_reify = CDebug.create ~name:"certirocq-reify" ()

external get_unboxed_ordinal : Obj.t -> int = "get_unboxed_ordinal" [@@noalloc]

external get_boxed_ordinal : Obj.t -> (int [@untagged]) = "get_boxed_ordinal" "get_boxed_ordinal" [@@noalloc]

(** Various Utils *)

let pr_string s = Pp.str (Caml_bytestring.caml_string_of_bytestring s)

(* remove duplicates but preserve order, keep the leftmost element *)
let nub (xs : 'a list) : 'a list =
  List.fold_right (fun x xs -> if List.mem x xs then xs else x :: xs) xs []

let debug_msg (flag : bool) (s : string) =
  if flag then
    Feedback.msg_debug (Pp.str s)
  else ()

(* Separate registration of primitive extraction. The registrations of CertiRocq Register
   Remapped, marked [true], are of C functions that take or return the values of remapped
   inductive types (CertiRocq Extract Inductive To Constants): they are used only with the
   remappings, that is with --allow-unverified-remappings (#295). *)

let global_registers =
  Summary.ref (([], []) : (bool * prim) list * (bool * import) list)
    ~name:"CertiRocq Registration"

let global_registers_name = "certirocq-registration"

(* The includes are kept once: a library can be imported several times, e.g. by itself and
   by one that exports it, and its C files must be linked once *)
let cache_registers (prims, imports) =
  let (prims', imports') = !global_registers in
  global_registers := (prims @ prims', nub (imports @ imports'))
let global_registers_input =
  let open Libobject in
  declare_object
    (global_object_nodischarge global_registers_name
    ~cache:(fun r -> cache_registers r)
    ~subst:None) (*(fun (msub, r) -> r)) *)

let register ?(remapped = false) (prims : prim list) (imports : import list) : unit =
  let curlib = Sys.getcwd () in
  let newr = (List.map (fun p -> (remapped, p)) prims, List.map (fun i ->
    match i with
    | FromAbsolutePath s -> (remapped, FromRelativePath (Filename.concat curlib s))
    | _ -> (remapped, i)) imports) in
  (* Feedback.msg_debug Pp.(str"Prims: " ++ prlist_with_sep spc (fun ((x, y), wt) -> str (string_of_bytestring y)) (fst newr)); *)
  (* the new registrations come first, overriding the previous ones *)
  warn_overridden ~what:"Register" ~registered:(List.map snd (fst !global_registers)) prims;
  Lib.add_leaf (global_registers_input newr)

(* The registrations in use: those of CertiRocq Register Remapped only with the remappings.
   The includes are kept once, as an include can be registered with and without Remapped. *)
let registrations_in_use (opts : options) l =
  List.filter_map (fun (remapped, x) ->
    if remapped && not opts.unverified_remappings then None else Some x) l
let get_global_prims (opts : options) = registrations_in_use opts (fst !global_registers)
let get_global_includes (opts : options) = nub (registrations_in_use opts (snd !global_registers))

(* The constants implemented in C and their headers, registered with the plugin: none
   for the verified pipeline (nor unboxed constructors, see [global_unboxed]) *)
let global_prims (opts : options) = if opts.verified then [] else get_global_prims opts
let global_includes (opts : options) = if opts.verified then [] else get_global_includes opts

(* Extract Inductive *)

let global_inductive_registers =
  Summary.ref ([] : inductives_mapping) ~name:"CertiRocq Extract Inductive Registration"

let global_inductive_registers_name = "certirocq-extract-inductive-registration"

let cache_inductive_registers inds =
  let inds' = !global_inductive_registers in
  global_inductive_registers := inds @ inds'

let global_inductive_registers_input =
  let open Libobject in
  declare_object
    (global_object_nodischarge global_inductive_registers_name
    ~cache:(fun r -> cache_inductive_registers r)
    ~subst:None)

let register_inductives (inds : inductives_mapping) : unit =
  Lib.add_leaf (global_inductive_registers_input inds)

let get_global_inductives_mapping () = !global_inductive_registers

(* Unbox Constructors: the names of each inductive and constructor *)

let global_unboxed_registers =
  Summary.ref ([] : (string * string) list) ~name:"CertiRocq Unboxed Constructors Registration"

let global_unboxed_registers_input =
  let open Libobject in
  declare_object
    (global_object_nodischarge "certirocq-unboxed-constructors-registration"
    ~cache:(fun cs -> global_unboxed_registers := cs @ !global_unboxed_registers)
    ~subst:None)

let register_unboxed (cs : (string * string) list) : unit =
  Lib.add_leaf (global_unboxed_registers_input cs)

let get_global_unboxed () = !global_unboxed_registers

(* The registered unboxed constructors: none for the verified pipeline *)
let global_unboxed (opts : options) = if opts.verified then [] else get_global_unboxed ()

(* Extract Inline *)

let global_inlining_registers =
  Summary.ref ~name:"CertiRocq Extraction Inlining Registration" Kernames.KernameSet.empty

let global_inlining_registers_name = "certirocq-inlining-registration"

let cache_inlining_registers csts =
  let csts' = !global_inlining_registers in
  global_inlining_registers := Kernames.KernameSet.union csts csts'

let global_inlining_registers_input =
  let open Libobject in
  declare_object
    (global_object_nodischarge global_inlining_registers_name
    ~cache:(fun r -> cache_inlining_registers r)
    ~subst:None)

let register_inlines (csts : Kernames.kername list) : unit =
  Lib.add_leaf (global_inlining_registers_input (Obj.magic (Metarocq_template_plugin.Kernames.KernameSetProp.of_list (Obj.magic csts))))

let get_global_inlinings_mapping () = !global_inlining_registers

(* Extract Inductive to Constants *)

let global_inductive_constant_registers =
  Summary.ref ([] : extract_inductives) ~name:"CertiRocq Inductive to Constants Registration"

let global_inductive_constant_registers_name = "certirocq-inductive-constants-registration"

(* The target types and readback functions of the remapped inductive types, and the C
   files that define the readback functions *)
let global_remap_targets =
  Summary.ref ([] : Certirocq_remap.remap_target list) ~name:"CertiRocq Remapping Targets"

let global_readback_includes =
  Summary.ref ([] : import list) ~name:"CertiRocq Readback Includes"

let cache_inductive_constant_registers (inds, targets, imports) =
  let inds' = !global_inductive_constant_registers in
  global_inductive_constant_registers := inds @ inds';
  global_remap_targets := targets @ !global_remap_targets;
  global_readback_includes := nub (imports @ !global_readback_includes)

let global_inductive_constant_registers_input =
  let open Libobject in
  declare_object
    (global_object_nodischarge global_inductive_constant_registers_name
    ~cache:(fun r -> cache_inductive_constant_registers r)
    ~subst:None)

let register_constant_inductives (extr : extract_inductives)
    (targets : Certirocq_remap.remap_target list) (imports : import list) : unit =
  let curlib = Sys.getcwd () in
  let imports = List.map (function
    | FromAbsolutePath s -> FromRelativePath (Filename.concat curlib s)
    | i -> i) imports in
  Lib.add_leaf (global_inductive_constant_registers_input (extr, targets, imports))

let get_global_inductives_constant_mapping () = !global_inductive_constant_registers
let get_global_remap_targets () = !global_remap_targets
let get_global_readback_includes () = !global_readback_includes

(* Support for dynamically-linked certirocq-compiled programs: the function that runs the
   program, and the readback functions linked with it, by their C names *)
type readback_function = Obj.t -> int
type certirocq_run_function = (unit -> Obj.t) * (string * readback_function) list

let certirocq_run_functions =
  Summary.ref ~local:true ~name:"CertiRocq Run Functions Table"
    (CString.Map.empty : certirocq_run_function CString.Map.t)

let certirocq_run_functions_name = "certirocq-run-functions-registration"

let all_run_functions = ref CString.Set.empty

let cache_certirocq_run_function (s, s', fn) =
  let fns = !certirocq_run_functions in
  all_run_functions := CString.Set.add s (CString.Set.add s' !all_run_functions);
  certirocq_run_functions := CString.Map.add s fn fns

let certirocq_run_function_input =
  let open Libobject in
  declare_object
    (local_object_nodischarge certirocq_run_functions_name
    ~cache:(fun r -> cache_certirocq_run_function r))

let register_certirocq_run s s' fn readbacks =
  (* Feedback.msg_debug Pp.(str"Registering function " ++ str s ++ str " in certirocq_run"); *)
  Lib.add_leaf (certirocq_run_function_input (s, s', (fn, readbacks)))

let exists_certirocq_run s =
  (* Feedback.msg_debug Pp.(str"Looking up " ++ str s ++ str " in certirocq_run_functions"); *)
  let res = CString.Map.find_opt s !certirocq_run_functions in
  (* if Option.is_empty res then Feedback.msg_debug Pp.(str"Not found"); *)
  res

let run_certirocq_run s =
  try CString.Map.find s !certirocq_run_functions
  with Not_found -> CErrors.user_err Pp.(str"Could not find certirocq run function associated to " ++ str s)

(** Coq FFI: message channels and raising user errors. *)

let rocq_msg_info s =
  let s = Caml_bytestring.caml_string_of_bytestring s in
  Feedback.msg_info (Pp.str s)

let _ = Callback.register "rocq_msg_info" rocq_msg_info

let rocq_msg_debug s =
  Feedback.msg_debug Pp.(str (Caml_bytestring.caml_string_of_bytestring s))

let _ = Callback.register "rocq_msg_debug" rocq_msg_debug

let rocq_msg_notice s =
  Feedback.msg_notice Pp.(str (Caml_bytestring.caml_string_of_bytestring s))

let _ = Callback.register "rocq_msg_notice" rocq_msg_notice

let rocq_user_error s =
  CErrors.user_err Pp.(str (Caml_bytestring.caml_string_of_bytestring s))

let _ = Callback.register "rocq_user_error" rocq_user_error

(** Compilation Command Arguments *)

let default_options () : options =
  Certirocq_options.default_options
    ~build_dir:(get_build_dir_opt ())
    ~inductives_mapping:(get_global_inductives_mapping ())
    ~extracted_inductives:(get_global_inductives_constant_mapping ())
    ()

let make_options (l : command_args list) (pr : prim list) (fname : string) : options =
  let opts = Certirocq_options.make_options
    ~build_dir:(get_build_dir_opt ())
    ~inductives_mapping:(get_global_inductives_mapping ())
    ~extracted_inductives:(get_global_inductives_constant_mapping ())
    l pr fname in
  (* the constants of the command override the registered ones that the options use *)
  warn_overridden ~what:"Extract Constants" ~registered:(get_global_prims opts) pr;
  opts

(* The only unsafe pass of CertiRocq's erasure is the extraction of inductive types to
   constants (--allow-unverified-remappings): it is not verified that the constants behave
   as the constructors and eliminators of the inductive type. The post-pipeline
   ([certirocq_post_metarocq_pipeline]) always runs the unboxing and the beta-reductions,
   which are verified, and ignores these two flags. *)
let unsafe_passes inductives_extraction =
  let open Erasure0 in
  { unboxing = false;
    betared = false;
    inductives_extraction }

let quote_inductives_mapping l =
  List.map (fun (hd, (na, cstrs)) -> (hd, (bytestring_of_string na, List.map (fun i -> nat_of_caml_int i) cstrs))) l

let quote_prims l =
  let open Pipeline_utils in
  List.map (fun ((x, y), (ar, mask), b) -> { prim_name = x; prim_target = y;
                                     prim_arity = nat_of_caml_int ar;
                                     prim_alloc = b; prim_mask = mask }) l

(* The descriptions of the literals of the remapped inductive types (CertiRocq Extract
   Inductive To Constants) *)
let quote_remap_literals () : ERemapLiterals.literal_remapping =
  List.filter_map (fun t ->
    Option.map (fun lits ->
      let ind = match Metarocq_template_plugin.Ast_quoter.quote_global_reference
                        (Names.GlobRef.IndRef t.Certirocq_remap.remap_ind) with
        | Metarocq_template_plugin.Kernames.IndRef i -> (Obj.magic i : Kernames.inductive)
        | _ -> assert false
      in
      (ind, lits)) t.Certirocq_remap.remap_literals)
    (get_global_remap_targets ())

(* The λ□ optimisations: the inlining of the recursors and MetaRocq's (CertiRocq always
   implements boxes and lazy/force itself), and the literals of the remapped types *)
let quote_lbox_optimizations (o : Certirocq_options.lbox_optimizations)
  : Recursor_inlining.coq_LboxOptimizations =
  { Recursor_inlining.inline_recursors = o.Certirocq_options.inline_recursors;
    Recursor_inlining.remap_literals = quote_remap_literals ();
    Recursor_inlining.metarocq_optimizations =
      { Optimizations.specialize_instances = o.Certirocq_options.specialize_instances;
        Optimizations.common_subexpressions = o.Certirocq_options.common_subexpressions;
        Optimizations.lambdabox_simplifications =
          { ELboxOpts.lbox_fix_eta = o.Certirocq_options.lbox_fix_eta;
            ELboxOpts.lbox_case_fun = o.Certirocq_options.lbox_case_fun;
            ELboxOpts.lbox_case_id = o.Certirocq_options.lbox_case_id;
            ELboxOpts.lbox_let_fun = o.Certirocq_options.lbox_let_fun;
            ELboxOpts.lbox_iota = o.Certirocq_options.lbox_iota };
        Optimizations.lift_constants = o.Certirocq_options.lift_constants;
        Optimizations.implement_boxes = false;
        Optimizations.implement_lazy_force = false } }

(* The λANF settings that --anf-opt turns on or off, in order *)
let quote_anf_flag : Certirocq_options.anf_flag -> Pipeline_utils.coq_AnfFlag = function
  | Certirocq_options.Anf_lambda_lift -> Pipeline_utils.AnfLambdaLift
  | Certirocq_options.Anf_inline_wrappers -> Pipeline_utils.AnfInlWrappers
  | Certirocq_options.Anf_inline_known -> Pipeline_utils.AnfInlKnown
  | Certirocq_options.Anf_inline_before -> Pipeline_utils.AnfInlineBefore
  | Certirocq_options.Anf_inline_after -> Pipeline_utils.AnfInlineAfter
  | Certirocq_options.Anf_dpe -> Pipeline_utils.AnfDpe
  | Certirocq_options.Anf_unthunk -> Pipeline_utils.AnfUnthunk
  | Certirocq_options.Anf_literals -> Pipeline_utils.AnfLiterals
  | Certirocq_options.Anf_case -> Pipeline_utils.AnfCase
  | Certirocq_options.Anf_eta -> Pipeline_utils.AnfEta
  | Certirocq_options.Anf_spec -> Pipeline_utils.AnfSpec
  | Certirocq_options.Anf_apply -> Pipeline_utils.AnfApply

(* [~unboxing:false] ignores the [CertiRocq Unbox Constructors] registrations *)
let make_pipeline_options ?(unboxing = true) (opts : options) =
  (* Typed erasure keeps all the arguments of the constants implemented in C, as untyped
     erasure does, so that their wrappers take them whatever the erasure: the arguments that
     the C functions do not take are dropped by the wrappers (see [Pipeline_utils.primitive]) *)
  let prims = List.map (fun ((kn, _), _, _) -> kn) (opts.prims @ global_prims opts) in
  let dearging_config =
    { Erasure0.default_dearging_config with
      ETransform.overridden_masks = (fun kn ->
        if List.exists (Kernames.Kername.eqb kn) prims then Some [] else None) } in
  let erasure_config =
      Erasure0.({
        enable_typed_erasure = opts.typed_erasure;
        enable_unsafe = unsafe_passes opts.unverified_remappings;
        inlining = not (opts.no_inlining);
        dearging_config = dearging_config;
        inlined_constants = get_global_inlinings_mapping ();
        extracted_inductives = Obj.magic opts.extracted_inductives; (* kername and list representation are the same *)
        })
  in
  let cps    = opts.cps in
  let args = nat_of_caml_int opts.args in
  let olevel = nat_of_caml_int opts.olevel in
  let timing = opts.time in
  let timing_anf = opts.time_anf in
  let debug  = opts.debug in
  let anf_variant = nat_of_caml_int opts.anf_variant in
  let toplevel_name = bytestring_of_string opts.toplevel_name in
  (* the constants of the command first: they override the registered ones (#299), as
     [find_prim] takes the first one *)
  let prims = opts.prims @ global_prims opts in
  let prims = quote_prims prims in
  let inductives_mapping = quote_inductives_mapping opts.inductives_mapping in
  (* Feedback.msg_debug Pp.(str"Prims: " ++ prlist_with_sep spc (fun ((x, y), wt) -> str (string_of_bytestring y)) prims); *)
  let unboxed =
    if not unboxing then [] else
    List.map (fun (i, c) -> (bytestring_of_string i, bytestring_of_string c)) (global_unboxed opts) in
  let lbox_opts = quote_lbox_optimizations opts.lbox_opts in
  let anf_overrides = List.map (fun (f, b) -> (quote_anf_flag f, b)) opts.anf_opts in
  Pipeline.make_opts erasure_config lbox_opts inductives_mapping cps args anf_variant olevel timing timing_anf debug toplevel_name prims unboxed anf_overrides

(** Main Compilation Functions *)

(* Get fully qualified name of a constant *)
let get_name (gr : Names.GlobRef.t) : string =
  match gr with
  | Names.GlobRef.ConstRef c -> Names.KerName.to_string (Names.Constant.canonical c)
  | _ -> CErrors.user_err Pp.(Printer.pr_global gr ++ str " is not a constant definition")


(* Quote Coq term *)
let quote_term ~opaque_access opts env sigma c =
  Plugin_utils.check_closed env sigma c;
  let debug = opts.debug in
  let bypass = opts.bypass_qed in
  debug_msg debug "Quoting";
  (* With the remapping of inductives, the constants that it introduces come first (see
     [Plugin_utils.bind_remapping_constants]) *)
  let sigma, c =
    if opts.unverified_remappings then
      let exclude = List.map (fun ((kn, _), _, _) -> kn) (opts.prims @ get_global_prims opts) in
      bind_remapping_constants env sigma ~exclude opts.extracted_inductives c
    else sigma, c
  in
  let time = Unix.gettimeofday() in
  let term = Plugin_utils.with_quote_sharing opts.quote_sharing (fun () ->
    Metarocq_template_plugin.Ast_quoter.quote_term_rec ~bypass ~opaque_access env sigma (EConstr.to_constr sigma c)) in
  let time = (Unix.gettimeofday() -. time) in
  debug_msg debug (Printf.sprintf "Finished quoting in %f s.. compiling to L7." time);
  (* constants implemented in C lose their bodies *)
  let prims = quote_prims (opts.prims @ get_global_prims opts) in
  Obj.magic (Pipeline_utils.strip_prim_bodies prims (Obj.magic term))

let quote ~opaque_access opts gr =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, c = Evd.fresh_global env sigma gr in
  Plugin_utils.check_closed ~gr env sigma c;
  quote_term ~opaque_access opts env sigma c

(* Compile Quoted term with CertiRocq *)

module type CompilerInterface = sig
  type name_env
  val compile : Pipeline_utils.coq_Options -> Ast0.Env.program -> ((name_env * Clight.program) * Clight.program) CompM.error * Bytestring.String.t
  val printProg : Clight.program -> name_env -> string -> import list -> unit

  val generate_glue : Pipeline_utils.coq_Options -> Ast0.Env.global_declarations ->
    (((name_env * Clight.program) * Clight.program) * Bytestring.String.t list) CompM.error

  (** The pipeline to WebAssembly, if the compiler has one: the module, in the binary
      format *)
  val compile_wasm :
    (Pipeline_utils.coq_Options -> Ast0.Env.program ->
     Bytestring.String.t CompM.error * Bytestring.String.t) option

end

module MLCompiler : CompilerInterface with
  type name_env = BasicAst.name Term0.M.t
  = struct
  type name_env = BasicAst.name Term0.M.t
  let compile = Pipeline.compile
  let compile_wasm = Some Pipeline.compile_Wasm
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
end


module CompileFunctor (CI : CompilerInterface) = struct

  let make_fname opts str =
    Filename.concat opts.build_dir str

  (* A file that a command writes: it does not overwrite existing files, unless they are
     in a build directory that was given (see [Certirocq_options.output_file]) *)
  let output_fname opts str = output_file opts (make_fname opts str)

  (* A file of the program, named after [opts.filename]: as given, if --output gave it *)
  let program_fname opts str = output_file ~named:true opts (make_fname opts str)

  (* For the toolchain, which writes the files that it builds *)
  let output opts path = ignore (output_file opts path)

  (* The C toolchain (Certirocq_toolchain), its failures being user errors *)
  let toolchain_log debug s = debug_msg debug s

  let toolchain ?loc f =
    try f () with Certirocq_toolchain.Failed msg -> CErrors.user_err ?loc Pp.(str msg)

  let execute ?loc cmd =
    toolchain ?loc (fun () ->
      Certirocq_toolchain.execute_exn ~log:(fun s -> debug Pp.(fun () -> str s)) cmd)

  let compile opts term imports =
    let debug = opts.debug in
    let options = make_pipeline_options opts in
    let runtime_imports = [FromLibrary ("certirocq_gc.h", None)] in
    let curlib = Sys.getcwd () in
    let imports = List.map (fun i ->
      match i with
      | FromAbsolutePath s -> FromRelativePath (Filename.concat curlib s)
      | _ -> i) imports in
    if opts.verified && imports <> [] then
      CErrors.user_err Pp.(str "Option --verified: including C files is not verified.");
    let imports = runtime_imports @ global_includes opts @ imports in
    let p = CI.compile options term in
    match p with
    | (CompM.Ret ((nenv, header), prg), dbg) ->
      debug_msg debug "Finished compiling, printing to file.";
      let time = Unix.gettimeofday() in
      let fname = opts.filename in
      let suff = opts.ext in
      let cstr = fname ^ suff ^ ".c" in
      let hstr = fname ^ suff ^ ".h" in
      let cstr' = program_fname opts cstr in
      let hstr' = program_fname opts hstr in
      CI.printProg prg nenv cstr' (imports @ [FromRelativePath hstr]);
      CI.printProg header nenv hstr' (runtime_imports);

      (* let cstr = Metarocq_template_plugin.Tm_util.string_to_list (Names.KerName.to_string (Names.Constant.canonical const) ^ suff ^ ".c") in
      * let hstr = Metarocq_template_plugin.Tm_util.string_to_list (Names.KerName.to_string (Names.Constant.canonical const) ^ suff ^ ".h") in
      * Pipeline.printProg (nenv,prg) cstr;
      * Pipeline.printProg (nenv,header) hstr; *)
      let time = (Unix.gettimeofday() -. time) in
      debug_msg debug (Printf.sprintf "Printed to file %s in %f s.." cstr' time);
      debug_msg debug "Pipeline debug:";
      debug_msg debug (string_of_bytestring dbg)
    | (CompM.Err s, dbg) ->
      debug_msg debug "Pipeline debug:";
      debug_msg debug (string_of_bytestring dbg);
      CErrors.user_err Pp.(str "Could not compile: " ++ (pr_string s) ++ str "\n")


  (* Generate glue code for the compiled program *)
  let generate_glue (standalone : bool) opts globs =
    if standalone && opts.filename = "" then
      CErrors.user_err Pp.(str "You need to provide an output name with the --output option.")
    else
    let debug = opts.debug in
    let options = make_pipeline_options opts in
    let runtime_imports =
      [ FromLibrary ("gc_stack.h", None); FromLibrary ("stdio.h", None) ] in
    let time = Unix.gettimeofday() in
    (match CI.generate_glue options globs with
    | CompM.Ret (((nenv, header), prg), logs) ->
      let time = (Unix.gettimeofday() -. time) in
      debug_msg debug (Printf.sprintf "Generated glue code in %f s.." time);
      (match logs with [] -> () | _ ->
        debug_msg debug (Printf.sprintf "Logs:\n%s" (String.concat "\n" (List.map string_of_bytestring logs))));
      let time = Unix.gettimeofday() in
      let suff = opts.ext in
      let fname = opts.filename in
      let cstr = if standalone then fname ^ ".c" else "glue." ^ fname ^ suff ^ ".c" in
      let hstr = if standalone then fname ^ ".h" else "glue." ^ fname ^ suff ^ ".h" in
      let cstr' = program_fname opts cstr in
      let hstr' = program_fname opts hstr in
      CI.printProg prg nenv cstr' (runtime_imports @ [FromRelativePath hstr]);
      CI.printProg header nenv hstr' runtime_imports;

      let time = (Unix.gettimeofday() -. time) in
      debug_msg debug (Printf.sprintf "Printed glue code to file %s in %f s.." cstr time)
    | CompM.Err s ->
      CErrors.user_err Pp.(str "Could not generate glue code: " ++ pr_string s))

  let compile_only ~opaque_access (opts : options) (gr : Names.GlobRef.t) (imports : import list) : unit =
    let term = quote ~opaque_access opts gr in
    compile opts (Obj.magic term) imports

  let generate_glue_only ~opaque_access opts gr =
    let term = quote ~opaque_access opts gr in
    generate_glue true opts (Ast0.Env.declarations (fst (Obj.magic term)))

  let compiler_executable debug =
    toolchain (fun () ->
      Certirocq_toolchain.c_compiler ~log:(toolchain_log debug) (get_c_compiler ()))

  let ocamlfind_executable debug =
    toolchain (fun () ->
      Certirocq_toolchain.ocamlfind ~log:(toolchain_log debug) (get_ocamlfind ()))

  let run_program debug prog =
    Certirocq_toolchain.run_program
      ~on_stdout:(fun s -> Feedback.msg_notice Pp.(str prog ++ str": " ++ str s))
      ~on_stderr:(fun s -> Feedback.msg_warning Pp.(str prog ++ str": " ++ str s))
      prog;
    debug_msg debug "Program terminated"

  (* The runtime is installed next to the CertiRocq.Plugin library, which need not be in
     Rocq's own user-contrib (e.g. with Nix, where each package has its own prefix). *)
  let runtime_dir () =
    let plugin_dir = Libnames.dirpath_of_string "CertiRocq.Plugin" in
    let in_load_path =
      List.map Loadpath.physical (Loadpath.find_with_logical_path plugin_dir)
    in
    match Certirocq_toolchain.find_runtime_dir in_load_path with
    | Some dir -> dir
    | None ->
      let open Boot in
      let env = Env.init_with ~coqlib:None in
      Path.(to_string (relative (relative (relative (Env.user_contrib env) "CertiRocq") "Plugin") "runtime"))

  let make_rt_file na =
    Certirocq_toolchain.runtime_file (runtime_dir ()) na

  (* The arguments of the C linker for the imports of a program *)
  let link_args imports =
    let oname s =
      assert (CString.is_suffix ".h" s);
      String.sub s 0 (String.length s - 2) ^ ".o"
    in
    List.concat (List.map (fun i ->
      match i with
      | FromAbsolutePath s -> [oname s]
      | FromRelativePath s -> [oname s]
      | LibraryPath s -> ["-L"; s]
      | Link s -> Certirocq_toolchain.library_args s
      | FromLibrary (s, _) -> [make_rt_file (oname s)]) imports)

  (* The verified pipeline is composed with CompCert, which also compiles the
     runtime *)
  let check_verified_compiler opts compiler =
    if opts.verified && compiler.Certirocq_toolchain.kind <> Certirocq_toolchain.CompCert then
      CErrors.user_err Pp.(str "Option --verified: the C compiler must be CompCert \
        (Set CertiRocq CC \"ccomp\"), not " ++ str compiler.Certirocq_toolchain.path ++ str ".")

  (* Compiles [gr] to C, and the C code to an executable linked with the runtime,
     whose path it returns *)
  let build_C ~opaque_access opts gr imports =
    (* the executable and its object file, checked before anything is written *)
    let name = program_fname opts (opts.filename ^ opts.ext) in
    let _ : string = program_fname opts (opts.filename ^ opts.ext ^ ".o") in
    let () = compile_only ~opaque_access opts gr imports in
    let imports = global_includes opts @ imports in
    let debug = opts.debug in
    let compiler = compiler_executable debug in
    check_verified_compiler opts compiler;
    let runtime_dir = runtime_dir () in
    toolchain (fun () ->
      Certirocq_toolchain.build_executable ~log:(toolchain_log debug) ~output:(output opts)
        ~compiler ~runtime_dir ~build_dir:opts.build_dir ~compile_runtime:opts.verified
        (link_args imports) name);
    name

  let compile_C ~opaque_access opts gr imports =
    let name = build_C ~opaque_access opts gr imports in
    debug_msg opts.debug (Printf.sprintf "Compilation ran fine, running %s" name);
    run_program opts.debug name

  type reifyable_type =
  | IsInductive of Names.inductive * UVars.Instance.t * Constr.t list
  | IsPrimitive of Names.Constant.t * UVars.Instance.t * Constr.t list

  let type_of_reifyable_type = function
    | IsInductive (hd, u, args) -> Term.applistc (Constr.mkIndU ((hd, u))) args
    | IsPrimitive (c, u, args) -> Term.applistc (Constr.mkConstU ((c, u))) args

  let pr_reifyable_type env sigma ty =
    Printer.pr_constr_env env sigma (type_of_reifyable_type ty)

  (* The constructors with arguments, let binders aside, are blocks, the others integers:
     the [n]th constructor of either kind, in the run-time order [order] *)
  let find_nth ~boxed cstrs order n =
    let is_boxed i = Context.Rel.nhyps cstrs.(i).Inductiveops.cs_args > 0 in
    List.nth_opt (List.filter (fun i -> is_boxed i = boxed) order) n

  let check_reifyable env sigma ty =
    let s = Retyping.get_sort_of env sigma ty in
    if EConstr.ESorts.is_prop sigma s || EConstr.ESorts.is_sprop sigma s then
      CErrors.user_err Pp.(str "Cannot reify proofs, which the compilation erases: " ++
        Printer.pr_econstr_env env sigma (Reductionops.nf_beta env sigma ty));
    (* We might have bound universes though. It's fine! *)
    try let (hd, u), args = Inductiveops.find_inductive env sigma ty in
      IsInductive (hd, EConstr.EInstance.kind sigma u, List.map (EConstr.to_constr sigma) args)
    with Not_found ->
      let hnf = Reductionops.whd_all env sigma ty in
      let hd, args = EConstr.decompose_app sigma hnf in
      match EConstr.kind sigma hd with
      | Constr.Const (c, u) when Environ.is_primitive_type env c ->
        IsPrimitive (c, EConstr.EInstance.kind sigma u, CArray.map_to_list EConstr.Unsafe.to_constr args)
      | _ -> CErrors.user_err
        Pp.(str"Cannot reify values of non-inductive or non-primitive type: " ++
          Printer.pr_econstr_env env sigma ty)

  let ill_formed env sigma ty =
    match ty with
    | IsInductive _ ->
      CErrors.anomaly ~label:"certirocq-reify-ill-formed"
      Pp.(str "Ill-formed inductive value representation in CertiRocq's reification for type " ++
        pr_reifyable_type env sigma ty)
    | IsPrimitive _ ->
      CErrors.anomaly ~label:"certirocq-reify-ill-formed"
      Pp.(str "Ill-formed primitive value representation in CertiRocq's reification for type " ++
        pr_reifyable_type env sigma ty)

  (* let ocaml_get_boxed_ordinal v =
    (* tag is the header of the object *)
    let tag = Array.unsafe_get (Obj.magic v : Obj.t array) (-1) in
    (* We turn it into an ocaml int usable for arithmetic operations *)
    let tag_int = (Stdlib.Int.shift_left (Obj.magic (Obj.repr tag)) 1) + 1 in
    Feedback.msg_debug (Pp.str (Printf.sprintf "Ocaml tag: %i" (Obj.tag tag)));
    Feedback.msg_debug (Pp.str (Printf.sprintf "Ocaml get_boxed_ordinal int: %u" tag_int));
    Feedback.msg_debug (Pp.str (Printf.sprintf "Ocaml get_boxed_ordinal ordinal: %u" (tag_int land 255)));
    tag_int land 255 *)


  let time ~(msg:Pp.t) f =
    let start = Unix.gettimeofday() in
    let res = f () in
    let time = Unix.gettimeofday () -. start in
    Feedback.msg_notice Pp.(msg ++ str (Printf.sprintf " executed in %f sec" time));
    res

  (* The indices of the [n] constructors of [hd] in their run-time order: the one of
     [CertiRocq Extract Inductives], or that of the declaration *)
  let constructor_order hd m n =
    match List.find_opt (fun (ind, _) -> Kernames.eq_inductive_def ind hd) m with
    | Some (_, (_, tags)) -> tags
    | None -> List.init n Fun.id

  (* The value [v] of the inductive type [hd] remapped to constants, read back at type [ty]
     by the readback function of [hd], among the functions [readbacks] linked with the
     program *)
  let read_remapped readbacks env sigma hd ty v =
    let name = List.find_map (fun t ->
        if Names.Ind.CanOrd.equal t.Certirocq_remap.remap_ind hd then t.Certirocq_remap.remap_readback
        else None) (get_global_remap_targets ()) in
    match name with
    | None ->
      CErrors.user_err Pp.(str "Cannot reify values of " ++ Printer.pr_inductive env hd ++
        str ", remapped by CertiRocq Extract Inductive To Constants without a readback \
          function: give one as T [ constructors | eliminator | \"f\" ].")
    | Some name ->
      match List.assoc_opt name readbacks with
      | Some f -> Certirocq_remap.read_with env sigma ~name f v ty
      | None ->
        CErrors.anomaly Pp.(str "The readback function " ++ str name ++ str " of " ++
          Printer.pr_inductive env hd ++ str " is not linked with the program.")

  (* The default value and the elements of the array [v], as the run-time system represents
     it (see runtime/prim_array.h): a literal, the block [default; v_0; ...] of tag 0, or a
     reference (tag 1) to a store (tag 2), the same block, or to a diff node (tag 3)
     [i; v; next], the array [next] with [v] at index [i]. Tags are read with
     get_boxed_ordinal: on OCaml 4, Obj.tag answers out_of_heap_tag for these blocks,
     which are not in the OCaml heap *)
  let array_contents v =
    let fields b = Array.init (Obj.size b) (Obj.field b) in
    if get_boxed_ordinal v = 0 then fields v
    else
      (* The diff nodes on the way to the store, the nearest last, applied to a copy of it *)
      let rec go r diffs =
        if get_boxed_ordinal r <> 1 then raise Not_found;
        let k = Obj.field r 0 in
        match get_boxed_ordinal k with
        | 2 ->
          let s = fields k in
          List.iter (fun (i, x) ->
              if i < 0 || i + 1 >= Array.length s then raise Not_found;
              s.(i + 1) <- x) diffs;
          s
        | 3 -> go (Obj.field k 2) (((Obj.magic (Obj.field k 0) : int), Obj.field k 1) :: diffs)
        | _ -> raise Not_found
      in
      go v []

  let reify opts readbacks env sigma ty v : Constr.t =
    let open Declarations in
    let debug s = debug_reify Pp.(fun () -> str s) in
    let rec aux ty v =
    Control.check_for_interrupt ();
    let () = debug_reify Pp.(fun () -> str "Reifying value of type " ++ pr_reifyable_type env sigma ty) in
    match ty with
    | IsInductive (hd, u, args) ->
      let open Inductive in
      let open Inductiveops in
      let qhd = match Metarocq_template_plugin.Ast_quoter.quote_global_reference (Names.GlobRef.IndRef hd) with Metarocq_template_plugin.Kernames.IndRef i -> (Obj.magic i : Kernames.inductive) | _ -> assert false in
      if opts.unverified_remappings && List.exists (fun (kn, _) ->
          Kernames.Kername.eqb kn qhd.Kernames.inductive_mind) opts.extracted_inductives then
        read_remapped readbacks env sigma hd (type_of_reifyable_type ty) v
      else
      let spec = lookup_mind_specif env hd in
      let npars = inductive_params spec in
      let params, _indices = CList.chop npars args in
      let indfam = make_ind_family ((hd, EConstr.EInstance.make u), List.map (EConstr.of_constr) params) in
      let cstrs = get_constructors env indfam in
      (* The constructor [i] applied to its arguments, [field k] read at its type, in
         which the earlier arguments are substituted *)
      let construct i field =
        let ctx = Vars.smash_rel_context (EConstr.to_rel_context sigma cstrs.(i).cs_args) in
        let args = CList.fold_left_i (fun k args decl ->
          let argty = Vars.substl args (Context.Rel.Declaration.get_type decl) in
          aux (check_reifyable env sigma (EConstr.of_constr argty)) (field k) :: args)
          0 [] (List.rev ctx) in
        Term.applistc (Constr.mkConstructU ((hd, i + 1), u)) (params @ List.rev args)
      in
      (* The constructor registered with [CertiRocq Unbox Constructors] for this type, if
         any: the registrations name the inductive and the constructor, unqualified (see
         Codegen.toplevel.unboxed_tags), and the code generator accepts only constructors
         with one argument, of a type whose constructors all take arguments *)
      let registered_unboxed () =
        let ind_name = Names.Id.to_string (snd spec).mind_typename in
        let registered = global_unboxed opts in
        CArray.findi (fun i c ->
            Context.Rel.nhyps cstrs.(i).cs_args = 1
            && List.mem (ind_name, Names.Id.to_string c) registered)
          (snd spec).mind_consnames
      in
      if Array.length cstrs = 1 && Context.Rel.nhyps cstrs.(0).cs_args = 1 then
        (* The pipeline unboxes the constructor: the value is its argument *)
        construct 0 (fun _ -> v)
      else
        let boxed = Obj.is_block v in
        (* An integer of a type with a registered unboxed constructor is that constructor,
           whose argument is the integer itself (a pointer argument is kept in a block) *)
        begin match if boxed then None else registered_unboxed () with
        | Some i -> construct i (fun _ -> v)
        | None ->
        let ord = if boxed then get_boxed_ordinal v else (Obj.magic v : int) in
        let () = debug (Printf.sprintf "Reifying constructor %i, boxed: %b" ord boxed) in
        let order = constructor_order qhd opts.inductives_mapping (Array.length cstrs) in
        (match find_nth ~boxed cstrs order ord with
         | Some i -> construct i (Obj.field v)
         | None -> ill_formed env sigma ty)
        end
    | IsPrimitive (c, u, args) ->
      if Environ.is_array_type env c then
        let elty = match args with [a] -> a | _ -> ill_formed env sigma ty in
        let read = aux (check_reifyable env sigma (EConstr.of_constr elty)) in
        let contents = try array_contents v with Not_found -> ill_formed env sigma ty in
        let n = Array.length contents in
        if n = 0 then ill_formed env sigma ty
        else
          let elems = Array.map read (Array.sub contents 1 (n - 1)) in
          Constr.mkArray (u, elems, read contents.(0), elty)
      else if Environ.is_float64_type env c then
        Constr.mkFloat (Obj.magic v)
      else if Environ.is_int63_type env c then
        Constr.mkInt (Obj.magic v)
      else if Environ.is_string_type env c then
        Constr.mkString (Obj.magic v)
      else CErrors.user_err Pp.(str "Unsupported primitive type in CertiRocq reification")
    in
    (* The readback functions of the remapped types build their terms in a table, and
       can read back values of other types in turn *)
    Certirocq_remap.with_readback env
      ~read_value:(fun v ty -> aux (check_reifyable env sigma (EConstr.of_constr ty)) v)
      (fun () -> aux ty v)

  let reify opts readbacks env sigma tyinfo result =
    let reify () = reify opts readbacks env sigma tyinfo result in
    if opts.time then time ~msg:(Pp.str "Reification") reify else reify ()

  (* The C readback functions of the remapped inductive types, which the programs of
     [CertiRocq Eval] are linked with *)
  let linked_readbacks opts =
    if not opts.unverified_remappings then []
    else CList.uniquize (List.filter_map (fun t -> t.Certirocq_remap.remap_readback)
      (get_global_remap_targets ()))

  let template name =
    Printf.sprintf "\nvalue %s ()\n { struct thread_info* tinfo = make_tinfo(); return %s_body(tinfo); }\n" name name
  let template_header name =
    Printf.sprintf "#include <certirocq_gc.h>\nextern value %s ();\n" name

  let write_c_driver opts name =
    let fname = output_fname opts (opts.filename ^ ".c") in
    let fhname = output_fname opts (opts.filename ^ ".h") in
    let fd = Unix.(openfile fname [O_CREAT; O_APPEND; O_WRONLY] 0o640) in
    let chan = Unix.out_channel_of_descr fd in
    output_string chan (template name);
    flush chan;
    close_out chan;
    let chan = open_out fhname in
    output_string chan (template_header name);
    flush chan; close_out chan;
    fname

  (* The readback functions are given to OCaml as externals, which return the index of
     the term that they build (see Certirocq_remap) *)
  let template_ocaml id filename name readbacks =
    let externals = List.mapi (fun i f ->
      Printf.sprintf "external certirocq_readback_%i : Obj.t -> int = %S\n" i f) readbacks in
    let readbacks = List.mapi (fun i f -> Printf.sprintf "(%S, certirocq_readback_%i)" f i) readbacks in
    Printf.sprintf "%sexternal %s : unit -> Obj.t = \"%s\"\nlet _ = Certirocq_plugin.Certirocq.register_certirocq_run \"%s\" \"%s\" (Obj.magic %s) [%s]"
      (String.concat "" externals) name name id filename name (String.concat "; " readbacks)

  let write_ocaml_driver id opts name =
    let fname = output_fname opts (opts.filename ^ "_wrapper.ml") in
    (* and the files that ocamlopt compiles it to *)
    List.iter (fun ext -> output opts (make_fname opts (opts.filename ^ "_wrapper" ^ ext)))
      [".cmi"; ".cmx"; ".o"];
    let chan = open_out fname in
    output_string chan (template_ocaml id opts.filename name (linked_readbacks opts));
    flush chan; close_out chan; fname


  let certirocq_eval_named ~opaque_access opts env sigma c global_id imports =
    let prog = quote_term ~opaque_access opts env sigma c in
    let tyinfo =
      let ty = Retyping.get_type_of env sigma c in
      (* assert (Evd.is_empty sigma); *)
      check_reifyable env sigma ty
    in
    let id = opts.toplevel_name in
    let () = compile { opts with toplevel_name = id ^ "_body" } (Obj.magic prog) imports in
    (* Write wrapping code *)
    let c_driver = write_c_driver opts id in
    let ocaml_driver = write_ocaml_driver global_id opts id in
    let imports = global_includes opts @ imports in
    (* The readback functions, and the functions that they build terms with *)
    let imports = imports @
      (if linked_readbacks opts = [] then []
       else FromLibrary ("rocq_readback.h", None) :: get_global_readback_includes ()) in
    let debug = opts.debug in
    let compiler = compiler_executable debug in
    check_verified_compiler opts compiler;
    let ocamlfind = ocamlfind_executable debug in
    let rt_dir = runtime_dir () in
    let importso =
      let oname s =
        assert (CString.is_suffix ".h" s);
        String.sub s 0 (String.length s - 2) ^ ".o"
      in
      let imports' = List.concat (List.map (fun i ->
        match i with
        | FromAbsolutePath s -> [oname s]
        | FromRelativePath s -> [oname s]
        | Link s ->
          List.concat_map (fun a -> ["-cclib"; a]) (Certirocq_toolchain.library_args s)
        | LibraryPath s -> ["-cclib"; "-L"; "-cclib"; s]
        | FromLibrary (_, Some s) -> [make_rt_file (oname s)]
        | FromLibrary (s, None) -> [make_rt_file (oname s)]) imports) in
      let l = imports' in
      String.concat " " l
    in
    (* The C code is compiled to position-independent code, linked into a shared library *)
    let gc_stack_o = toolchain (fun () ->
      Certirocq_toolchain.gc_runtime ~log:(toolchain_log debug) ~output:(output opts) ~compiler
        ~runtime_dir:rt_dir
        ~build_dir:opts.build_dir ~compile_runtime:opts.verified ()) in
    let gc_stack_o = String.concat " " (List.map Filename.quote gc_stack_o) in
    let packages = ["rocq-runtime"; "rocq-runtime.plugins.ltac"; "rocq-metarocq-template.extractable";
      "rocq-runtime.interp"; "rocq-runtime.kernel"; "rocq-runtime.library"; "rocq-certirocq.plugin"] in
    let pkgs = String.concat "," packages in
    let dontlink = "str,unix,dynlink,threads,zarith,rocq-runtime,rocq-runtime.plugins.ltac,rocq-runtime.interp,rocq-certirocq.toolchain,rocq-certirocq.plugin" in
    let () = toolchain (fun () ->
      Certirocq_toolchain.compile_c ~log:(toolchain_log debug) ~output:(output opts) ~compiler
        ~include_dirs:[opts.build_dir; rt_dir] c_driver
        (Filename.remove_extension c_driver ^ ".o")) in
    let shared_lib = output_fname opts (opts.filename ^ ".cmxs") in
    let linkcmd =
      Printf.sprintf "%s ocamlopt -shared -linkpkg -dontlink %s -thread -rectypes -package %s \
      -I %s -package rocq-certirocq -o %s %s %s %s %s"
      ocamlfind dontlink pkgs (Filename.quote opts.build_dir) (Filename.quote shared_lib)
      (Filename.quote ocaml_driver) gc_stack_o
      (Filename.quote (make_fname opts opts.filename ^ ".o")) importso
    in
    debug_msg debug (Printf.sprintf "Executing command: %s" linkcmd);
    let _out, _err = execute linkcmd in
    Dynlink.loadfile_private shared_lib;
    debug_msg debug (Printf.sprintf "Dynamic linking succeeded, retrieving function %s" global_id);
    let run, readbacks = run_certirocq_run global_id in
    let result = if opts.time then time ~msg:(Pp.str id) run else run () in
    debug_msg debug (Printf.sprintf "Running the dynamic linked program succeeded, reifying result");
    reify opts readbacks env sigma tyinfo result

  let next_string_away_from s bad =
    let rec name_rec s = if bad s then name_rec (increment_subscript s) else s in
    name_rec s

  let find_fresh s map =
    next_string_away_from s (fun s -> CString.Set.mem s map)

  let toplevel_name_of_filename s =
    let comps = CString.split_on_char '.' s in
    CString.uncapitalize_ascii (CString.concat "_" comps)

  (* The code compiled by [CertiRocq Eval] runs again for the later evaluations with the
     same options and registrations, which its key identifies *)
  let eval_key opts imports =
    let opts = { opts with time = false; time_anf = false; debug = false } in
    let state = (opts, imports, !global_registers, get_global_inlinings_mapping (),
      get_global_unboxed (), get_global_remap_targets (), get_global_readback_includes ()) in
    opts.filename ^ "#" ^ Digest.to_hex (Digest.string (Marshal.to_string state []))

  let certirocq_eval ~opaque_access opts env sigma c global_id imports =
    let fresh_name = find_fresh opts.filename !all_run_functions in
    (* The C printer's name for the compiled code is [toplevel_name ^ "_body"] *)
    let toplevel_name = PrintClight.c_identifier (toplevel_name_of_filename fresh_name) in
    let opts = { opts with toplevel_name; filename = fresh_name } in
    certirocq_eval_named ~opaque_access opts env sigma c global_id imports

  let run_existing opts env sigma c id (run, readbacks) =
    let tyinfo =
      let ty = Retyping.get_type_of env sigma c in
      check_reifyable env sigma ty
    in
    let result =
      if opts.time then time ~msg:Pp.(str"Running " ++ id) run
      else run ()
    in
    debug_msg opts.debug (Printf.sprintf "Running the dynamic linked program succeeded, reifying result");
    reify opts readbacks env sigma tyinfo result

  let eval ~opaque_access opts env sigma c imports =
    let key = eval_key opts imports in
    match exists_certirocq_run key with
    | None -> certirocq_eval ~opaque_access opts env sigma c key imports
    | Some run ->
       debug_msg opts.debug (Printf.sprintf "Retrieved earlier compiled code for %s" opts.filename);
       run_existing opts env sigma c (Pp.str opts.filename) run

  let eval_gr ~opaque_access opts gr imports =
    let env = Global.env () in
    let sigma = Evd.from_env env in
    let sigma, c = Evd.fresh_global env sigma gr in
    Plugin_utils.check_closed ~gr env sigma c;
    let filename = get_name gr in
    let name = toplevel_name_of_filename filename in
    let opts = { opts with toplevel_name = name; filename = filename } in
    eval ~opaque_access opts env sigma c imports

  let print_to_file (s : string) (file : string) =
    let f = open_out file in
    Printf.fprintf f "%s\n" s;
    close_out f


  let show_ir ~opaque_access opts gr =
    let term = quote ~opaque_access opts gr in
    let debug = opts.debug in
    let options = make_pipeline_options opts in
    let p = Pipeline.show_IR options (Obj.magic term) in
    match p with
    | (CompM.Ret prg, dbg) ->
      debug_msg debug "Finished compiling, printing to file.";
      let time = Unix.gettimeofday() in
      let suff = opts.ext in
      let file = program_fname opts (opts.filename ^ suff ^ ".ir") in
      print_to_file (string_of_bytestring prg) file;
      let time = (Unix.gettimeofday() -. time) in
      debug_msg debug (Printf.sprintf "Printed to file %s in %f s.." file time);
      debug_msg debug "Pipeline debug:";
      debug_msg debug (string_of_bytestring dbg)
    | (CompM.Err s, dbg) ->
      debug_msg debug "Pipeline debug:";
      debug_msg debug (string_of_bytestring dbg);
      CErrors.user_err Pp.(str "Could not compile: " ++ (pr_string s) ++ str "\n")

  let print_to_file_no_nl (s : string) (file : string) =
    let f = open_out file in
    Printf.fprintf f "%s" s;
    close_out f

  (* Compiles [gr] to a WebAssembly module, in the file [F.wasm] of the build directory *)
  let compile_wasm ~opaque_access opts gr =
    let compile_wasm = match CI.compile_wasm with
      | Some f -> f
      | None -> CErrors.user_err Pp.(str "This compiler has no backend to WebAssembly.") in
    let term = quote ~opaque_access opts gr in
    let debug = opts.debug in
    let options = make_pipeline_options opts in
    let p = compile_wasm options (Obj.magic term) in
    match p with
    | (CompM.Ret prg, dbg) ->
      debug_msg debug "Finished compiling, printing to file.";
      let time = Unix.gettimeofday() in
      (* Under the build directory, as the files of the other commands *)
      let file = program_fname opts (opts.filename ^ opts.ext ^ ".wasm") in
      print_to_file_no_nl (string_of_bytestring prg) file;
      let time = (Unix.gettimeofday() -. time) in
      debug_msg debug (Printf.sprintf "Printed to file %s in %f s.." file time);
      debug_msg debug "Pipeline debug:";
      debug_msg debug (string_of_bytestring dbg)
    | (CompM.Err s, dbg) ->
      debug_msg debug "Pipeline debug:";
      debug_msg debug (string_of_bytestring dbg);
      CErrors.user_err Pp.(str "compile_wasm" ++ (str "Could not compile: " ++ (pr_string s) ++ str "\n"))


  (* Quote Coq inductive type *)
  let quote_ind ~opaque_access opts gr : Metarocq_template_plugin.Ast_quoter.quoted_program * string =
    let debug = opts.debug in
    let env = Global.env () in
    let sigma = Evd.from_env env in
    let sigma, c = Evd.fresh_global env sigma gr in
    Plugin_utils.check_closed ~gr env sigma c;
    let name = match gr with
      | Names.GlobRef.IndRef i ->
          let (mut, _) = i in
          Names.KerName.to_string (Names.MutInd.canonical mut)
      | _ -> CErrors.user_err
        Pp.(Printer.pr_global gr ++ str " is not an inductive type") in
    debug_msg debug "Quoting";
    let time = Unix.gettimeofday() in
    let term = Plugin_utils.with_quote_sharing opts.quote_sharing (fun () ->
      quote_term_rec ~bypass:true ~opaque_access ~prims:[] env sigma (EConstr.to_constr sigma c)) in
    let time = (Unix.gettimeofday() -. time) in
    debug_msg debug (Printf.sprintf "Finished quoting in %f s.." time);
    (term, name)

  let glue_command ~opaque_access opts grs =
    let terms = grs |> List.rev
                |> List.map (fun gr -> Metarocq_template_plugin.Ast0.Env.declarations
                                         (fst (quote ~opaque_access opts gr)))
                |> List.concat |> nub in
    generate_glue true opts (Obj.magic terms)

end

module MLCompile = CompileFunctor (MLCompiler)
include MLCompile

(** Warnings for the proof fields and indexed inductives reachable from [a]: the parser checks neither. *)
let fo_input_warnings env sigma (a : EConstr.types) : Pp.t list =
  let warns = ref [] and seen = ref [] and seen_ind = ref Names.Indset.empty in
  let warn p = warns := Pp.(p ++ str "; inputs violating it are accepted but not covered " ++
                              str "by the correctness theorem") :: !warns in
  (* rendered on one line first: a box in the message lets the formatter break before it *)
  let pr env c =
    let b = Buffer.create 80 in
    let fmt = Format.formatter_of_buffer b in
    Format.pp_set_margin fmt 1_000_000;
    Format.pp_set_max_indent fmt 999_999;
    Pp.pp_with fmt (Printer.pr_leconstr_env env sigma (Reductionops.nf_beta env sigma c));
    Format.pp_print_flush fmt ();
    Pp.str ("`" ^ Buffer.contents b ^ "`") in
  (* A field [x] (in [ctx], the fields so far) passed to a parameter [fun n => ..] in [dom] is
     renamed [n], e.g. [exist x (p : P x)] at [P := fun n => n = 0] shows [n = 0], not [x = 0]. *)
  let rename ctx dom =
    let hd, args = EConstr.decompose_app sigma dom in
    let used id = List.exists (fun d ->
        Names.Name.equal (Context.Rel.Declaration.get_name d) (Names.Name id)) ctx in
    let rec go ctx hd i =
      if i >= Array.length args then ctx else
      match EConstr.kind sigma hd with
      | Constr.Lambda (na, _, b) ->
        let ctx = match na.Context.binder_name, EConstr.kind sigma args.(i) with
          | Names.Name id, Constr.Rel k when k <= List.length ctx && not (used id) ->
            List.mapi (fun j d ->
                if j = k - 1 then Context.Rel.Declaration.set_name (Names.Name id) d else d) ctx
          | _ -> ctx in
        go ctx b (i + 1)
      | _ -> ctx in
    go ctx hd 0 in
  let rec visit env t =
    let hd, args = EConstr.decompose_app sigma (Reductionops.whd_all env sigma t) in
    match EConstr.kind sigma hd with
    | Constr.Ind (ind, u) ->
      let mib, mip = Inductive.lookup_mind_specif env ind in
      let np = min mib.Declarations.mind_nparams (Array.length args) in
      let params = Array.to_list (Array.sub args 0 np) in
      let ty = EConstr.mkApp (hd, Array.of_list params) in
      if mip.Declarations.mind_nrealargs > 0 && not (Names.Indset.mem ind !seen_ind) then begin
        seen_ind := Names.Indset.add ind !seen_ind;
        warn Pp.(str "indices of `" ++ Printer.pr_inductive env ind ++ str "` must match")
      end;
      let key = Pp.string_of_ppcmds (pr env ty) in
      if not (List.mem key !seen) then begin
        seen := key :: !seen;
        Array.iteri (fun j cname ->
            let cty = Inductiveops.e_type_of_constructor env sigma ((ind, j + 1), u) in
            fields env [] cname (pr env ty) (Reductionops.hnf_prod_applist env sigma cty params))
          mip.Declarations.mind_consnames
      end
    | _ -> ()
  and fields env0 ctx cname pty t =
    match EConstr.kind sigma (Reductionops.whd_all (EConstr.push_rel_context ctx env0) sigma t) with
    | Constr.Prod (na, dom, cod) ->
      let ctx = rename ctx dom in
      let env = EConstr.push_rel_context ctx env0 in
      let s = Retyping.get_sort_of env sigma dom in
      if EConstr.ESorts.is_prop sigma s || EConstr.ESorts.is_sprop sigma s then
        warn Pp.(str "input field of `" ++ Names.Id.print cname ++ str "` in " ++ pty ++
                 str " carries a proof of " ++ pr env dom)
      else visit env dom;
      fields env0 (Context.Rel.Declaration.LocalAssum (na, dom) :: ctx) cname pty cod
    | _ -> () in
  visit env a;
  List.rev !warns

(** [CertiRocq CompileIO f] for first-order [f : A -> B]: prints the Clight program of
    [compile_fo_io] (its [main] reads stdin) and links it with the collector only. *)
let compile_io ~opaque_access (opts : options) (gr : Names.GlobRef.t) : unit =
  (* The erasure options of certirocq_fo_io: untyped erasure, and no remapping of inductive
     types to constants. The extracted pipeline checks them again. *)
  if opts.typed_erasure || opts.unverified_remappings then
    CErrors.user_err Pp.(str "CompileIO: typed erasure and the remappings of inductive types are " ++
      str "outside of the theorem certirocq_fo_io.");
  (* The [CertiRocq Extract Inductives] registrations (e.g. bool of Loader.v) reorder the
     constructors, which certirocq_fo_io covers when the mapping is well-formed: as for
     [compile], that is a hypothesis of the theorem, not checked here. The global [CertiRocq Extract Inductive To
     Constants] and [CertiRocq Unbox Constructors] registrations (e.g. IntLevels.Small of
     vochk.v) are ignored: the theorem needs no remapping to constants and no unboxed
     constructors. *)
  let opts = { opts with typed_erasure = false; unverified_remappings = false;
                         extracted_inductives = [] } in
  let debug = opts.debug in
  (* Compile [fun x : A => let _ := Byte.to_bits in let _ := c_1 in ... f x]: the [let]s keep
     [Byte.byte] and the inductives of [A] and [B] in the erased environment. *)
  let term, warnings =
    let env = Global.env () in
    let sigma = Evd.from_env env in
    let sigma, f = Evd.fresh_global env sigma gr in
    Plugin_utils.check_closed ~gr env sigma f;
    let fty = Retyping.get_type_of env sigma f in
    let a, b = match EConstr.kind sigma (Reductionops.whd_all env sigma fty) with
      | Constr.Prod (_, a, b) when EConstr.Vars.noccurn sigma 1 b -> a, b
      | _ -> CErrors.user_err Pp.(str "CompileIO expects a function f : A -> B.") in
    (* the mutual inductive blocks reachable from [A] and [B] *)
    let seen = ref Names.Mindset.empty in
    let order = ref [] in
    let rec visit_constr c =
      Constr.iter visit_constr c;
      match Constr.kind c with
      | Constr.Ind ((mind, _), _) | Constr.Construct (((mind, _), _), _) -> visit_mind mind
      | _ -> ()
    and visit_mind mind =
      if not (Names.Mindset.mem mind !seen) then begin
        seen := Names.Mindset.add mind !seen;
        let mib = Environ.lookup_mind mind env in
        Array.iter (fun mip -> Array.iter visit_constr mip.Declarations.mind_user_lc)
          mib.Declarations.mind_packets;
        order := mind :: !order
      end in
    (* [nf_all] unfolds aliases such as [T := list nat] *)
    let visit_ty t =
      visit_constr (EConstr.to_constr ~abort_on_undefined_evars:false sigma
                      (Reductionops.nf_all env sigma t)) in
    visit_ty a; visit_ty b;
    let annot n = Context.make_annot n EConstr.ERelevance.relevant in
    (* [fun params args => C params args] for the first constructor of each inductive with one *)
    let sigma, ctors =
      List.fold_left (fun (sigma, acc) mind ->
        let mib = Environ.lookup_mind mind env in
        let acc = ref acc and sigma = ref sigma in
        Array.iteri (fun i mip ->
          if Array.length mip.Declarations.mind_consnames > 0 then begin
            let s, c = Evd.fresh_global env !sigma (Names.GlobRef.ConstructRef ((mind, i), 1)) in
            let cty = Retyping.get_type_of env s c in
            let ctx, _ = EConstr.decompose_prod_decls s cty in
            let args = Context.Rel.instance_list EConstr.mkRel 0 (List.map EConstr.Unsafe.to_rel_decl ctx) in
            let body = EConstr.it_mkLambda_or_LetIn (EConstr.mkApp (c, Array.of_list args)) ctx in
            sigma := s; acc := body :: !acc
          end) mib.Declarations.mind_packets;
        (!sigma, !acc)) (sigma, []) (List.rev !order) in
    let tb_ref = Nametab.global (Libnames.qualid_of_string "Corelib.Init.Byte.to_bits") in
    let sigma, tb = Evd.fresh_global env sigma tb_ref in
    let lets = tb :: List.rev ctors in
    let sigma, lets = List.fold_left (fun (sigma, acc) c ->
        let sigma, ty = Typing.type_of env sigma c in (sigma, (c, ty) :: acc)) (sigma, []) lets in
    let lets = List.rev lets in
    let n = List.length lets in
    (* the [let] values are closed, so they are not lifted *)
    let body = EConstr.mkApp (f, [| EConstr.mkRel (n + 1) |]) in
    let body = List.fold_right (fun (c, ty) body ->
        EConstr.mkLetIn (annot Names.Anonymous, c, ty, body)) lets body in
    let c = EConstr.mkLambda (annot (Names.Name (Names.Id.of_string "x")), a, body) in
    let sigma, _ = Typing.type_of env sigma c in
    quote_term ~opaque_access opts env sigma c, fo_input_warnings env sigma a in
  let options = make_pipeline_options ~unboxing:false opts in
  match Pipeline_fo_plugin.compile_fo_io options (Obj.magic term) with
  | (CompM.Ret (nenv, prg), dbg) ->
    debug_msg debug (string_of_bytestring dbg);
    let name = make_fname opts (opts.filename ^ opts.ext) in
    let asm = match !Asm_backend.backend with Some _ -> not opts.c_backend | None -> false in
    (* the files of the program, checked before anything is written *)
    List.iter (fun f -> ignore (output_file ~named:true opts f))
      [name; name ^ ".o"; name ^ (if asm then ".s" else ".c")];
    (* CERTIROCQ_CC, else ccomp -fnone, else cc; plus CERTIROCQ_CFLAGS. *)
    let getenv v = match Sys.getenv_opt v with Some c when c <> "" -> Some c | _ -> None in
    let cc =
      match getenv "CERTIROCQ_CC" with
      | Some c -> c
      | None ->
        let find what =
          Certirocq_toolchain.find_executable ~log:(toolchain_log debug) ~what
            ("command -v " ^ what) in
        (try find "ccomp" with Certirocq_toolchain.Failed _ -> find "cc") in
    let is_ccomp = String.starts_with ~prefix:"ccomp" (Filename.basename cc) in
    let cflags = match getenv "CERTIROCQ_CFLAGS" with Some f -> f | None -> "" in
    let ccomp_flags f = if is_ccomp then f else "" in
    (* CERTIROCQ_RUNTIME_DIR overrides the installed runtime (e.g. for the tests of the source tree) *)
    let rt_dir =
      match Sys.getenv_opt "CERTIROCQ_RUNTIME_DIR" with
      | Some d when d <> "" -> d
      | _ -> runtime_dir () in
    let run_cmd cmd =
      debug_msg debug (Printf.sprintf "Executing command: %s" cmd);
      ignore (execute cmd) in
    (* [-fnone]: none of ccomp's language extensions (vararg and unprototyped calls are on by
       default); gc_stack.c calls fprintf. *)
    let rt_obj (f, flags) =
      let o = output_fname opts (Filename.remove_extension f ^ "_rt.o") in
      run_cmd (Printf.sprintf "%s %s -O2 %s -I %s -c -o %s %s"
                 cc (ccomp_flags flags) cflags rt_dir o (Filename.concat rt_dir f));
      o in
    (* gc_stack.c is CertiGraph's collector; certirocq_gc.c has CertiRocq's additions to it
       (garbage_collect_with_roots) *)
    let rt_objs = List.map rt_obj ["gc_stack.c", "-fnone -fvararg-calls"; "certirocq_gc.c", "-fnone";
                                   "certirocq_io.c", "-fnone"] in
    let src =
      match !Asm_backend.backend with
      | Some compile_asm when asm ->
        (* COMPCERT_BACKEND=1: extracted [transf_clight2_program], Asmexpand, PrintAsm; [cc] only assembles. *)
        let names = List.filter_map (fun an ->
            match an with
            | (a, BasicAst.Coq_nNamed s) ->
              Some (a, PrintClight.c_identifier (Caml_bytestring.caml_string_of_bytestring s))
            | (_, BasicAst.Coq_nAnon) -> None) (Term0.M.elements nenv) in
        (match compile_asm names prg (name ^ ".s") with
         | Ok () -> ()
         | Error e -> CErrors.user_err Pp.(str "CompileIO: " ++ str e));
        run_cmd (Printf.sprintf "%s %s -c -o %s %s" cc cflags (name ^ ".o") (name ^ ".s"));
        name ^ ".s"
      | _ ->
        (* Default: print [prg] as C and compile it. *)
        MLCompiler.printProg prg nenv (name ^ ".c") [FromLibrary ("values.h", None)];
        run_cmd (Printf.sprintf "%s %s -O2 %s -I %s -I %s -c -o %s %s"
                   cc (ccomp_flags "-fnone") cflags opts.build_dir rt_dir (name ^ ".o") (name ^ ".c"));
        name ^ ".c" in
    run_cmd (Printf.sprintf "%s %s -o %s %s %s" cc cflags name (name ^ ".o") (String.concat " " rt_objs));
    List.iter (fun w -> Feedback.msg_warning Pp.(str "CompileIO: " ++ w)) warnings;
    Feedback.msg_notice Pp.(str "CompileIO: wrote " ++ str src ++ str " and the executable " ++
      str name)
  | (CompM.Err s, dbg) ->
    debug_msg debug (string_of_bytestring dbg);
    CErrors.user_err Pp.(str "Could not compile: " ++ pr_string s)

(* The functions of the plugin for the certirocq command, which loads it dynamically
   (--compiler ocaml). The options come by name, converted here with the table and the
   registrations of this plugin: nothing of its extracted data goes to the command. *)
let () =
  Certirocq_registry.register_compiler "ocaml"
    (Certirocq_registry.make_compiler
       ~options:(fun args name -> make_options (Certirocq_options.args_of_named args) [] name)
       ~c_file:(fun (o : options) ->
           Filename.concat o.Certirocq_options.build_dir
             (o.Certirocq_options.filename ^ o.Certirocq_options.ext ^ ".c"))
       ~get_name
       ~compile_only:(fun ~opaque_access o gr -> compile_only ~opaque_access o gr [])
       ~glue:glue_command
       ~build_C:(fun ~opaque_access o gr -> build_C ~opaque_access o gr [])
       ~eval_gr:(fun ~opaque_access o gr -> eval_gr ~opaque_access o gr [])
       ~show_ir
       ~compile_wasm)
