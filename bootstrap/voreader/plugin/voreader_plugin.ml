(* The verified quoter: the reader of .vo files (Quote.v), compiled to C, gives the
   MetaRocq program of a constant or of an inductive type, in the environment of its
   library and of the dependencies, which it reads from the files of Rocq's load path.
   Loading the plugin registers it in Plugin_utils, where the certirocq command chooses
   it (--quoting verified), in place of MetaRocq's quoter.

   The program is a raw one (runtime/certirocq_raw.h): it stays in the heap of the
   reader, from which the compiled compiler and checker read it. *)

open Names
open Certirocq_vanilla_plugin
open Metarocq_template_plugin

(* The requests and the responses of [Quote.entry], whose representations are those of
   the inductive types of Quote.v *)
type reference = Const of Kernames.kername | Ind of Kernames.kername * int
type error = Unreadable of string list | Not_found
type request =
  | Quote_ref of bool * Pipeline_utils.primitives * (string list * string) list * string list *
                 reference
  | Report of string list
type response =
  | Program of Ast0.Env.program (* raw *)
  | Error of error
  | Lines of string list

external entry : request -> response = "voreader_entry_stub"

(* The copy of a raw program in the OCaml heap, in the representation of the compiled
   code *)
external raw_to_ml : Obj.t -> Obj.t = "voreader_raw_to_ml"

(* Dirpaths, reversed as Rocq's (and the reader's) *)
let dirpath dp = List.map Id.to_string (DirPath.repr dp)

let loadpath () =
  List.map (fun p -> dirpath (Loadpath.logical p), Loadpath.physical p)
    (Loadpath.get_load_paths ())

(* With VOREADER_COPY=1, the quoter gives the program as an OCaml value, a copy of the
   raw one, as before raw programs: to compare them *)
let copy = Sys.getenv_opt "VOREADER_COPY" = Some "1"

let quoter ~bypass ~opaque_access:_ ~prims env sigma c : Ast0.Env.program =
  (* The instance of a universe polymorphic reference is not passed: the reader gives it
     one of its own (Quote.v) *)
  let gr =
    match Constr.kind c with
    | Constr.Const (kn, _) -> GlobRef.ConstRef kn
    | Constr.Ind (ind, _) -> GlobRef.IndRef ind
    | _ ->
      CErrors.user_err
        Pp.(str "The verified quotation quotes only constants and inductive types, not " ++
            Printer.pr_constr_env env sigma c ++ str ".")
  in
  let lib = ModPath.dp (match gr with
      | GlobRef.ConstRef kn -> Constant.modpath kn
      | GlobRef.IndRef (mind, _) -> MutInd.modpath mind
      | _ -> assert false) in
  if not (Library.library_is_loaded lib) then
    CErrors.user_err
      Pp.(Printer.pr_global gr ++ str " is not in a compiled library, which the verified \
                                       quotation reads.");
  let reference = match Ast_quoter.quote_global_reference gr with
    | Kernames.ConstRef kn -> Const kn
    | Kernames.IndRef ind -> Ind (ind.Kernames.inductive_mind, Caml_nat.caml_int_of_nat ind.Kernames.inductive_ind)
    | _ -> assert false
  in
  let t0 = Unix.gettimeofday () in
  let res = entry (Quote_ref (bypass, prims, loadpath (), dirpath lib, reference)) in
  Feedback.msg_debug
    Pp.(str "Read " ++ DirPath.print lib ++ str " and its dependencies in " ++
        str (Printf.sprintf "%.2fs" (Unix.gettimeofday () -. t0)) ++ str ".");
  match res with
  | Program p -> if copy then Plugin_utils.ml_program p else p
  | Error (Unreadable dp) ->
    CErrors.user_err
      Pp.(str "The reader cannot read the library " ++
          str (String.concat "." (List.rev dp)) ++ str ".")
  | Error Not_found ->
    CErrors.user_err
      Pp.(str "The reader does not find " ++ Printer.pr_global gr ++ str " in its library.")
  | Lines _ -> assert false

(* The lines of the report of the reader on its arguments (Reports.v) *)
let report args =
  match entry (Report args) with
  | Lines l -> l
  | Program _ | Error _ -> assert false

let () =
  Plugin_utils.register_verified_quoter quoter;
  Certirocq_registry.register_vo_report report;
  Plugin_utils.register_raw_to_ml
    (fun p -> Certirocq.unfix_program (raw_to_ml p))
