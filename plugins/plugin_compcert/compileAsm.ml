(* Clight -> x86-64 assembly: extracted [transf_clight2_program], then CompCert's Asmexpand and
   PrintAsm. Only linked with COMPCERT_BACKEND=1. *)
open Camlcoq

let string_of_errmsg (m : Errors.errmsg) =
  String.concat "" (List.map (function
      | Errors.MSG s -> s
      | Errors.CTX i -> extern_atom i
      | Errors.POS p -> string_of_int (P.to_int p)) m)

(* [names] gives the assembler symbol of each identifier; every global needs one. *)
let set_names (names : (BinNums.positive * string) list) (p : Clight.program) =
  Hashtbl.reset atom_of_string;
  Hashtbl.reset string_of_atom;
  List.iter (fun (a, s) ->
      Hashtbl.replace atom_of_string s a;
      Hashtbl.replace string_of_atom a s) names;
  List.iter (fun (id, _) ->
      if not (Hashtbl.mem string_of_atom id) then
        failwith (Printf.sprintf "CompileAsm: no name for global %d" (P.to_int id)))
    p.Ctypes.prog_defs

let compile (names : (BinNums.positive * string) list) (p : Clight.program) (asm_file : string)
  : (unit, string) result =
  set_names names p;
  Sections.initialize ();
  C2C.define_symbols p;
  match Clight_to_Asm.transf_clight2_program p with
  | Errors.Error m -> Error ("CompCert backend: " ^ string_of_errmsg m)
  | Errors.OK tp ->
    match Asmexpand.expand_program tp with
    | Errors.Error m -> Error ("Asmexpand: " ^ string_of_errmsg m)
    | Errors.OK asm ->
      let oc = open_out asm_file in
      PrintAsm.print_program oc asm;
      close_out oc;
      Ok ()

let () = Asm_backend.backend := Some compile
