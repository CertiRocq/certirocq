(* CertiRocq (MIT). Stand-in for CompCert's C2C: only the symbol queries of the backend and
   asm printer. *)

type inline_status = No_specifier | Noinline | Inline

let local_symbols : (AST.ident, unit) Hashtbl.t = Hashtbl.create 64

(* Internal functions and initialised variables of [p] are defined in the generated unit. *)
let define_symbols (p : Clight.program) =
  Hashtbl.reset local_symbols;
  List.iter (fun (id, def) ->
      match def with
      | AST.Gfun (Ctypes.Internal _) -> Hashtbl.replace local_symbols id ()
      | AST.Gvar v when v.AST.gvar_init <> [] -> Hashtbl.replace local_symbols id ()
      | _ -> ())
    p.Ctypes.prog_defs

let atom_is_static (_ : AST.ident) = false
let atom_is_external id = not (Hashtbl.mem local_symbols id)
let atom_needs_GOT_access id =
  !Clflags.option_fpic || (!Clflags.option_fpie && atom_is_external id)
let atom_alignof (_ : AST.ident) : int option = None
let atom_is_aligned a sz =
  match atom_alignof a with
  | None -> false
  | Some align -> align mod (Camlcoq.Z.to_int sz) = 0
let atom_sections (_ : AST.ident) : Sections.section_name list = []
let atom_inline (_ : AST.ident) = No_specifier
let atom_is_iso_inline_definition (_ : AST.ident) = false
let atom_location (_ : AST.ident) = Cutil.no_loc

(* Used by CPragmas; there are no pragmas. *)
let process_pragma_hook = ref (fun (_ : string) -> false)
let error fmt = Diagnostics.error Cutil.no_loc fmt
let warning w msg = Diagnostics.warning Cutil.no_loc w msg
