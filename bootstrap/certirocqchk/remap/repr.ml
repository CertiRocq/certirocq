(* The compiled code of this variant represents numbers as integers of arbitrary size
   (plugins/plugin/RemapBig.v): the programs that it checks are converted (Remap_repr).
   The raw programs of the verified quoter represent them as trees, as the extracted
   code. *)

let reads_raw_programs = false
let program = Remap_repr.program

(* Bytestrings are primitive strings (plugins/plugin/RemapString.v), laid out as OCaml
   strings: the compiled code accepts lists of bytes too, but the identifiers of the
   programs, which it compares, are converted (as the plugin shares them, once per
   identifier) *)
let converts_names = true
let bytestring (s : Bytestring.String.t) : Bytestring.String.t =
  Obj.magic (Caml_bytestring.caml_string_of_bytestring s)

(* Messages can be flat strings in the checker's heap or lists of bytes. *)
external is_flat_string : Bytestring.String.t -> bool = "certirocqchk_is_flat_string" [@@noalloc]

let out_bytestring s =
  if is_flat_string s then
    Caml_bytestring.bytestring_of_caml_string (Obj.magic s)
  else s
