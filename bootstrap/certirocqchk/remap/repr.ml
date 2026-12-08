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

(* A bytestring of the compiled code, as a list of bytes *)
let out_bytestring (s : Bytestring.String.t) : Bytestring.String.t =
  let o = Obj.repr s in
  if Obj.is_block o && Obj.tag o = Obj.string_tag then
    Caml_bytestring.bytestring_of_caml_string (Obj.obj o)
  else s
