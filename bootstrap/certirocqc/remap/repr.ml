(* The compiled code of this variant represents numbers as integers of arbitrary size
   (plugins/plugin/RemapBig.v): its inputs and outputs are converted (Remap_repr). The
   raw programs of the verified quoter represent them as trees, as the extracted code. *)

let reads_raw_programs = false
let options = Remap_repr.options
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

let out_name = function
  | BasicAst.Coq_nNamed s -> BasicAst.Coq_nNamed (out_bytestring s)
  | n -> n

(* The result of the compiler: the names of its identifiers and its error are strings *)
let cprogram r =
  match Remap_repr.cprogram r with
  | CompM.Err s -> CompM.Err (out_bytestring s)
  | CompM.Ret ((names, code), header) ->
    CompM.Ret ((Remap_repr.ptree out_name names, code), header)
