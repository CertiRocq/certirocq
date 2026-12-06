open Byte
open Caml_byte

let rec caml_bytestring_length_aux s acc =
  match s with
  | Bytestring.String.EmptyString -> acc
  | Bytestring.String.String (_, s) -> caml_bytestring_length_aux s (succ acc)

let caml_bytestring_length s = caml_bytestring_length_aux s 0

(* Also accepts a flat string, laid out as an OCaml string: the code compiled by CertiRocq
   with the bytestrings remapped to primitive strings (CertiRocq.Plugin.RemapString) gives
   those to the callbacks that print messages. It is copied, as it lives in the heap of
   the compiled code. *)
let caml_string_of_bytestring (l : Bytestring.String.t) : string =
  let o = Obj.repr l in
  if Obj.is_block o && Obj.tag o = Obj.string_tag then
    let s : string = Obj.obj o in String.sub s 0 (String.length s)
  else
  let len = caml_bytestring_length l in
  let buf = Stdlib.Bytes.create len in
  let rec aux i = function
    | Bytestring.String.EmptyString -> ()
    | Bytestring.String.String (c, cs) ->
      Stdlib.Bytes.set buf i (Caml_byte.char_of_byte c); aux (succ i) cs
  in
  aux 0 l;
  Stdlib.Bytes.to_string buf

let bytestring_of_caml_string (s : string) : Bytestring.String.t =
  let rec aux acc i =
    if i < 0 then acc
    else aux (Bytestring.String.String (byte_of_char s.[i], acc)) (i - 1)
  in aux Bytestring.String.EmptyString (String.length s - 1)
