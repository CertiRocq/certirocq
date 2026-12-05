(* The digest of the segments of a .vo file, and whether they are valid for their
   schema, as computed by voreader.v, with the parser and the validator of Rocq
   (checker/analyze.ml, checker/validate.ml) *)
open Analyze

let mix h x = h * 31 + x

let digest_data h = function
  | Int i -> mix (mix h 1) i
  | Ptr p -> mix (mix h 2) p
  | Atm t -> mix (mix h 3) t
  | Fun _ -> failwith "code pointer"

let digest_obj h = function
  | Struct (tag, arr) ->
    Array.fold_left digest_data (mix (mix (mix h 4) tag) (Array.length arr)) arr
  | String s ->
    let h = ref (mix (mix h 5) (String.length s)) in
    String.iter (fun c -> h := mix !h (Char.code c)) s; !h
  | Float64 _ -> mix h 6
  | Int64 _ -> mix h 7

(* The schemas of the segments, as in votour.ml *)
let schemas = [ "summary", Values.v_libsum; "library", Values.v_lib;
                "opaques", Values.v_opaquetable; "vmlibrary", Values.v_vmlib ]

(* The segments whose schema the value is valid for *)
let validity root mem =
  let valid v = try Validate.val_gen v mem Validate.mt_ec root; true
    with Validate.ValidObjError _ -> false in
  "valid as" ^ String.concat "" (List.filter_map (fun (name, v) ->
    if valid v then Some (" " ^ name) else None) schemas)

let input_int32 ch =
  let r = ref 0 in for _ = 1 to 4 do r := (!r lsl 8) lor input_byte ch done; !r
let input_int64 ch =
  let r = ref 0 in for _ = 1 to 8 do r := (!r lsl 8) lor input_byte ch done; !r

let () =
  let ch = open_in_bin Sys.argv.(1) in
  let _magic = input_int32 ch in
  let version = input_int32 ch in
  let spos = input_int64 ch in
  seek_in ch spos;
  let n = input_int32 ch in
  let segs = List.init n (fun _ ->
    let nlen = input_int32 ch in
    let name = really_input_string ch nlen in
    let pos = input_int64 ch in
    let _len = input_int64 ch in
    let _hash = really_input_string ch 16 in
    (name, pos)) in
  Printf.printf "version %d\n" version;
  List.iter (fun (name, pos) ->
    seek_in ch pos;
    let (root, mem) = parse_channel ch in
    let n = LargeArray.length mem in
    let h = ref 0 in
    for i = 0 to n - 1 do h := digest_obj !h (LargeArray.get mem i) done;
    Printf.printf "%s: %d objects, digest %x, %s\n" name n (digest_data !h root)
      (validity root mem))
    segs
