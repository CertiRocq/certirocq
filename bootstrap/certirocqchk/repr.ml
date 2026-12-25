(* The representation of the programs that the compiled code reads, but for what the
   wrapper fixes: the same as the extracted code's. The variant of remap/ represents
   numbers otherwise (see Remap_repr). *)

let reads_raw_programs = true
let program p = p

(* Bytestrings are lists of bytes, as in the extracted code: the names of the programs are
   taken as MetaRocq's quotation shares them *)
let converts_names = false
let bytestring s = s
let out_bytestring s = s
