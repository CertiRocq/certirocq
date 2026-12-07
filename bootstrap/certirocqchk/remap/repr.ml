(* The compiled code of this variant represents numbers as integers of arbitrary size
   (plugins/plugin/RemapBig.v): the programs that it checks are converted (Remap_repr).
   The raw programs of the verified quoter represent them as trees, as the extracted
   code. *)

let reads_raw_programs = false
let program = Remap_repr.program
