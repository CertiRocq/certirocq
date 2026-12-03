(* Stand-in for CompCert's PrintLTL, written for CertiRocq: Regalloc prints LTL only with its
   debugging flags (-dalloc), which CompileIO never sets. *)

let print_function (_ : out_channel) (_ : BinNums.positive) (_ : LTL.coq_function) = ()
