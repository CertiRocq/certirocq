(* Hook for the verified Asm backend of CompileIO. Set by CompileAsm, which is only linked when the
   plugin is built with CompCert's backend (make plugin COMPCERT_BACKEND=1). *)
let backend :
  ((BinNums.positive * string) list -> Clight.program -> string -> (unit, string) result) option ref
  = ref None
