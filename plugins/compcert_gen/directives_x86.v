(* The directives of CompCert's x86/extractionMachdep.v, for x86-64 *)
Require compcert.x86.SelectOp compcert.x86.Conventions1 compcert.x86.Machregs compcert.x86_64.Archi.

Extract Constant compcert.x86_64.Archi.win64 => "false".
Extract Constant compcert.x86.SelectOp.symbol_is_relocatable =>
  "match Configuration.system with
    | ""macos"" -> C2C.atom_is_external
    | _ -> C2C.atom_needs_GOT_access".
