(* The directives of CompCert's aarch64/extractionMachdep.v *)
Require compcert.aarch64.SelectOp compcert.aarch64.Conventions1 compcert.aarch64.Machregs
        compcert.aarch64.Archi compcert.aarch64.Asm compcert.aarch64.Asmgen.

Extract Constant compcert.aarch64.Archi.abi =>
  "match Configuration.abi with
    | ""apple"" -> Apple
    | _ -> AAPCS64".
Extract Constant compcert.aarch64.SelectOp.symbol_is_relocatable =>
  "match Configuration.system with
    | ""macos"" -> C2C.atom_is_external
    | _ -> C2C.atom_needs_GOT_access".
Extract Constant compcert.aarch64.Asm.symbol_low => "fun _ _ _ -> assert false".
Extract Constant compcert.aarch64.Asm.symbol_high => "fun _ _ _ -> assert false".
Extract Constant compcert.aarch64.Asmgen.symbol_is_aligned => "C2C.atom_is_aligned".
