(* CompCert's backend (COMPCERT_BACKEND=1); directives follow CompCert's extraction.v and
   extractionMachdep.v. *)
From CertiRocq Require Codegen.Clight_to_Asm.
Require compcert.lib.Iteration compcert.lib.Wfsimpl compcert.lib.Decidableplus
        compcert.backend.Selection compcert.backend.RTLgen compcert.backend.Inlining
        compcert.backend.Allocation compcert.backend.Linearize compcert.backend.RTL
        compcert.driver.Compopts compcert.driver.Compiler
        compcert.x86.SelectOp compcert.x86.Conventions1 compcert.x86.Machregs compcert.x86_64.Archi.

Extraction Inline DecidableClass.Decidable_witness DecidableClass.decide
   compcert.lib.Decidableplus.Decidable_and compcert.lib.Decidableplus.Decidable_or
   compcert.lib.Decidableplus.Decidable_not compcert.lib.Decidableplus.Decidable_implies.
Extraction Inline compcert.lib.Wfsimpl.Fix compcert.lib.Wfsimpl.Fixm.
Extraction NoInline compcert.common.Memory.Mem.valid_pointer.
Extraction Inline compcert.common.Errors.bind compcert.common.Errors.bind2.
Extract Constant compcert.lib.Iteration.GenIter.iterate =>
  "let rec iter f a =
     match f a with Coq_inl b -> Some b | Coq_inr a' -> iter f a'
   in iter".
Extract Constant compcert.backend.Selection.compile_switch => "Switchaux.compile_switch".
Extract Constant compcert.backend.Selection.if_conversion_heuristic => "Selectionaux.if_conversion_heuristic".
Extract Constant compcert.backend.RTLgen.more_likely => "RTLgenaux.more_likely".
Extraction Inline compcert.backend.RTLgen.ret compcert.backend.RTLgen.error
  compcert.backend.RTLgen.bind compcert.backend.RTLgen.bind2.
Extract Inlined Constant compcert.backend.Inlining.should_inline => "Inliningaux.should_inline".
Extract Inlined Constant compcert.backend.Inlining.inlining_info => "Inliningaux.inlining_info".
Extract Inlined Constant compcert.backend.Inlining.inlining_analysis => "Inliningaux.inlining_analysis".
Extraction Inline compcert.backend.Inlining.ret compcert.backend.Inlining.bind.
Extract Constant compcert.backend.Allocation.regalloc => "Regalloc.regalloc".
Extract Constant compcert.backend.Linearize.enumerate_aux => "Linearizeaux.enumerate_aux".
Extract Constant compcert.driver.Compopts.optim_for_size => "fun _ -> !Clflags.option_Osize".
Extract Constant compcert.driver.Compopts.va_strict => "fun _ -> false".
Extract Constant compcert.driver.Compopts.propagate_float_constants =>
  "fun _ -> !Clflags.option_ffloatconstprop >= 1".
Extract Constant compcert.driver.Compopts.generate_float_constants =>
  "fun _ -> !Clflags.option_ffloatconstprop >= 2".
Extract Constant compcert.driver.Compopts.optim_tailcalls => "fun _ -> !Clflags.option_ftailcalls".
Extract Constant compcert.driver.Compopts.optim_constprop => "fun _ -> !Clflags.option_fconstprop".
Extract Constant compcert.driver.Compopts.optim_CSE => "fun _ -> !Clflags.option_fcse".
Extract Constant compcert.driver.Compopts.optim_redundancy => "fun _ -> !Clflags.option_fredundancy".
Extract Constant compcert.driver.Compopts.thumb => "fun _ -> !Clflags.option_mthumb".
Extract Constant compcert.driver.Compopts.debug => "fun _ -> !Clflags.option_g".
Extract Constant compcert.driver.Compiler.print_Clight => "fun _ -> ()".
Extract Constant compcert.driver.Compiler.print_Cminor => "fun _ -> ()".
Extract Constant compcert.driver.Compiler.print_RTL => "fun _ _ -> ()".
Extract Constant compcert.driver.Compiler.print_LTL => "fun _ -> ()".
Extract Constant compcert.driver.Compiler.print_Mach => "fun _ -> ()".
Extract Constant compcert.driver.Compiler.print => "fun (f: 'a -> unit) (x: 'a) -> f x; x".
Extract Constant compcert.driver.Compiler.time => "fun _ f -> f".
Extract Constant compcert.x86_64.Archi.win64 => "false".
Extract Constant compcert.x86.SelectOp.symbol_is_relocatable => "C2C.atom_needs_GOT_access".

