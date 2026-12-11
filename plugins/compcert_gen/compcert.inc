; Included by plugins/plugin_compcert/dune when COMPCERT_BACKEND=1 (paths relative to it).

; The sources of the plugin
(copy_files# ../plugin/{certirocq,asm_backend}.{ml,mli})
(copy_files# ../plugin/static/*.{ml,mli})
(copy_files# ../common/*.{ml,mli})
(copy_files ../plugin/g_certirocq.ml)
(copy_files# ../../runtime/get_ordinal.c)

; The extraction of the plugin, with CompCert's backend
(rule
 (targets extraction.v)
 (deps
  ../compcert_gen/extraction.sh
  ../plugin/extraction.v
  ../compcert_gen/directives.v
  ../compcert_gen/directives_@ARCH@.v
  ../compcert_gen/roots)
 (action
  (with-stdout-to
   %{targets}
   (run sh %{deps} @ARCH@))))
(rocq.extraction
 (prelude extraction)
 (extracted_modules
  All_Forall Allocation anf anf_convert_env apply_n Archi Ascii Asm
  Asmgen AST Ast0 AstCommon AstUtils BasicAst Basics Binary
  binary_format_printer BinarySingleNaN BinInt BinNat BinNums BinPos
  BinPosDef Bits Bool Bounds Builtins Builtins0 Builtins1 Byte Byte0
  ByteCompare bytes0 bytestring case_inline CheckWellformed Classes1
  classes2 CleanupLabels Clight Clight_to_Asm closure_conversion Cminor
  Cminorgen CminorSel Cminortyping CoInductiveToInductive CombineOp
  Common0 common1 common2 Compare_dec Compiler compM Compopts config0
  Constprop ConstpropOp ConstructorsAsBlocks ConstsToValues Conventions
  Conventions1 Cop Coqlib cps cps_show CRelationClasses CSE CSEdomain
  Csharpminor Cshmgen Csyntax ctx Ctypes Ctypesdefs Datatypes datatypes0
  datatypes_properties dead_param_elim Deadcode Debugvar DecidableClass
  DecidableType Deciders Decimal EAst EAstUtils EBeta EBetaCorrect
  ECoInductiveToInductive ECommonSubexpr EConstantsToValues
  EConstructorsAsBlocks ECSubst EEnvMap EEtaExpand EEtaExpanded
  EExtraFlags EGlobalEnv EImplementBox EImplementLazyForce EInduction
  EInlineProjections EInlining EInstanceSpecialize ELboxOpts ELboxOptsWf
  ELiftConstants ELiftSubst Environment EnvironmentTyping EnvMap
  EOptimizePropDiscr EPretty EPrimitive EProgram EPushForce
  EqDecInstances eqtype Equalities EquivDec Erasure Erasure0
  ErasureFunction ErasureFunctionProperties ERecursorInlining EReflect ERemapInductives ERemapLiteralSpec ERemapLiterals
  ERemoveParams EReorderCstrs Errors ESpineView EStaticArgs eta_rec EtaExpand
  ETransform EUnboxing eval Events EWcbvEval EWellformed ExAst Extract
  ExtractionCorrectness Fin FloatOps Floats FMapAVL FMapFacts
  FMapInterface FMapList fo_gen fo_io_checks fo_print fo_sig fo_table
  freshen FSetAVL FSetAVLplus FSetInterface Globalenvs glue glue_utils
  GuardedToUnguardedFix Harness Harness_input Heaps Hexadecimal hoisting
  HornClauses HornSemilatticeEquiv identifiers IEEE754_extra ImplementBox
  ImplementLazyForce Induction Init InitialSemilattice inline
  inline_letapp InlineProjections Inlining Inlining0 Int0 IntDef Integers
  Interfaces Interned IntLevels IntvSets Iteration Kernames Kildall
  lambda_lifting LambdaANF_to_C LambdaANF_to_Wasm
  LambdaANF_to_Wasm_primints LambdaANF_to_Wasm_restrictions Lattice
  leb128 Levels lift_literals Linear Linearize Lineartyping List0
  list_extra List_util ListDef Liveness Locations Logic0 LTL Mach
  Machregs map_util Maps maps_util Memdata Memory memory0 Memtype
  merge_dup_funs Mergesort metarocq_pipeline Model Models Monad0
  monad_utils MonadExc MonadState MRClasses MRCompare MRInstances MRList
  MROption MRPrelude MRProd MRReflect MRString MSetAVL MSetDecide
  MSetFacts MSetInterface MSetList MSetProperties MSetPositive Nat0 NatDef
  NeedDomain NeedOp NonEmptyLevelExprSet Number0 numerics Op
  Optimizations Optimize OptimizeCorrectness OptimizePropDiscr
  OptionMonad Ordered OrderedType0 OrderedTypeAlt OrderedTypeEx Orders
  OrdersAlt OrdersEx OrdersFacts OrdersLists OrdersTac
  PartialLoopChecking PatriciaMap PCUICAst PCUICAstUtils PCUICCases
  PCUICEqualityDec PCUICErrors PCUICExpandLets PCUICFirstorder
  PCUICFirstorderGen PCUICGlobalEnv PCUICNormal PCUICPosition
  PCUICPrimitive PCUICProgram PCUICSafeReduce PCUICSafeRetyping
  PCUICTransform PCUICTyping PCUICWfEnv PCUICWfEnvImpl PeanoNat pipeline
  pipeline_defs pipeline_fo pipeline_fo_plugin Pipeline_utils
  PosDef Postorder PrimFloat PrimInt63 Primitive PrimString
  PrimStringAxioms PushForce RebuildWfEnv recursor_inlining Reflect ReflectAst ReflectEq
  Registers RemoveMatchOnBox RemoveParams Rename rename0 Renumber
  ReorderCstrs ResultMonad Round RTL RTLgen RTLtyping SelectDiv Selection
  SelectLong SelectOp SemiLattice seq set_util Show shrink_cps Signature
  simd Smallstep Sorts0 SpecFloat specialize Specif SplitLong ssrbool
  ssrnat Stacking Stacklayout state StateMonad String0 string_repr Switch
  Tailcall TemplateEnvMap TemplateProgram TemplateToPCUIC term0 term_util
  toplevel toplevel0 toplevel1 Transform Tunneling Typing0 uGraph0
  Uint63Axioms Unboxing uncurry UnionFind Unityping UnivConstraintType
  Universes0 UnivLevelSets UnivLoopChecking unthunk Unusedglob Utils
  ValueAnalysis ValueAOp ValueDomain Values0 Vector VectorDef Wf
  ZArith_dec Zaux Zbits Znumtheory Zpower @ARCH_MODULES@)
 (theories
  CertiRocq
  Stdlib
  Ltac2
  Flocq
  MenhirLib
  compcert
  Equations
  ExtLib
  HB
  elpi
  elpi_elpi
  mathcomp.boot
  parseque
  Wasm
  MetaRocq.Utils
  MetaRocq.Common
  MetaRocq.Template
  MetaRocq.PCUIC
  MetaRocq.TemplatePCUIC
  MetaRocq.SafeChecker
  MetaRocq.SafeCheckerPlugin
  MetaRocq.Erasure
  MetaRocq.ErasurePlugin))

; CompCert's version, after checking the submodule against coq-compcert and ccomp
(rule
 (targets version.ml)
 (deps ../compcert_gen/check.sh ../../submodules/CompCert/VERSION
  (env_var ROCQPATH) (env_var COQPATH) ../compcert_gen/compcert_config.sh)
 (action
  (with-stdout-to
   %{targets}
   (run sh ../compcert_gen/check.sh ../../submodules/CompCert/VERSION))))

; CompCert's configuration, for the target of the installed coq-compcert
(rule
 (targets configuration.ml)
 (deps ../compcert_gen/configuration.sh ../compcert_gen/compcert_config.sh
  (env_var ROCQPATH) (env_var COQPATH))
 (action
  (with-stdout-to
   %{targets}
   (run sh ../compcert_gen/configuration.sh))))

; CompCert's hand-written OCaml, unmodified
(copy_files ../../submodules/CompCert/lib/Camlcoq.ml)
(copy_files ../../submodules/CompCert/lib/Printlines.ml)
(copy_files ../../submodules/CompCert/lib/Printlines.mli)
(copy_files ../../submodules/CompCert/lib/Commandline.ml)
(copy_files ../../submodules/CompCert/lib/Commandline.mli)
(copy_files ../../submodules/CompCert/lib/Responsefile.mll)
(copy_files ../../submodules/CompCert/lib/Responsefile.mli)
(copy_files ../../submodules/CompCert/lib/Tokenize.mll)
(copy_files ../../submodules/CompCert/lib/Tokenize.mli)
(copy_files ../../submodules/CompCert/driver/Clflags.ml)
(copy_files ../../submodules/CompCert/driver/Timing.ml)
(copy_files ../../submodules/CompCert/common/Sections.ml)
(copy_files ../../submodules/CompCert/common/Sections.mli)
(copy_files ../../submodules/CompCert/common/Switchaux.ml)
(copy_files ../../submodules/CompCert/cparser/C.mli)
(copy_files ../../submodules/CompCert/cparser/Machine.ml)
(copy_files ../../submodules/CompCert/cparser/Machine.mli)
(copy_files ../../submodules/CompCert/cparser/Env.ml)
(copy_files ../../submodules/CompCert/cparser/Env.mli)
(copy_files ../../submodules/CompCert/cparser/Cprint.ml)
(copy_files ../../submodules/CompCert/cparser/Cprint.mli)
(copy_files ../../submodules/CompCert/cparser/Diagnostics.ml)
(copy_files ../../submodules/CompCert/cparser/Diagnostics.mli)
(copy_files ../../submodules/CompCert/cparser/Cutil.ml)
(copy_files ../../submodules/CompCert/cparser/Cutil.mli)
(copy_files ../../submodules/CompCert/cfrontend/CPragmas.ml)
(copy_files ../../submodules/CompCert/debug/DwarfTypes.mli)
(copy_files ../../submodules/CompCert/debug/DwarfUtil.ml)
(copy_files ../../submodules/CompCert/debug/Debug.ml)
(copy_files ../../submodules/CompCert/debug/Debug.mli)
(copy_files ../../submodules/CompCert/debug/DwarfPrinter.ml)
(copy_files ../../submodules/CompCert/debug/DwarfPrinter.mli)
(copy_files ../../submodules/CompCert/backend/AisAnnot.ml)
(copy_files ../../submodules/CompCert/backend/AisAnnot.mli)
(copy_files ../../submodules/CompCert/backend/Machregsnames.ml)
(copy_files ../../submodules/CompCert/backend/Machregsnames.mli)
(copy_files ../../submodules/CompCert/backend/XTL.ml)
(copy_files ../../submodules/CompCert/backend/XTL.mli)
(copy_files ../../submodules/CompCert/backend/IRC.ml)
(copy_files ../../submodules/CompCert/backend/IRC.mli)
(copy_files ../../submodules/CompCert/backend/Splitting.ml)
(copy_files ../../submodules/CompCert/backend/Regalloc.ml)
(copy_files ../../submodules/CompCert/backend/RTLgenaux.ml)
(copy_files ../../submodules/CompCert/backend/Inliningaux.ml)
(copy_files ../../submodules/CompCert/backend/Inliningaux.mli)
(copy_files ../../submodules/CompCert/backend/Linearizeaux.ml)
(copy_files ../../submodules/CompCert/backend/Selectionaux.ml)
(copy_files ../../submodules/CompCert/backend/Fileinfo.ml)
(copy_files ../../submodules/CompCert/backend/PrintAsmaux.ml)
(copy_files ../../submodules/CompCert/backend/Asmexpandaux.ml)
(copy_files ../../submodules/CompCert/backend/Asmexpandaux.mli)
(copy_files ../../submodules/CompCert/@ARCH@/Asmexpand.ml)
(copy_files ../../submodules/CompCert/@ARCH@/TargetPrinter.ml)
(copy_files ../../submodules/CompCert/backend/PrintAsm.ml)
(copy_files ../../submodules/CompCert/backend/PrintAsm.mli)

(ocamllex Responsefile Tokenize)
