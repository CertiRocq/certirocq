(* The test programs (Programs.v), compiled with the CertiRocq plugin. *)

From CertiRocq.Plugin Require Import CertiRocq.
(* The programs use primitives, which MetaRocq quotes as axioms: CertiRocq implements them *)
Set Warnings "-primitive-turned-into-axiom".
From CertiRocq.Tests.Primitives Require Import Programs.

CertiRocq Compile --output-suffix "_plugin" uint63.
CertiRocq Compile --output-suffix "_plugin" sint63.
CertiRocq Compile --output-suffix "_plugin" float.
CertiRocq Compile --output-suffix "_plugin" string.
CertiRocq Compile --output-suffix "_plugin" issues.
CertiRocq Compile --output-suffix "_plugin" gc.

(* Primitive arrays need their operations registered *)
From CertiRocq.Plugin Require Import PrimArray.
CertiRocq Compile --output-suffix "_plugin" arrays.

(* With the typed erasure, which keeps the primitive types in the erased environment *)
CertiRocq Compile --typed-erasure --output-suffix "_typed" uint63.
CertiRocq Compile --typed-erasure --output-suffix "_typed" sint63.
CertiRocq Compile --typed-erasure --output-suffix "_typed" float.
CertiRocq Compile --typed-erasure --output-suffix "_typed" string.
CertiRocq Compile --typed-erasure --output-suffix "_typed" issues.
CertiRocq Compile --typed-erasure --output-suffix "_typed" gc.
