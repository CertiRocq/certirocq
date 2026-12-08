(* The test programs (Programs.v), compiled with the CertiRocq plugin. *)

From CertiRocq.Plugin Require Import CertiRocq.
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
