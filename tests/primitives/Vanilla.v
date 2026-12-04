(* The test programs (Programs.v), compiled with the vanilla plugin
   (CertiRocq.VanillaPlugin). *)

From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
From CertiRocq.Tests.Primitives Require Import Programs.

CertiRocq Compile --output-suffix "_vanilla" uint63.
CertiRocq Compile --output-suffix "_vanilla" sint63.
CertiRocq Compile --output-suffix "_vanilla" float.
CertiRocq Compile --output-suffix "_vanilla" string.
CertiRocq Compile --output-suffix "_vanilla" issues.
CertiRocq Compile --output-suffix "_vanilla" gc.
