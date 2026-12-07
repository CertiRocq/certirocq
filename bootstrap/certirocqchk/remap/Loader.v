From MetaRocq Require Import ExtractableLoader.
From CertiRocq.VanillaPlugin Require Export CertiRocqVanilla. (* We reuse the ML certirocq plugin to parse options and print Clight code *)

(* The unverified-remap variant of the bootstrapped checker, whose numbers are integers of
   arbitrary size (plugins/plugin/RemapBig.v) *)
Declare ML Module "rocq-certirocqchk.remap-plugin".
