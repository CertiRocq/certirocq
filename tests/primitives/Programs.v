(* The test programs: each computes the number of its checks and the names
   of those that fail (Checks.run). Plugin.v and Vanilla.v compile them
   with the two plugins. *)

From CertiRocq.Tests.Primitives Require Import Checks Suites.
From CertiRocq.Tests.Primitives Require Issues Gc.

Definition uint63 := run uint63_checks.
Definition sint63 := run sint63_checks.
Definition float := run float_checks.
Definition string := run string_checks.
Definition issues := run Issues.checks.
Definition gc := run Gc.checks.
