(** The bootstrapped MetaRocq checker on MetaRocq's [hott_example.v].
    [bench_hott.sh] compares its running time with [rocqchk] and with
    [MetaRocq SafeCheck] (the same checker, extracted to OCaml, [hott_safecheck.v]). *)

From CertiRocq.CertiRocqCheck Require Import Loader.
(* The constants only: not the notations of hott_example, which redefine those of the prelude *)
From CertiRocq.CertiRocqCheck.tests Require hott_example.
Import hott_example(issect', ap_pp, isequiv_adjointify, IsEquiv).

(* The same constants as MetaRocq's test-suite/safechecker_test.v *)
Time CertiRocqCheck issect'.
Time CertiRocqCheck ap_pp.
Time CertiRocqCheck isequiv_adjointify.
Time CertiRocqCheck IsEquiv.
