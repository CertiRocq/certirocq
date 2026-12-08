(** MetaRocq's checker extracted to OCaml on [hott_example.v], to compare with
    [hott_certirocqchk.v]. *)

From MetaRocq.SafeCheckerPlugin Require Import Loader.
(* The constants only: not the notations of hott_example, which redefine those of the prelude *)
From CertiRocq.CertiRocqCheck.tests Require hott_example.
Import hott_example(issect', ap_pp, isequiv_adjointify, IsEquiv).

Time MetaRocq SafeCheck @issect'.
Time MetaRocq SafeCheck @ap_pp.
Time MetaRocq SafeCheck @isequiv_adjointify.
Time MetaRocq SafeCheck @IsEquiv.
