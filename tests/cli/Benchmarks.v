(* Benchmarks of tests/lib, as in tests/programs/tests.v, for the tests of the
   certirocq command (run.sh) *)

From CertiRocq.Tests.lib Require vs Binom Color.

Definition vs_easy :=
  match vs.main with
  | vs.VeriStar.Valid => true
  | _ => false
  end.

Definition binom := Binom.main.

Definition color := Color.main.
