(** CertiRocq Compile Wasm writes its file under the --build-dir directory, as the other
    commands do (#279): the rule in dune checks that bd/r.wasm exists, and r.wasm not *)
From CertiRocq.Plugin Require Import CertiRocq.

Definition r : list bool := cons true nil.

CertiRocq Compile Wasm --build-dir "bd" --output "r" r.
