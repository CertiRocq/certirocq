(* Loads the verified quoter, the reader of .vo files (see ../Quote.v), which the
   certirocq command uses with --quoting verified. It only requires the vanilla plugin,
   which it uses: importing its theory again would register its primitives again. *)
From CertiRocq.VanillaPlugin Require CertiRocqVanilla.

Declare ML Module "rocq-voreader-plugin.plugin".
