(** The constants implemented in C by a command (Extract Constants) override those that
    CertiRocq Register implements, as a second Register does, with the warning
    certirocq-override-registration (#299). The rule in dune checks that x.c calls dec and
    y.c calls inc2, and neither calls inc. *)
From Corelib Require Import PrimInt63.
From CertiRocq.Plugin Require Import CertiRocq.

Axiom f : int -> int.
CertiRocq Register [ f => "inc" ] Include [ "arith.h" ].

Definition x := f 3.

(** The warning is on by default: as an error, the command fails *)

Set Warnings "+certirocq-override-registration".
Fail CertiRocq Compile --output "x" x Extract Constants [ f => "dec" ] Include [ "arith.h" ].
Fail CertiRocq Register [ f => "inc2" ] Include [ "arith.h" ].

(** Turned off, the constants of the command override the registered ones *)

Set Warnings "-certirocq-override-registration".
CertiRocq Compile --output "x" x Extract Constants [ f => "dec" ] Include [ "arith.h" ].

(** The same C function is no override *)

Set Warnings "+certirocq-override-registration".
CertiRocq Register [ f => "inc" ] Include [ "arith.h" ].

(** A second registration overrides the first one *)

Set Warnings "-certirocq-override-registration".
CertiRocq Register [ f => "inc2" ] Include [ "arith.h" ].

Definition y := f 4.
CertiRocq Compile --output "y" y.
