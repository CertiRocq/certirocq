(** Outside a build directory, the commands do not overwrite existing files (#294). Their
    files are named after the constant: [v], in this file T.v compiled without a logical
    path, would give the executable T.v. The rule in dune checks that this file is
    intact, that nothing was written for the commands that failed, and that bd/T.v, which
    it creates, was overwritten. *)
From CertiRocq.Plugin Require Import CertiRocq.

Definition v := List.map (fun x => x * 2) (cons 1 (cons 2 nil)).

Fail CertiRocq Run v.

Definition neg (b : bool) : bool := negb b.

Fail CertiRocq CompileIO --output "T.v" neg.

(** The commands may write again the files that this process wrote *)

Definition w := v.

CertiRocq Run w.
CertiRocq Run w.

(** In a build directory that is given, they overwrite files *)

CertiRocq Run --build-dir "bd" --output "T.v" w.

(** but not out of it: bd/../T.v is this file, as bd/link, which the rule in dune creates *)

Fail CertiRocq Run --build-dir "bd" --output "../T.v" w.
Fail CertiRocq Run --build-dir "bd" --output "link" w.
