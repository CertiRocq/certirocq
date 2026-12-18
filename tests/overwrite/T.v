(** The commands do not overwrite the existing files that they name themselves (#294), but
    in a build directory that is given. Their files are named after the constant: [v], in
    this file T.v compiled without a logical path, would give the executable T.v. The files
    that --output names are written as given. The rule in dune creates the files old,
    bd/T.v and bd/T.w2 (a symbolic link to T.v), and checks that this file is intact, that
    nothing was written for the command that failed, and that the other files were
    overwritten. *)
From CertiRocq.Plugin Require Import CertiRocq.

Definition v := List.map (fun x => x * 2) (cons 1 (cons 2 nil)).

Fail CertiRocq Run v.

(** The commands may write again the files that this process wrote *)

Definition w := v.

CertiRocq Run w.
CertiRocq Run w.

(** --output names the files: old is overwritten *)

CertiRocq Run --output "old" w.

(** In a build directory that is given, the commands overwrite the files under it... *)

CertiRocq Run --build-dir "bd" --output "T.v" w.

(** ... but not the files out of it: bd/T.w2 is a symbolic link to this file *)

Definition w2 := v.

Fail CertiRocq Run --build-dir "bd" w2.
