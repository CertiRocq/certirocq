From CertiRocq.Plugin Require Import CertiRocq.

Inductive empty : Type := .
Inductive singleton : Type := Single.
Inductive erased : Prop := Erased.

Inductive D : Set := K : bool -> D.
Inductive N : Set := Wrap : nat -> N.
Inductive P (A : Type) : Type := Pack : A -> P A.
Definition f (d : D) : bool := match d with K b => negb b end.
CertiRocq Compile --output "f_anf" f.
CertiRocq Compile --cps --output "f_cps" f.
CertiRocq Compile --c-args 0 --output "f_anf0" f.
CertiRocq Compile --c-args 1 --output "f_anf1" f.
CertiRocq Compile --cps --c-args 0 --output "f_cps0" f.
CertiRocq Compile --cps --c-args 1 --output "f_cps1" f.
CertiRocq Compile --cps --c-args 3 --output "f_cps3" f.

Inductive even : Type := E0 | ES (o : odd)
with odd : Type := OS (e : even) | OX (b : bool) (e : even).
Inductive tr (A : Type) : Type := TL | TN (x : A) (f : forest A)
with forest (A : Type) : Type := FN | FC (t : tr A) (f : forest A).
Inductive ntree (A : Type) : Type := NL (a : A) | NB (ks : list (ntree A * nat)).
Inductive L : Type := K0 | K1 (x := 3) | K2 (n : nat) (y := S n) (b : bool) | K3.
Inductive ix : bool -> Type := IT : nat -> ix true | IF : ix false.
(* An indexed family, as Stdlib's Vector.t *)
Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : A -> forall n, vec A n -> vec A (S n).
Inductive w : Type := W (i : ix true) (v : vec bool 1)
  (l : list (list bool)) (o : option (nat * bool)).
CertiRocq Generate Glue --output "glue_anf"
  [ bool, nat, D, N, P, empty, singleton, erased,
    even, L, ix, vec, list, prod, option, tr, ntree, w ].
CertiRocq Generate Glue --cps --output "glue_cps"
  [ bool, nat, D, N, P, empty, singleton, erased,
    even, L, ix, vec, list, prod, option, tr, ntree, w ].

CertiRocq Generate Glue --c-args 0 --output "glue_anf0"
  [ bool, nat, D, N, P, empty, singleton, erased ].
CertiRocq Generate Glue --c-args 1 --output "glue_anf1"
  [ bool, nat, D, N, P, empty, singleton, erased ].
CertiRocq Generate Glue --cps --c-args 0 --output "glue_cps0"
  [ bool, nat, D, N, P, empty, singleton, erased ].
CertiRocq Generate Glue --cps --c-args 1 --output "glue_cps1"
  [ bool, nat, D, N, P, empty, singleton, erased ].
CertiRocq Generate Glue --cps --c-args 3 --output "glue_cps3"
  [ bool, nat, D, N, P, empty, singleton, erased ].
