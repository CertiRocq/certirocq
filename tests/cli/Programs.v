(* Small programs of the benchmarks (tests/programs/tests.v), for the tests of the
   certirocq command (run.sh) *)

From Stdlib Require Import List.
Import ListNotations.

(* Demo 1 *)
Definition demo1 := List.app (List.repeat true 5) (List.repeat false 3).

(* Demo 2 *)
Fixpoint repeat2 {A : Type} (x y : A) (n : nat) :=
  match n with
  | 0 => []
  | S n => x :: y :: repeat2 x y n
  end.

Definition demo2 := List.map negb (repeat2 true false 3).

(* List sum *)
Definition list_sum := List.fold_left plus (List.repeat 1 100) 0.

(* Clos *)
Fixpoint loop_add n (f : unit -> nat) : nat :=
  match n with
  | 0 => f tt
  | S n => f tt + loop_add n f
  end.

Definition clos_loop (u : unit) : nat :=
  (fix list_add k1 k2 k3 l : nat :=
     match l with
     | [] => 0
     | x :: xs =>
       let clos z := k1 + k2 + k3 + z in
       (clos x) + list_add k1 k2 k3 xs
     end) 0 0 0 (List.repeat 0 1).

Definition clos := loop_add 1 clos_loop.

(* Rec Clos *)
Definition addxy (x y w : nat) (l : list nat) :=
  let f := (fix aux l :=
     match l with
     | [] => []
     | z :: zs => (z + x + y + w) :: aux zs
     end) in
  f l.

Definition rec_clos := addxy 1 2 3 (List.repeat 0 4).

(* Rec Clos 2 *)
Definition intxy (x y w : nat) (l : list nat) :=
  let f := (fix aux l acc :=
     match l with
     | [] => acc
     | z :: zs => aux zs (z :: x :: y :: w :: acc)
     end) in
  f l [].

Definition rec_clos2 := intxy 1 2 3 (List.repeat 0 2).

(* A universe polymorphic program: the verified quotation (--quoting verified) gives it
   an instance of its own *)
#[universes(polymorphic)]
Definition poly_pair@{u} {A : Type@{u}} (x y : A) : list A := [x; y].
#[universes(polymorphic)]
Definition poly_demo@{u} : list bool := poly_pair@{u} true false ++ demo2.

(* The definition that certirocq compile compiles by default *)
Definition main := list_sum.
