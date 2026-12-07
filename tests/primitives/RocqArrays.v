(* Rocq's tests of primitive arrays (test-suite/primitive/arrays of Rocq,
   292465f171), ported by hand: import_rocq_tests.py does not apply to them,
   as their checks are about local definitions ([Definition fooN := (eq_refl :
   x = y)]) and about reduction strategies. Each of Rocq's files is a module
   here, and each of its checks a check [chk x y], named after its place in
   Rocq's file (arrays/get.v:10), as in Suites.v. The checks of the normal
   forms of stuck or under-applied primitives (their [check_const_eq]) become
   checks of the same terms, applied: the functions to arrays, the primitives
   once passed as closures.

   Not ported: nested.v, about the guard checker on recursion through arrays,
   whose functions return [False], and univs.v, about universes. *)

From Corelib Require Import PrimInt63 PrimArray.
From CertiRocq.Tests.Primitives Require Import Checks.
From Corelib Require Import (notations) PrimString.

Open Scope array_scope.

(* Calls [f] with [x] and [y], through a closure: [f] is a value here *)
Definition app2 {A B C} (f : A -> B -> C) (x : A) (y : B) : C := f x y.
Definition app3 {A B C D} (f : A -> B -> C -> D) (x : A) (y : B) (z : C) : D := f x y z.

(* Whether the [n] first elements of [a] and [b], their lengths and their
   default values are equal: [eq_refl : a = b] of Rocq's tests, for arrays of
   length at most [n] *)
Fixpoint elements_eqb {A} {E : Eqb A} (n : nat) (i : int) (a b : array A) : bool :=
  match n with
  | O => true
  | S n =>
    if PrimInt63.ltb i (PrimArray.length a) then
      andb (eqb_of a.[i] b.[i]) (elements_eqb n (PrimInt63.add i 1%uint63) a b)
    else true
  end.

Definition arrays_eqb {A} {E : Eqb A} (n : nat) (a b : array A) : bool :=
  andb (PrimInt63.eqb (PrimArray.length a) (PrimArray.length b))
       (andb (eqb_of (default a) (default b)) (elements_eqb n 0%uint63 a b)).

Module Get.
  Definition t : array nat := [| 1; 3; 2 | 4 |].
  Definition t2 : array nat := [| 1 + 3 | 5 |].
  Definition t3 : array (nat -> nat) := [| fun x => x | fun x => O |].
  Definition stuck_get := (fun A (t : array A) => t.[0]).

  Definition checks : list check := (
    ("arrays/get.v:10"%pstring, chk t.[0] 1) ::
    ("arrays/get.v:18"%pstring, chk t.[2] 2) ::
    ("arrays/get.v:26"%pstring, chk t.[99] 4) ::
    (* x5 of get.v:27, at index 4 *)
    ("arrays/get.v:27"%pstring, chk t.[4] 4) ::
    ("arrays/get.v:36"%pstring, chk t2.[0] 4) ::
    ("arrays/get.v:46"%pstring, chk (t3.[0] 2) 2) ::
    (* The default value of t3, out of bounds *)
    ("arrays/get.v:45 default"%pstring, chk (t3.[1] 2) 0) ::
    (* The stuck get, applied *)
    ("arrays/get.v:70"%pstring, chk (stuck_get nat t) 1) ::
    (* The under-applied get, as a closure *)
    ("arrays/get.v:83"%pstring, chk (app2 (@PrimArray.get nat) t 1%uint63) 3) ::
    nil)%list.
End Get.

Module Set_.
  Definition t : array nat := [| 1; 3; 2 | 4 |].
  Definition t' : array nat := t.[1 <- 5].
  Definition stuck_set := (fun A (t : array A) v => t.[1 <- v]).
  Definition accu_set := (fun v => t.[1 <- v]).

  Definition checks : list check := (
    ("arrays/set.v:8"%pstring, chk t'.[1] 5) ::
    ("arrays/set.v:16"%pstring, chk t.[1] 3) ::
    (* The stuck set, applied *)
    ("arrays/set.v:40"%pstring, chk (stuck_set nat t 7).[1] 7) ::
    ("arrays/set.v:40 persistent"%pstring, chk t.[1] 3) ::
    (* The set with an accumulator: [fun v => [| 1; v; 2 | 4 |]] *)
    ("arrays/set.v:53"%pstring,
      chk (arrays_eqb 3 (accu_set 8) [| 1; 8; 2 | 4 |]) true) ::
    (* The under-applied set, as a closure *)
    ("arrays/set.v:66"%pstring,
      chk (app3 (@PrimArray.set nat) t 2%uint63 9).[2] 9) ::
    ("arrays/set.v:66 persistent"%pstring, chk t.[2] 2) ::
    nil)%list.
End Set_.

Module Copy.
  Definition t : array nat := [| 1; 5; 2 | 4 |].
  Definition t' : array nat := PrimArray.copy t.

  Definition checks : list check := (
    ("arrays/copy.v:8"%pstring, chk t'.[1] 5) ::
    ("arrays/copy.v:16"%pstring, chk t.[1] 5) ::
    nil)%list.
End Copy.

Module Default.
  Definition t : array nat := [| 1; 3; 2 | 4 |].

  Definition checks : list check := (
    ("arrays/default.v:4"%pstring, chk (default t) 4) ::
    nil)%list.
End Default.

Module Length.
  Definition t : array nat := [| 1; 3; 2 | 4 |]%nat.

  Definition checks : list check := (
    ("arrays/length.v:6"%pstring, chk (PrimArray.length t) 3%uint63) ::
    nil)%list.
End Length.

Module Make.
  Definition t1 : array nat := [| 3; 3; 3; 3 | 3 |].
  Definition t2 := PrimArray.make 4 3.

  Definition checks : list check := (
    ("arrays/make.v:8"%pstring, chk (arrays_eqb 4 t1 t2) true) ::
    (* The under-applied make (partial1-3), as a closure *)
    ("arrays/make.v:17"%pstring,
      chk (arrays_eqb 4 (app2 (@PrimArray.make nat) 4%uint63 3) t1) true) ::
    nil)%list.
End Make.

Module MaxLength.
  Definition max_length := 4194303%uint63.

  Definition checks : list check := (
    ("arrays/max_length.v:7"%pstring, chk PrimArray.max_length max_length) ::
    nil)%list.
End MaxLength.

Module Literal.
  Definition t1 : array nat := [| 3; 3; 3; 3 | 3 |].
  (* A literal of types: its elements are erased *)
  Definition t2 := [|Type|Type|].

  Definition checks : list check := (
    ("arrays/literal.v:5"%pstring, chk t1.[3] 3) ::
    ("arrays/literal.v:5 length"%pstring, chk (PrimArray.length t1) 4%uint63) ::
    ("arrays/literal.v:6"%pstring, chk (PrimArray.length t2) 1%uint63) ::
    nil)%list.
End Literal.

Definition checks : list check :=
  concat (Get.checks :: Set_.checks :: Copy.checks :: Default.checks ::
          Length.checks :: Make.checks :: MaxLength.checks :: Literal.checks :: nil)%list.

Goal failures checks = nil.
Proof. vm_compute. reflexivity. Qed.
