(* The primitives that allocate, in programs that allocate enough to
   collect several times: some collections happen in the primitives, which
   must keep their arguments (and what they allocated) alive. *)

From Corelib Require Import PrimInt63 PrimFloat.
From CertiRocq.Tests.Primitives Require Import Checks.
From Corelib Require Import (notations) PrimString.

Open Scope uint63_scope.
Open Scope pstring_scope.

(* A string of 2 * n bytes "abab...", built by n concatenations: the
   strings concatenated are allocated in the nursery. *)
Fixpoint build (n : nat) (s : PrimString.string) : PrimString.string :=
  match n with
  | O => s
  | S n => build n (PrimString.cat s "ab")
  end.

Definition long := build 4000 "".

(* Its substrings of length 2 *)
Fixpoint subs (n : nat) (i : int) (acc : bool) : bool :=
  match n with
  | O => acc
  | S n =>
    subs n (PrimInt63.add i 2)
      (andb acc (chk (PrimString.sub long i 2) "ab"))
  end.

(* make, then get *)
Fixpoint makes (n : nat) (i : int) (acc : int) : int :=
  match n with
  | O => acc
  | S n =>
    makes n (PrimInt63.add i 1)
      (PrimInt63.add acc (PrimString.get (PrimString.make 300 i) 299))
  end.

(* frshiftexp allocates a float, then a pair, ldshiftexp a float *)
Fixpoint frs (n : nat) (x : float) (acc : bool) : bool :=
  match n with
  | O => acc
  | S n =>
    let (m, e) := frshiftexp x in
    frs n (x * 1.5)%float (andb acc (chk (ldshiftexp m e) x))
  end.

(* mulc and diveucl allocate pairs *)
Fixpoint muls (n : nat) (x : int) (acc : int) : int :=
  match n with
  | O => acc
  | S n =>
    let (h, l) := mulc x x in
    let (q, r) := diveucl l 1000003 in
    muls n (PrimInt63.add x 7919)
      (PrimInt63.add acc (PrimInt63.add h (PrimInt63.add q r)))
  end.

Definition checks : list (list check) := ((
  ("gc:length long"%pstring, chk (PrimString.length long) 8000) ::
  ("gc:get long 7998"%pstring, chk (PrimString.get long 7998) 97) ::
  ("gc:get long 7999"%pstring, chk (PrimString.get long 7999) 98) ::
  ("gc:sub long"%pstring, chk (subs 4000 0 true) true) ::
  ("gc:make"%pstring, chk (makes (5 * 4000) 0 0) 2546416) ::
  ("gc:frshiftexp"%pstring, chk (frs (5 * 4000) 1 true) true) ::
  ("gc:mulc"%pstring,
   chk (muls (5 * 4000) 4611686018427387904 0) 168808772463576) ::
  nil) :: nil)%list.

Goal failures (concat checks) = nil.
Proof. vm_compute. reflexivity. Qed.
