(* The checks of the tests of the primitive integers, floats and strings: a
   check is a pair of a name and of a boolean, [chk x y], which tells whether
   [x] and [y] are equal, as [eq_refl : x = y] in Rocq's test-suite. The
   programs compiled by CertiRocq compute the checks; they must all be
   true. *)

From Corelib Require Import PrimInt63 PrimFloat PrimString FloatClass.
From Corelib Require Import Numbers.Cyclic.Int63.CarryType.

Class Eqb (A : Type) := eqb_of : A -> A -> bool.

Definition chk {A} {E : Eqb A} (x y : A) : bool := eqb_of x y.

Definition bool_eqb (x y : bool) : bool :=
  if x then y else negb y.

#[export] Instance Eqb_bool : Eqb bool := bool_eqb.

#[export] Instance Eqb_int : Eqb int := PrimInt63.eqb.

#[export] Instance Eqb_nat : Eqb nat := Nat.eqb.

#[export] Instance Eqb_comparison : Eqb comparison := fun x y =>
  match x, y with
  | Eq, Eq | Lt, Lt | Gt, Gt => true
  | _, _ => false
  end.

#[export] Instance Eqb_carry {A} {E : Eqb A} : Eqb (carry A) := fun x y =>
  match x, y with
  | C0 x, C0 y | C1 x, C1 y => eqb_of x y
  | _, _ => false
  end.

#[export] Instance Eqb_prod {A B} {EA : Eqb A} {EB : Eqb B} : Eqb (A * B) :=
  fun x y => andb (eqb_of (fst x) (fst y)) (eqb_of (snd x) (snd y)).

#[export] Instance Eqb_float_class : Eqb float_class := fun x y =>
  match x, y with
  | PNormal, PNormal | NNormal, NNormal | PSubn, PSubn | NSubn, NSubn
  | PZero, PZero | NZero, NZero | PInf, PInf | NInf, NInf | NaN, NaN => true
  | _, _ => false
  end.

(* As Rocq's conversion of floats: NaNs are equal, 0 and -0 are not. *)
#[export] Instance Eqb_float : Eqb float := fun x y =>
  match classify x, classify y with
  | NaN, NaN => true
  | PZero, PZero | NZero, NZero => true
  | (NaN | PZero | NZero), _ | _, (NaN | PZero | NZero) => false
  | _, _ => PrimFloat.eqb x y
  end.

#[export] Instance Eqb_float_comparison : Eqb float_comparison := fun x y =>
  match x, y with
  | FEq, FEq | FLt, FLt | FGt, FGt | FNotComparable, FNotComparable => true
  | _, _ => false
  end.

#[export] Instance Eqb_string : Eqb string := fun x y =>
  match PrimString.compare x y with Eq => true | _ => false end.

Definition check : Type := string * bool.

(* The names of the checks that do not hold *)
Fixpoint failures (l : list check) : list string :=
  match l with
  | nil => nil
  | cons (name, b) l => if b then failures l else cons name (failures l)
  end.

Fixpoint count {A} (l : list A) : int :=
  match l with
  | nil => 0
  | cons _ l => PrimInt63.add 1 (count l)
  end.

Fixpoint concat {A} (l : list (list A)) : list A :=
  match l with
  | nil => nil
  | cons x l => app x (concat l)
  end.

(* What a test program computes: the number of its checks and the names of
   those that do not hold. *)
Definition run (l : list (list check)) : int * list string :=
  let l := concat l in (count l, failures l).
