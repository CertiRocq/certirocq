(* The reproductions of CertiRocq issues #186, #187 and #188 (by
   Ode-to-a-Nightingale), as checks. *)

From Corelib Require Import PrimInt63 PrimFloat FloatOps BinNums.
From CertiRocq.Tests.Primitives Require Import Checks.
From Corelib Require Import (notations) PrimString.

Open Scope uint63_scope.

(* #186: PrimFloat.ldshiftexp, compare and of_uint63, PrimInt63.leb, ltb
   (on arguments >= 2^62) and compares *)
Definition issue186 : list check := (
  ("issue186:ldshiftexp 1 2104"%pstring,
   chk (ldshiftexp 1 2104) 8%float) ::
  ("issue186:ldshiftexp 1 2098"%pstring,
   chk (ldshiftexp 1 2098) 0.125%float) ::
  ("issue186:Z.ldexp 1 3"%pstring,
   chk (Z.ldexp 1 (Zpos (xI xH))) 8%float) ::
  ("issue186:ulp 1"%pstring, chk (ulp 1) 0x1p-52%float) ::
  ("issue186:compare 2 1"%pstring, chk (PrimFloat.compare 2 1) FGt) ::
  ("issue186:compare 1 2"%pstring, chk (PrimFloat.compare 1 2) FLt) ::
  ("issue186:of_uint63 2^62"%pstring,
   chk (of_uint63 4611686018427387904) 0x1p62%float) ::
  ("issue186:of_uint63 max_int"%pstring,
   chk (of_uint63 9223372036854775807) 0x1p63%float) ::
  ("issue186:leb 2^62 1"%pstring,
   chk (PrimInt63.leb 4611686018427387904 1) false) ::
  ("issue186:ltb 1 2^62"%pstring,
   chk (PrimInt63.ltb 1 4611686018427387904) true) ::
  ("issue186:compares max_int 0"%pstring,
   chk (PrimInt63.compares 9223372036854775807 0) Lt) ::
  ("issue186:compare max_int 0"%pstring,
   chk (PrimInt63.compare 9223372036854775807 0) Gt) ::
  ("issue186:frshiftexp 8"%pstring,
   chk (frshiftexp 8) (0.5%float, 2105)) ::
  ("issue186:ltb 2 1"%pstring, chk (PrimFloat.ltb 2 1) false) ::
  ("issue186:of_uint63 3"%pstring, chk (of_uint63 3) 3%float) ::
  nil)%list.

(* #187: PrimString, as the plugin's pstring_of_string (PrimString.v) builds
   strings *)
Fixpoint of_bytes (l : list int) : PrimString.string :=
  match l with
  | nil => ""%pstring
  | cons b l => PrimString.cat (PrimString.make 1 b) (of_bytes l)
  end.

Definition hi : PrimString.string := of_bytes (104 :: 105 :: nil)%list.

Definition issue187 : list check := (
  ("issue187:length hi"%pstring, chk (PrimString.length hi) 2) ::
  ("issue187:get hi 0"%pstring, chk (PrimString.get hi 0) 104) ::
  ("issue187:get hi 1"%pstring, chk (PrimString.get hi 1) 105) ::
  ("issue187:length (make 1 104)"%pstring,
   chk (PrimString.length (PrimString.make 1 104)) 1) ::
  ("issue187:get (make 1 104) 0"%pstring,
   chk (PrimString.get (PrimString.make 1 104) 0) 104) ::
  ("issue187:compare abc abd"%pstring,
   chk (PrimString.compare "abc" "abd") Lt) ::
  ("issue187:compare a bb"%pstring, chk (PrimString.compare "a" "bb") Lt) ::
  ("issue187:compare bb a"%pstring, chk (PrimString.compare "bb" "a") Gt) ::
  ("issue187:max_length"%pstring, chk PrimString.max_length 16777211) ::
  ("issue187:length hello"%pstring, chk (PrimString.length "hello") 5) ::
  ("issue187:get hello 1"%pstring, chk (PrimString.get "hello" 1) 101) ::
  ("issue187:get hello 1000000"%pstring,
   chk (PrimString.get "hello" 1000000) 0) ::
  nil)%list.

(* #188: the booleans the primitives return, in a match. The vanilla plugin
   gives the opposite results when it does not export Loader's mapping of
   [bool]. *)
Definition b2i (b : bool) : int := if b then 1 else 0.

Definition issue188 : list check := (
  ("issue188:eqb 1 1"%pstring, chk (b2i (PrimInt63.eqb 1 1)) 1) ::
  ("issue188:ltb 2 1"%pstring, chk (b2i (PrimInt63.ltb 2 1)) 0) ::
  ("issue188:leb 1 2"%pstring, chk (b2i (PrimInt63.leb 1 2)) 1) ::
  ("issue188:float eqb 1 1"%pstring, chk (b2i (PrimFloat.eqb 1 1)) 1) ::
  ("issue188:float ltb 2 1"%pstring, chk (b2i (PrimFloat.ltb 2 1)) 0) ::
  ("issue188:true"%pstring, chk (b2i true) 1) ::
  nil)%list.

Definition checks : list (list check) :=
  (issue186 :: issue187 :: issue188 :: nil)%list.

Goal failures (concat checks) = nil.
Proof. vm_compute. reflexivity. Qed.
