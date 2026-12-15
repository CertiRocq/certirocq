(* Tests of CertiRocq Eval: the values that it reads back, and its options. dune compiles
   this file with each plugin (-rifrom). The examples check the values that certirocq_eval
   reads back; dune compares the values that CertiRocq Eval prints with
   readback.expected. *)

From Corelib Require Import PrimInt63.
Set CertiRocq Build Directory "_build".
Set Warnings "-primitive-turned-into-axiom".

Ltac read_back c := certirocq_eval (let x := c in x) (fun v => exact v).
Notation "'ReadBack' c" := ltac:(read_back c) (at level 0, c at level 200, only parsing).

(* Constructors reordered by a permutation that is not its own inverse (#264) *)
Inductive col := R | G | B.
Inductive sh := Sq (n : nat) | Pt | Ci (b : bool) (n : nat) | Em.
CertiRocq Extract Inductives [ col => "col" [ 2 0 1 ], sh => "sh" [ 1 2 3 0 ] ].
Example reordered :
  (ReadBack (R, G, B, Sq 3, Pt, Ci true 4, Em)) = (R, G, B, Sq 3, Pt, Ci true 4, Em) := eq_refl.

(* let binders in constructors (#265) *)
Inductive L := K0 | K1 (x := 3) | K2 (n : nat) (y := S n) (b : bool) | K3.
Example lets : (ReadBack (K0, K1, K2 5 true, K3)) = (K0, K1, K2 5 true, K3) := eq_refl.

(* Fields whose types depend on earlier fields (#263) *)
Inductive box (n : nat) := Box (x : bool) (y : nat).
Arguments Box {n}.
Record dep := { len : nat; items : box len; flag : bool }.
Example dependent :
  (ReadBack (existT box 3 (@Box 3 true 0), {| len := 7; items := @Box 7 false 1; flag := true |})) =
  (existT box 3 (@Box 3 true 0), {| len := 7; items := @Box 7 false 1; flag := true |}) := eq_refl.

(* Constructors of one argument, unboxed (#267) *)
Record wrap := { unwrap : nat }.
Inductive DB := KB (b : bool).
Inductive DL := KL (l : list nat).
Inductive DO := KO (o : option nat).
Example unboxed :
  (ReadBack ({| unwrap := 3 |}, KB true, KL (cons 1 (cons 2 nil)), KO None)) =
  ({| unwrap := 3 |}, KB true, KL (cons 1 (cons 2 nil)), KO None) := eq_refl.

(* A constructor registered with Unbox Constructors (#282): the value of ULeaf n is n
   itself when n is an integer (ULeaf 0), and a block when it is a pointer (ULeaf 2) *)
Inductive utree := ULeaf (n : nat) | UNode (l r : utree).
CertiRocq Unbox Constructors [ ULeaf ].
Example registered_unboxed :
  (ReadBack (ULeaf 0, ULeaf 2, UNode (ULeaf 0) (UNode (ULeaf 2) (ULeaf 0)))) =
  (ULeaf 0, ULeaf 2, UNode (ULeaf 0) (UNode (ULeaf 2) (ULeaf 0))) := eq_refl.

(* Proofs, erased (#266) *)
Fail Definition proof := ReadBack (I, 3).
Fail Definition sig_proof := ReadBack (exist (fun n => n = 2) 2 eq_refl).

(* Inductives remapped to constants (#268): their mappings are typechecked, and their
   values are read back only by a readback function, which this one has not *)
Inductive num := Zero | Succ (n : num).
Definition num_Zero : int := 0%uint63.
Definition num_Succ (n : int) : int := PrimInt63.add n 1%uint63.
(* Not an eliminator: its result is not polymorphic *)
Definition num_elim_int (n : int) (fZ : unit -> int) (fS : int -> int) : int :=
  if PrimInt63.eqb n 0%uint63 then fZ tt else fS (PrimInt63.sub n 1%uint63).
Fail CertiRocq Extract Inductive To Constants [ num => [ int [ num_Zero num_Succ | num_elim_int ] ] ].
(* Not a constructor: Succ takes a num *)
Fail CertiRocq Extract Inductive To Constants [ num => [ int [ num_Zero num_Zero | num_elim_int ] ] ].
Definition num_elim {P : Type} (n : int) (fZ : unit -> P) (fS : int -> P) : P :=
  if PrimInt63.eqb n 0%uint63 then fZ tt else fS (PrimInt63.sub n 1%uint63).
CertiRocq Extract Inductive To Constants [ num => [ int [ num_Zero num_Succ | num_elim ] ] ].
Fail Definition remapped :=
  ltac:(certirocq_eval --allow-unverified-remappings (Succ Zero) (fun v => exact v)).
Example not_remapped : (ReadBack (Succ Zero)) = Succ Zero := eq_refl.

(* An unknown name is a user error, which Fail catches, not an anomaly (#281) *)
Fail CertiRocq Unbox Constructors [ nonexistent ].
Fail CertiRocq Extract Inductives [ nonexistent => "x" [ 0 ] ].
Fail CertiRocq Extract Inline [ nonexistent ].
Fail CertiRocq Extract Inductive To Constants [ nonexistent => [ int [ num_Zero num_Succ | num_elim ] ] ].

(* In a section, what depends on its variables, directly, through a Let or through another
   constant, is a user error, which Fail catches, not an anomaly (#278) *)
Section Sec.
  Variable n : nat.
  Let l := 5.
  Definition sec_var := n + 1.
  Definition sec_let := l + 1.
  Definition sec_indirect := sec_var.
  Definition sec_closed := 3.
  Fail CertiRocq Eval sec_var.
  Fail CertiRocq Eval sec_let.
  Fail CertiRocq Eval sec_indirect.
  Fail CertiRocq Compile sec_var.
  Fail CertiRocq Show IR sec_var.
  Fail Definition sec_term := ReadBack (n + 1).
  Example sec_closed_value : (ReadBack sec_closed) = 3 := eq_refl.
End Sec.
Example sec_ended : (ReadBack (sec_var 2, sec_indirect 4)) = (3, 5) := eq_refl.

(* Names with primes (#262) *)
Definition r' : nat := 1.
CertiRocq Eval r'.

(* Eval names its files itself *)
Fail CertiRocq Eval --output "r" r'.
Fail CertiRocq Eval --output-suffix "_s" r'.
Fail CertiRocq Eval --entry-point "r" r'.

(* The code compiled for a constant runs again only with the same registrations (#261) *)
Inductive color := Red | Green | Blue.
Definition green := Green.
CertiRocq Eval green.
CertiRocq Extract Inductives [ color => "color" [ 1 0 2 ] ].
CertiRocq Eval green.

(* Primitive arrays: literals, the blocks of their default value and elements, and the
   arrays that the operations build, references to a store or to a diff node (see
   runtime/prim_array.h) *)
From Corelib Require PrimArray.
CertiRocq Register [
  Corelib.Array.PrimArray.array => "erased",
  Corelib.Array.PrimArray.make => "prim_array_make" with tinfo,
  Corelib.Array.PrimArray.get => "prim_array_get" with tinfo,
  Corelib.Array.PrimArray.default => "prim_array_default" with tinfo,
  Corelib.Array.PrimArray.set => "prim_array_set" with tinfo,
  Corelib.Array.PrimArray.length => "prim_array_length" with tinfo
]
Include [ Library "prim_array.h" ].
Definition lit : PrimArray.array color := [| Red; Green | Blue |].
(* [set] moves the store to the new version [a1]: the older [a0] becomes a diff node to it *)
Definition persistent :=
  let a0 := PrimArray.make 3 Red in
  let a1 := PrimArray.set a0 1 Green in
  (a0, a1).
Example arrays :
  (ReadBack (lit, PrimArray.set lit 0 Blue, persistent)) =
  ([| Red; Green | Blue |], [| Blue; Green | Blue |],
   ([| Red; Red; Red | Red |], [| Red; Green; Red | Red |])) := eq_refl.

(* Typed erasure keeps the type of the elements, as untyped erasure does, and the wrappers
   drop it, also where the program does not apply an operation to it (make'), which cut
   the dearging masks (#280) *)
Ltac read_back_typed c := certirocq_eval --typed-erasure (let x := c in x) (fun v => exact v).
Notation "'ReadBackTyped' c" := ltac:(read_back_typed c) (at level 0, c at level 200, only parsing).
Definition make' := @PrimArray.make.
Example arrays_typed :
  (ReadBackTyped (PrimArray.length (PrimArray.make 5%uint63 Red), PrimArray.get lit 1%uint63,
     PrimArray.default (PrimArray.make 5%uint63 Blue), PrimArray.set lit 0%uint63 Blue,
     PrimArray.length (make' color 3%uint63 Green))) =
  (5%uint63, Green, Blue, [| Blue; Green | Blue |], 3%uint63) := eq_refl.
Example arrays_bare :
  (ReadBack (PrimArray.length (make' color 3%uint63 Green), PrimArray.get lit 1%uint63)) =
  (3%uint63, Green) := eq_refl.
