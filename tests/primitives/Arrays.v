(* Primitive arrays (runtime/prim_array.c, plugins/plugin/PrimArray.v): their
   literals, built by the generated code, and their operations. Only the
   CertiRocq plugin supports them, not the vanilla plugin. *)

From Corelib Require Import PrimInt63 PrimArray.
From CertiRocq.Tests.Primitives Require Import Checks.
From Corelib Require Import (notations) PrimString.

Open Scope uint63_scope.
Open Scope pstring_scope.

(* A literal of closed values *)
Definition a3 : array int := [| 10; 20; 30 | 0 : int |].

(* A literal whose elements are computed, in a function: they are bound to
   variables first *)
Definition around (x : int) : array int := [| PrimInt63.sub x 1; x; PrimInt63.add x 1 | x : int |].

(* Literals of heap values: strings, functions, arrays *)
Definition strs : array PrimString.string := [| "ab"; "cd" | "" : PrimString.string |].
Definition funs : array (int -> int) :=
  [| (fun x => PrimInt63.add x 1); (fun x => PrimInt63.mul x 2) | (fun x => x) : int -> int |].
Definition nested : array (array int) := [| a3; around 100 | [| | 7 : int |] : array int |].

Definition empty : array int := [| | 5 : int |].

(* Persistence: [set] leaves its argument unchanged *)
Definition a3' := a3.[1 <- 42].

(* An array built by n sets, which allocate: it collects *)
Fixpoint fill (n : nat) (i : int) (a : array int) : array int :=
  match n with
  | O => a
  | S n => fill n (PrimInt63.add i 1) a.[i <- PrimInt63.mul i i]
  end.

Definition big := fill 500 0 (make 500 0).

(* The sum of the elements of [big], from the last *)
Fixpoint sum (n : nat) (i : int) (acc : int) : int :=
  match n with
  | O => acc
  | S n => sum n (PrimInt63.add i 1) (PrimInt63.add acc big.[i])
  end.

(* Rerooting: [fresh] is the first version, [filled] the 500th; reading one
   then the other moves the store across the 500 diffs, back and forth *)
Definition fresh := make 500 0.
Definition filled := fill 500 0 fresh.

(* Branching: two sets on the same version *)
Definition base := make 3 0.
Definition br_left := base.[0 <- 1].
Definition br_right := base.[1 <- 2].

(* Copy on write: sets on a literal leave it unchanged, each time *)
Definition lit_a := a3.[0 <- 5].
Definition lit_b := a3.[1 <- 6].

(* A copy is independent of its source *)
Definition copied := (copy filled).[0 <- 77].

(* The write barrier: [churn n i a] sets the cell [i mod 100] of [a] to a new
   array [| i | i |] (a fresh, young block), n times. The collections promote
   the store, which then points to younger blocks; and reading [orig] at the
   end reroots across 20000 diffs, which collects too. *)
Definition orig := make 100 (make 1 0).
Fixpoint churn (n : nat) (i : int) (a : array (array int)) : array (array int) :=
  match n with
  | O => a
  | S n => churn n (PrimInt63.add i 1) a.[PrimInt63.mod i 100 <- make 1 i]
  end.
Definition churned := churn (20 * 1000) 0 orig.

(* The sum of the first n elements of the first elements of a *)
Fixpoint sum_firsts (n : nat) (i : int) (acc : int) (a : array (array int)) : int :=
  match n with
  | O => acc
  | S n => sum_firsts n (PrimInt63.add i 1) (PrimInt63.add acc a.[i].[0]) a
  end.

(* Pretenuring: arrays larger than the nursery (of 64K words) are allocated
   in an older generation, after a collection of the younger ones (issue
   #234). [huge] holds integers; [huge_boxed] the block [make 1 7], young
   until that collection, in each of its 100001 words; [huge_churned] sets
   20000 young blocks in a pretenured array, and [huge_copy] copies one. *)
Definition huge := (make 100000 0).[99999 <- 5].
Definition huge_boxed := make 100000 (make 1 7).
Definition huge_churned := churn (20 * 1000) 0 (make 100000 (make 1 0)).
Definition huge_copy := (copy huge_boxed).[3 <- make 1 8].

Definition checks : list check := (
  ("arrays:get 0"%pstring, chk a3.[0] 10) ::
  ("arrays:get 2"%pstring, chk a3.[2] 30) ::
  ("arrays:get out of bounds"%pstring, chk a3.[3] 0) ::
  ("arrays:get max_int"%pstring, chk a3.[9223372036854775807] 0) ::
  ("arrays:length"%pstring, chk (length a3) 3) ::
  ("arrays:default"%pstring, chk (default a3) 0) ::
  ("arrays:computed 0"%pstring, chk (around 5).[0] 4) ::
  ("arrays:computed 2"%pstring, chk (around 5).[2] 6) ::
  ("arrays:computed default"%pstring, chk (default (around 5)) 5) ::
  ("arrays:strings"%pstring, chk strs.[1] "cd") ::
  ("arrays:strings default"%pstring, chk strs.[2] "") ::
  ("arrays:functions"%pstring, chk (funs.[1] 21) 42) ::
  ("arrays:functions default"%pstring, chk (funs.[5] 21) 21) ::
  ("arrays:nested"%pstring, chk nested.[1].[2] 101) ::
  ("arrays:nested default"%pstring, chk nested.[2].[0] 7) ::
  ("arrays:empty length"%pstring, chk (length empty) 0) ::
  ("arrays:empty get"%pstring, chk empty.[0] 5) ::
  ("arrays:set"%pstring, chk a3'.[1] 42) ::
  ("arrays:set persistent"%pstring, chk a3.[1] 20) ::
  ("arrays:set length"%pstring, chk (length a3') 3) ::
  ("arrays:set out of bounds"%pstring, chk (a3.[3 <- 1]).[3] 0) ::
  ("arrays:set default"%pstring, chk (default a3') 0) ::
  ("arrays:make length"%pstring, chk (length (make 5 7)) 5) ::
  ("arrays:make get"%pstring, chk (make 5 7).[4] 7) ::
  ("arrays:make get out of bounds"%pstring, chk (make 5 7).[5] 7) ::
  ("arrays:copy"%pstring, chk (copy a3).[2] 30) ::
  ("arrays:copy length"%pstring, chk (length (copy a3)) 3) ::
  ("arrays:max_length"%pstring, chk max_length 4194303) ::
  ("arrays:fill"%pstring, chk big.[499] 249001) ::
  ("arrays:sum"%pstring, chk (sum 500 0 0) 41541750) ::
  ("arrays:reroot new"%pstring, chk filled.[499] 249001) ::
  ("arrays:reroot old"%pstring, chk fresh.[499] 0) ::
  ("arrays:reroot new again"%pstring, chk filled.[10] 100) ::
  ("arrays:reroot old again"%pstring, chk fresh.[10] 0) ::
  ("arrays:reroot length"%pstring, chk (length fresh) 500) ::
  ("arrays:branch left"%pstring, chk (br_left.[0], br_left.[1]) (1, 0)) ::
  ("arrays:branch right"%pstring, chk (br_right.[0], br_right.[1]) (0, 2)) ::
  ("arrays:branch base"%pstring, chk (base.[0], base.[1]) (0, 0)) ::
  ("arrays:literal set"%pstring, chk (lit_a.[0], lit_b.[1]) (5, 6)) ::
  ("arrays:literal set other"%pstring, chk (lit_a.[1], lit_b.[0]) (20, 10)) ::
  ("arrays:literal unchanged"%pstring, chk (a3.[0], a3.[1]) (10, 20)) ::
  ("arrays:copy set"%pstring, chk (copied.[0], filled.[0], copied.[499]) (77, 0, 249001)) ::
  ("arrays:barrier new"%pstring, chk (sum_firsts 100 0 0 churned) 1994950) ::
  ("arrays:barrier old"%pstring, chk (sum_firsts 100 0 0 orig) 0) ::
  ("arrays:barrier new again"%pstring, chk churned.[99].[0] 19999) ::
  ("arrays:huge length"%pstring, chk (length huge) 100000) ::
  ("arrays:huge get"%pstring, chk (huge.[99999], huge.[0], huge.[100000]) (5, 0, 0)) ::
  ("arrays:huge boxed"%pstring, chk (huge_boxed.[0].[0], huge_boxed.[99999].[0]) (7, 7)) ::
  ("arrays:huge boxed default"%pstring, chk (default huge_boxed).[0] 7) ::
  ("arrays:huge churned"%pstring, chk (sum_firsts 100 0 0 huge_churned) 1994950) ::
  ("arrays:huge churned rest"%pstring, chk huge_churned.[99999].[0] 0) ::
  ("arrays:huge copy"%pstring, chk (huge_copy.[3].[0], huge_copy.[4].[0], huge_boxed.[3].[0]) (8, 7, 7)) ::
  nil)%list.

Goal failures checks = nil.
Proof. vm_compute. reflexivity. Qed.
