(* Stress tests of the programs in monadic style, for the optimisations of the calls
   through instances (instance specialization, the inlining of the specialized methods,
   the λ□ simplifications that follow): loops of many binds in the monad of the passes of
   the compiler, CertiRocq.Common.compM, an error monad over a reader and state monad.

   The states are primitive integers, whose operations are single instructions, so that the
   time goes to the monadic code (with N, its arithmetic took most of it). Each test is a
   definition of type int. bench.sh stress compiles it, runs the executable,
   and reports the time that it prints (see stress.txt).

   The generated C calls the continuation of a bind as a C function: unless the C compiler
   makes these tail calls jumps, a monadic loop takes a frame of the C stack per step. So
   each test runs a monadic loop of a moderate length many times (100000 steps of the
   counter fit in the 64 MB stack of the benchmarks, 20000 of the chain). The lists of
   mapM are short too: the garbage collector scans the whole stack at each collection, so
   a deep recursion makes it slow. Each run starts from another state, so that the lifting
   of closed constants does not compute the run once. *)

From Stdlib Require Import NArith List Uint63.
From ExtLib Require Import Monads.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.

Import MonadNotation ListNotations.
Open Scope monad.
Open Scope bs_scope.
Open Scope uint63_scope.

(* The natural number [n], built with a recursion of depth [log n] (N.to_nat recurses as
   deep as [n], in its additions) *)
Definition fuel (n : N) : nat := N.iter n S 0%nat.

(* Runs [m] with the reader [r] and the state [w], and returns the final state, or 0 when
   [m] fails *)
Definition final_state {R A} (m : compM R int A) (r : R) (w : int) : int :=
  match runState m r w with
  | (Ret _, w') => w'
  | (Err _, _) => 0
  end.

(* The sum of [run i] for the [k] runs [i] *)
Fixpoint repeat (k : nat) (run : int -> int) (i acc : int) : int :=
  match k with
  | 0%nat => acc
  | S k => repeat k run (i + 1) (acc + run i)
  end.

(* A counter: two binds per step, get and put *)
Fixpoint count (n : nat) : compM unit int unit :=
  match n with
  | 0%nat => ret tt
  | S n => x <- get ;; put (x + 1) ;; count n
  end.

Definition counter : int :=
  let n := fuel 100000 in
  repeat 100 (fun i => final_state (count n) tt i) 0 0.

(* Fresh names, as the passes of the compiler make them: the reader is the step of the
   names, the state the next name *)
Definition fresh : compM int int int :=
  n <- get ;; k <- ask ;; put (n + k) ;; ret n.

Inductive tree := Leaf | Node (l : tree) (x : int) (r : tree).

Fixpoint full (d : nat) : tree :=
  match d with
  | 0%nat => Leaf
  | S d => let t := full d in Node t 0 t
  end.

(* Renames the nodes of a tree with fresh names, and fails on a node that already has one *)
Fixpoint relabel (t : tree) : compM int int tree :=
  match t with
  | Leaf => ret Leaf
  | Node l x r =>
    if x =? 0 then
      l' <- relabel l ;;
      y <- fresh ;;
      r' <- relabel r ;;
      ret (Node l' y r')
    else failwith "named"
  end.

(* 2^16 nodes, 100 times *)
Definition relabel_tree : int :=
  let t := full 16 in
  repeat 100 (fun i => final_state (relabel t) 1 i) 0 0.

(* mapM, with a check of each element that can fail, on a list of 5000 elements (mapM
   recurses as deep as its list is long) *)
Definition check (x : int) : compM unit int int :=
  if x <? 1 then failwith "zero"
  else w <- get ;; put (w + x) ;; ret (2 * x).

Fixpoint numbers (n : nat) (i : int) (acc : list int) : list int :=
  match n with
  | 0%nat => acc
  | S n => numbers n (i - 1) (i :: acc)
  end.

Definition map_check : int :=
  let l := numbers (fuel 5000) 5000 [] in
  repeat 400 (fun i => final_state (mapM check l) tt i) 0 0.

(* A long chain of binds in one function: the reader, the state, a local reader, and a
   test that can fail *)
Fixpoint chain (n : nat) : compM int int unit :=
  match n with
  | 0%nat => ret tt
  | S n =>
    a <- ask ;;
    w <- get ;;
    b <- local _ _ (fun r => r + 1) ask ;;
    put (w + a + b) ;;
    c <- get ;;
    if c =? 0 then failwith "zero"
    else
      d <- fresh ;;
      put ((c + d) land 1048575) ;;
      chain n
  end.

Definition long_chain : int :=
  let n := fuel 20000 in
  repeat 100 (fun i => final_state (chain n) 1 i) 0 0.
