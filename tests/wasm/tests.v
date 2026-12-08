From Stdlib Require Import Arith List String Uint63 BinNat.
Require Import CertiRocq.Tests.lib.vs.
Require Import CertiRocq.Tests.lib.Binom.
Require Import CertiRocq.Tests.lib.Color.
Require Import CertiRocq.Tests.lib.sha256.
Require Import CertiRocq.Tests.lib.coind.
(* Require Import CertiRocq.Tests.lib.coqprime. Requires: opam install coq-coqprime *)
Require Import CertiRocq.Tests.lib.stack_machine.

From MetaRocq.Utils Require Import bytestring MRString.
From CertiRocq.Plugin Require Import CertiRocq.
(* The programs use primitives, which MetaRocq quotes as axioms: CertiRocq implements them *)
Set Warnings "-primitive-turned-into-axiom".

Open Scope bs.

Import ListNotations.
Import VeriStar.

CertiRocq --help.


(* Demo 1 *)

Definition demo1 := List.app (List.repeat true 500) (List.repeat false 300).

(* Demo 2 *)

Fixpoint repeat2 {A : Type} (x y : A) (n : nat) :=
  match n with
  | 0 => []
  | S n => x :: y :: repeat2 x y n
  end.

Definition demo2 := List.map negb (repeat2 true false 100).

(* Demo 3 *)

Definition demo3 := andb.

(* List sum *)

Definition list_sum := List.fold_left plus (List.repeat 1 100) 0.

(* Veristar *)

Definition vs_easy :=
  (fix loop (n : nat) (res : veristar_result) :=
     match n with
     | 0 =>
       match res with
       | Valid => true
       | _ => false
       end
     | S n =>
       let res := check_entailment example_ent in
       loop n res
     end) 100  Valid.

Definition vs_hard :=
  match vs.main_h with
  | Valid => true
  | _ => false
  end.

(* Binom *)

Definition binom := Binom.main.

(* Color *)
Definition color := Color.main.

(* Lazy factorial. Needs coinductive types *)

Definition lazy_factorial := string_of_Z (coind.lfact 150).

(* Sha *)
Definition test := "Coq is a formal proof management system. It provides a formal language to write mathematical definitions, executable algorithms and theorems together with an environment for semi-interactive development of machine-checked proofs. Typical applications include the certification of properties of programming languages (e.g. the CompCert compiler certification project, the Verified Software Toolchain for verification of C programs, or the Iris framework for concurrent separation logic), the formalization of mathematics (e.g. the full formalization of the Feit-Thompson theorem, or homotopy type theory), and teaching."%string.

Definition sha := sha256.SHA_256 (sha256.str_to_bytes test).

Definition sha_fast := sha256.SHA_256' (sha256.str_to_bytes test).


(*******************************************************************)
(* from https://github.com/AU-COBRA/coq-rust-extraction/blob/master/tests/theories/InternalFix.v *)

Fixpoint ack (n m : nat) : nat :=
  match n with
  | O => S m
  | S p => let fix ackn (m : nat) :=
            match m with
            | O => ack p 1
            | S q => ack p (ackn q)
            end
          in ackn m
  end.
Definition ack_3_9 := ack 3 9.

Fixpoint even n :=
  match n with
  | O => true
  | S m => odd m
  end
  with odd n :=
    match n with
    | O => false
    | S k => even k
    end.
Definition even_10000 := even (100 * 100).

Eval compute in "Compiling ack".
CertiRocq Compile Wasm ack_3_9.

Eval compute in "Compiling even_10000".
CertiRocq Compile Wasm even_10000.

(*******************************************************************)
Eval compute in "Compiling demo1".
CertiRocq Compile Wasm demo1.

Eval compute in "Compiling demo2".
CertiRocq Compile Wasm demo2.

Eval compute in "Compiling list_sum".
CertiRocq Compile Wasm list_sum.

Eval compute in "Compiling vs_easy".
CertiRocq Compile Wasm vs_easy.

Eval compute in "Compiling vs_hard".
CertiRocq Compile Wasm vs_hard.


Eval compute in "Compiling binom".
CertiRocq Compile Wasm binom.


Eval compute in "Compiling color".
CertiRocq Compile Wasm color.

Eval compute in "Compiling sha_fast".
CertiRocq Compile Wasm sha_fast.

(* Eval compute in "Compiling parse_wasm_module". *)
(* CertiRocq Compile Wasm --time --debug test_module. *)

Definition sm_gauss_nat :=
  let n := 1000 in
  match (s_execute' (gauss_sum_sintrs_nat n)) with
  | [ n' ] => Some (n' - (n * (n + 1))/2)
  | _ => None
  end.

Definition sm_gauss_N :=
  let n := 1000%N in
  match (s_execute' (gauss_sum_sintrs_N n)) with
  | [ n' ] => Some (n' - (n * (n + 1))/2)%N
  | _ => None
  end.

Definition sm_gauss_PrimInt :=
  let n := 1000%uint63 in
  match (s_execute' (gauss_sum_sintrs_PrimInt n)) with
  | [ n' ] => Some (n' - (n * (n + 1))/2)%uint63
  | _ => None
  end.

Eval compute in "Compiling sm_gauss".
CertiRocq Compile Wasm sm_gauss_nat.
CertiRocq Compile Wasm sm_gauss_N.
CertiRocq Compile Wasm sm_gauss_PrimInt.

(* Definition coqprime := check_cert3.
Eval compute in "Compiling coqprime".
   CertiRocq Compile Wasm coqprime. *)
