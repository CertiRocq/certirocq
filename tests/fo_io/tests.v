(** Tests of [CertiRocq CompileIO]; the [Check]s compute the expected outputs of run.sh. *)

From Stdlib Require Import Bool List.
Import ListNotations.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Plugin Require Import CertiRocq.

Local Open Scope bs_scope.

(** The printed form of values, in Rocq *)

Definition print_bool (b : bool) : String.t := if b then "true" else "false".

Definition paren (c : String.t) (args : list String.t) : String.t :=
  "(" ++ c ++ List.fold_right (fun a acc => " " ++ a ++ acc) ")" args.

(** 1. [negb] on [bool] *)

Definition neg (b : bool) : bool := negb b.

Check eq_refl : print_bool (neg true) = "false".

CertiRocq CompileIO --output "negb" neg.

(** 2. A function on a user tree type *)

Inductive tree : Type := Leaf | Node (l : tree) (b : bool) (r : tree).

(** A [Fixpoint]: the command compiles [fun x : tree => let _ := Byte.to_bits in mirror x],
    which is eta-expanded whatever the body of [mirror] is. *)
Fixpoint mirror (t : tree) : tree :=
  match t with
  | Leaf => Leaf
  | Node l b r => Node (mirror r) (negb b) (mirror l)
  end.

Fixpoint print_tree (t : tree) : String.t :=
  match t with
  | Leaf => "Leaf"
  | Node l b r => paren "Node" [print_tree l; print_bool b; print_tree r]
  end.

Definition tree_in := Node (Node Leaf true Leaf) false (Node Leaf true (Node Leaf false Leaf)).

Check eq_refl : print_tree tree_in =
  "(Node (Node Leaf true Leaf) false (Node Leaf true (Node Leaf false Leaf)))".
Check eq_refl : print_tree (mirror tree_in) =
  "(Node (Node (Node Leaf true Leaf) false Leaf) true (Node Leaf false Leaf))".

CertiRocq CompileIO --output "mirror" mirror.

(** 3. String reversal, on MetaRocq's [String.t] (bytes are constructors [x00] ... [xff]) *)

Fixpoint rev_acc (s acc : String.t) : String.t :=
  match s with
  | String.EmptyString => acc
  | String.String b s => rev_acc s (String.String b acc)
  end.

(** No mention of [Byte.byte] is needed: the [let] of the compiled wrapper keeps it in the erased
    environment, where [fo_gen_checks] looks the inductives up. *)
Definition srev (s : String.t) : String.t := rev_acc s String.EmptyString.

Definition print_byte (b : Byte.byte) : String.t :=
  let n := Byte.to_nat b in
  let hex d := String.String (match Byte.of_nat (if Nat.ltb d 10 then 48 + d else 87 + d) with
                              | Some c => c | None => "0"%byte end) String.EmptyString in
  "x" ++ hex (Nat.div n 16) ++ hex (Nat.modulo n 16).

Fixpoint print_string (s : String.t) : String.t :=
  match s with
  | String.EmptyString => "EmptyString"
  | String.String b s => paren "String" [print_byte b; print_string s]
  end.

Check eq_refl : print_string "abc" = "(String x61 (String x62 (String x63 EmptyString)))".
Check eq_refl : print_string (srev "abc") = "(String x63 (String x62 (String x61 EmptyString)))".

CertiRocq CompileIO --output "srev" srev.

(** Outside of the fragment: not a function between inductives, axioms *)

Definition not_arrow : bool := true.
Fail CertiRocq CompileIO not_arrow.

Axiom ax : bool -> bool.
Definition uses_axiom (b : bool) : bool := ax b.
Fail CertiRocq CompileIO uses_axiom.

(** 4. Inductives in [Type@{Set+1}] *)

Inductive b2 : Type@{Set+1} := T | F.

Inductive vtree : Type@{Set+1} := VLeaf | VNode (l : vtree) (b : b2) (r : vtree).

Fixpoint vmirror (t : vtree) : vtree :=
  match t with
  | VLeaf => VLeaf
  | VNode l b r => VNode (vmirror r) (match b with T => F | F => T end) (vmirror l)
  end.

Definition print_b2 (b : b2) : String.t := match b with T => "T" | F => "F" end.

Fixpoint print_vtree (t : vtree) : String.t :=
  match t with
  | VLeaf => "VLeaf"
  | VNode l b r => paren "VNode" [print_vtree l; print_b2 b; print_vtree r]
  end.

Definition vtree_in := VNode (VNode VLeaf T VLeaf) F (VNode VLeaf T (VNode VLeaf F VLeaf)).

Check eq_refl : print_vtree vtree_in =
  "(VNode (VNode VLeaf T VLeaf) F (VNode VLeaf T (VNode VLeaf F VLeaf)))".
Check eq_refl : print_vtree (vmirror vtree_in) =
  "(VNode (VNode (VNode VLeaf T VLeaf) F VLeaf) T (VNode VLeaf F VLeaf))".

CertiRocq CompileIO --output "vmirror" vmirror.

(** 5. [list nat]: parameterised types, one table entry per instance. Parameters are not
    printed: [(cons O nil)]. *)

Fixpoint print_nat (n : nat) : String.t :=
  match n with O => "O" | S n => paren "S" [print_nat n] end.

Fixpoint print_list {A} (p : A -> String.t) (l : list A) : String.t :=
  match l with [] => "nil" | x :: l => paren "cons" [p x; print_list p l] end.

Definition lrev (l : list nat) : list nat := List.map S (List.rev l).

Check eq_refl : print_list print_nat [0; 2] = "(cons O (cons (S (S O)) nil))".
Check eq_refl : print_list print_nat (lrev [0; 2]) = "(cons (S (S (S O))) (cons (S O) nil))".

CertiRocq CompileIO --output "lrev" lrev.
(** With all the λ□ optimisations, which [certirocq_fo_io] covers too *)
CertiRocq CompileIO --lbox-opt all --output "lrev_lbox" lrev.
CertiRocq CompileIO --lbox-opt all --output "mirror_lbox" mirror.
(** With the λANF optimisations of -O 2, and with the λ□ ones too *)
CertiRocq CompileIO -O 2 --output "lrev_O2" lrev.
CertiRocq CompileIO -O 2 --lbox-opt all --output "lrev_O2lbox" lrev.

(** 6. [prod] *)

Definition print_prod {A B} (pa : A -> String.t) (pb : B -> String.t) (x : A * B) : String.t :=
  paren "pair" [pa (fst x); pb (snd x)].

Definition swap (x : nat * bool) : bool * nat := (negb (snd x), S (fst x)).

Check eq_refl : print_prod print_nat print_bool (1, true) = "(pair (S O) true)".
Check eq_refl : print_prod print_bool print_nat (swap (1, true)) = "(pair false (S (S O)))".

CertiRocq CompileIO --output "swap" swap.

(** 7. [option], and a different input and output type *)

Definition print_option {A} (p : A -> String.t) (o : option A) : String.t :=
  match o with None => "None" | Some x => paren "Some" [p x] end.

Definition last_opt (l : list nat) : option nat :=
  match List.rev l with [] => None | x :: _ => Some x end.

Check eq_refl : print_list print_nat [3; 1] = "(cons (S (S (S O))) (cons (S O) nil))".
Check eq_refl : print_option print_nat (last_opt [3; 1]) = "(Some (S O))".

CertiRocq CompileIO --output "last_opt" last_opt.

(** 8. A nested inductive (rose tree): entries [rose] and [list rose] *)

Inductive rose : Type := Rose (b : bool) (cs : list rose).

Fixpoint rflip (r : rose) : rose :=
  match r with Rose b cs => Rose (negb b) (List.rev (List.map rflip cs)) end.

Fixpoint print_rose (r : rose) : String.t :=
  match r with Rose b cs => paren "Rose" [print_bool b; print_list print_rose cs] end.

Definition rose_in := Rose true [Rose false []; Rose true [Rose true []]].

Check eq_refl : print_rose rose_in =
  "(Rose true (cons (Rose false nil) (cons (Rose true (cons (Rose true nil) nil)) nil)))".
Check eq_refl : print_rose (rflip rose_in) =
  "(Rose false (cons (Rose false (cons (Rose false nil) nil)) (cons (Rose true nil) nil)))".

CertiRocq CompileIO --output "rflip" rflip.

(** 9. A record (constructor [Build_pt]) *)

Record pt := { px : nat; py : bool }.

Definition pt_step (p : pt) : pt := {| px := S (px p); py := negb (py p) |}.

Definition print_pt (p : pt) : String.t := paren "Build_pt" [print_nat (px p); print_bool (py p)].

Check eq_refl : print_pt {| px := 1; py := false |} = "(Build_pt (S O) false)".
Check eq_refl : print_pt (pt_step {| px := 1; py := false |}) = "(Build_pt (S (S O)) true)".

CertiRocq CompileIO --output "pt_step" pt_step.

(** 10. An indexed family at the root of the output: [vec bool 2]. The index is not printed,
    the length field of [vcons] is. *)

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : A -> forall n, vec A n -> vec A (S n).
Arguments vnil {A}. Arguments vcons {A} _ _ _.

Fixpoint vlist {n} (v : vec bool n) : list bool :=
  match v with vnil => [] | vcons b _ v => negb b :: vlist v end.

Definition v2l (v : vec bool 2) : list bool := vlist v.

Fixpoint print_vec {n} (v : vec bool n) : String.t :=
  match v with
  | vnil => "vnil"
  | vcons b n v => paren "vcons" [print_bool b; print_nat n; print_vec v]
  end.

Definition vec_in : vec bool 2 := vcons true 1 (vcons false 0 vnil).

Check eq_refl : print_vec vec_in = "(vcons true (S O) (vcons false O vnil))".

Definition bpair (b : bool) : vec bool 2 := vcons b 1 (vcons (negb b) 0 vnil).

Check eq_refl : print_vec (bpair true) = "(vcons true (S O) (vcons false O vnil))".

CertiRocq CompileIO --output "bpair" bpair.

(** 14. Indexed input types: accepted with a warning; run.sh also feeds an ill-indexed [vec]. *)

Check eq_refl : print_list print_bool (v2l vec_in) = "(cons false (cons true nil))".

CertiRocq CompileIO --output "v2l" v2l.

(** 15. An indexed type below the root of the input *)

Inductive ma : Type := MA (x : mb 0) | MA0
with mb : nat -> Type := MB : ma -> mb 0.
Definition is_ma (a : ma) : bool := match a with MA _ => true | MA0 => false end.

Check eq_refl : print_bool (is_ma (MA (MB MA0))) = "true".

CertiRocq CompileIO --output "is_ma" is_ma.

(** 11. Type aliases, unfolded *)

Definition natlist := list nat.
Definition L (X : Type) := list X.

Definition evens (l : natlist) : L bool := List.map Nat.even l.

Check eq_refl : print_list print_nat [0; 1] = "(cons O (cons (S O) nil))".
Check eq_refl : print_list print_bool (evens [0; 1]) = "(cons true (cons false nil))".

CertiRocq CompileIO --output "evens" evens.

(** Outside of the fragment: functions in the type *)

Definition fun_out (n : nat) : nat -> nat := fun m => m + n.
Fail CertiRocq CompileIO fun_out.

(** 11. Proof fields in the output type: omitted from the printed form *)

Definition two (n : nat) : {l : list nat | length l = 2} := exist _ [n; S n] eq_refl.

Definition print_two (x : {l : list nat | length l = 2}) : String.t :=
  paren "exist" [print_list print_nat (proj1_sig x)].

Check eq_refl : print_two (two 1) = "(exist (cons (S O) (cons (S (S O)) nil)))".

CertiRocq CompileIO --output "two" two.

(** 12. A record with a proof field *)

Record ord := mk_ord { ox : nat; oy : nat; le_xy : ox <= oy }.

Definition dup (n : nat) : ord := mk_ord n n (le_n n).

Definition print_ord (o : ord) : String.t := paren "mk_ord" [print_nat (ox o); print_nat (oy o)].

Check eq_refl : print_ord (dup 1) = "(mk_ord (S O) (S O))".

CertiRocq CompileIO --output "dup" dup.

(** 13. A constructor with only a proof field (unboxed by the compiler) *)

Inductive pfo : Type := PF (h : 0 = 0).

Definition mk_pfo (b : bool) : pfo := PF eq_refl.

Check eq_refl : (match mk_pfo true with PF _ => "PF" end) = "PF".

CertiRocq CompileIO --output "pfo" mk_pfo.

(** 16. Proof fields: omitted from the printed form, accepted with a warning; run.sh also feeds
    an input violating [n = 0]. *)

Definition sig_in (x : {n : nat | n = 0}) : nat := proj1_sig x.

Check eq_refl : print_nat (sig_in (exist _ 0 eq_refl)) = "O".

CertiRocq CompileIO --output "sig_in" sig_in.

Definition ord_gap (o : ord) : nat := oy o - ox o.

Check eq_refl : print_nat (ord_gap (mk_ord 1 3 ltac:(repeat constructor))) = "(S (S O))".

CertiRocq CompileIO --output "ord_gap" ord_gap.

(** Only proof fields: [PF] is printed bare *)

Definition pfo_in (x : pfo) : bool := match x with PF _ => true end.

CertiRocq CompileIO --output "pfo_in" pfo_in.

(** 17. Propositional parameters of nested types: [list {n | n <= 5}], in the output and in the
    input (with a warning) *)

Definition print_bnd (x : {n : nat | n <= 5}) : String.t := paren "exist" [print_nat (proj1_sig x)].

Definition le05 : 0 <= 5. Proof. repeat constructor. Defined.
Definition le15 : 1 <= 5. Proof. repeat constructor. Defined.
Definition le25 : 2 <= 5. Proof. repeat constructor. Defined.
Definition le35 : 3 <= 5. Proof. repeat constructor. Defined.
Definition le45 : 4 <= 5. Proof. repeat constructor. Defined.

Definition clamp (n : nat) : {m : nat | m <= 5} :=
  match n with
  | 0 => exist _ 0 le05
  | 1 => exist _ 1 le15
  | 2 => exist _ 2 le25
  | 3 => exist _ 3 le35
  | 4 => exist _ 4 le45
  | _ => exist _ 5 (le_n 5)
  end.

Definition bounded (l : list nat) : list {n : nat | n <= 5} := List.map clamp l.

Check eq_refl : print_list print_nat [1; 7] = "(cons (S O) (cons (S (S (S (S (S (S (S O))))))) nil))".
Check eq_refl : print_list print_bnd (bounded [1; 7]) =
  "(cons (exist (S O)) (cons (exist (S (S (S (S (S O)))))) nil))".

CertiRocq CompileIO --output "bounded" bounded.

Definition bsum (l : list {n : nat | n <= 5}) : nat := List.fold_right (fun x acc => proj1_sig x + acc) 0 l.

Check eq_refl : print_nat (bsum (bounded [1; 2])) = "(S (S (S O)))".

CertiRocq CompileIO --output "bsum" bsum.

(** 18. An indexed inductive of the environment in a field: [vec bool vlen] *)

Record vrec := mk_vrec { vlen : nat; vdata : vec bool vlen }.

Definition vone (b : bool) : vrec := mk_vrec 1 (vcons b 0 vnil).

Check eq_refl : paren "mk_vrec" [print_nat (vlen (vone true)); print_vec (vdata (vone true))] =
  "(mk_vrec (S O) (vcons true O vnil))".

CertiRocq CompileIO --output "vone" vone.

Definition vrec_list (r : vrec) : list bool := vlist (vdata r).

Check eq_refl : print_list print_bool (vrec_list (mk_vrec 2 vec_in)) = "(cons false (cons true nil))".

CertiRocq CompileIO --output "vrec_list" vrec_list.

(** 19. Nested and mutual inductives with a propositional parameter *)

Inductive ptree (P : nat -> Prop) : Type := PNode (x : {n : nat | P n}) (cs : list (ptree P)).
Arguments PNode {P}.

Fixpoint psum {P} (t : ptree P) : nat :=
  match t with PNode x cs => proj1_sig x + List.fold_right (fun c acc => psum c + acc) 0 cs end.

Definition psum5 (t : ptree (fun n => n <= 5)) : nat := psum t.

Check eq_refl : print_nat (psum5 (PNode (exist _ 1 le15)
  [PNode (exist _ 2 le25) []])) = "(S (S (S O)))".

CertiRocq CompileIO --output "psum5" psum5.

Inductive pev (P : nat -> Prop) : Type := PE0 | PES (x : {n : nat | P n}) (o : podd P)
with podd (P : nat -> Prop) : Type := PO (e : pev P).
Arguments PE0 {P}. Arguments PES {P}. Arguments PO {P}.

Definition pmk (b : bool) : pev (fun n => n <= 5) :=
  PES (exist _ 3 le35)
    (PO (if b then PE0 else PES (exist _ 5 (le_n 5)) (PO PE0))).

Definition print_pev (e : pev (fun n => n <= 5)) : String.t :=
  match e with
  | PE0 => "PE0"
  | PES x (PO e') => paren "PES" [print_bnd x; paren "PO" [match e' with PE0 => "PE0" | _ => "?" end]]
  end.

Check eq_refl : print_pev (pmk true) = "(PES (exist (S (S (S O)))) (PO PE0))".

CertiRocq CompileIO --output "pmk" pmk.

(** Outside of the fragment: nested types at non-propositional, non-type parameters *)

Inductive nt (n : nat) : Type := NT (b : bool).
Inductive usent : Type := U (x : nt 0).

Definition usent_out (b : bool) : usent := U (NT 0 b).
Fail CertiRocq CompileIO usent_out.
