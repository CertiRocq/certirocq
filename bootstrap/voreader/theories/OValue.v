(** * OCaml values

    The specification of typed decoding: the OCaml values that the values of a type
    are represented by ([oval]), and the relation between the data of a heap and the
    OCaml values it represents ([rep]). The representation of a type is a function from
    its values to [oval] (see Kernel.v): decoding the data [d] of a heap [M] as a value
    [t] is sound when [rep M d (enc t)].

    [VAny] stands for the fields that are not decoded (the heap validated against the
    schemas of Rocq has the right values there). *)

From Stdlib Require Import ZArith List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Marshal.
Import ListNotations.

Inductive oval : Type :=
| VAny
| VInt (i : int)
| VBlock (tag : int) (fields : list oval)
| VString (s : list char63)
| VDouble (bits : word64)
| VInt64 (v : word64).

Section Rep.

  Context (M : int -> option obj).

  (** The OCaml value that the data [d] unfolds to: blocks of size 0 are atoms. *)
  Inductive rep : data -> oval -> Prop :=
  | rep_any d : rep d VAny
  | rep_int i : rep (DInt i) (VInt i)
  | rep_atom tag : rep (DAtom tag) (VBlock tag [])
  | rep_block p tag fs vs :
    M p = Some (OBlock tag fs) -> Forall2 rep fs vs -> rep (DPtr p) (VBlock tag vs)
  | rep_string p s : M p = Some (OString s) -> rep (DPtr p) (VString s)
  | rep_double p z : M p = Some (ODouble z) -> rep (DPtr p) (VDouble z)
  | rep_int64 p z : M p = Some (OInt64 z) -> rep (DPtr p) (VInt64 z).

End Rep.

(** ** The representation of OCaml's predefined types *)

Local Open Scope uint63_scope.

Definition enc_int (i : int) : oval := VInt i.

Definition enc_bool (b : bool) : oval := VInt (if b then 1 else 0).

Definition enc_unit : oval := VInt 0.

Definition enc_option {A} (f : A -> oval) (o : option A) : oval :=
  match o with None => VInt 0 | Some x => VBlock 0 [f x] end.

Fixpoint enc_list {A} (f : A -> oval) (l : list A) : oval :=
  match l with
  | [] => VInt 0
  | x :: l => VBlock 0 [f x; enc_list f l]
  end.

Definition enc_array {A} (f : A -> oval) (l : list A) : oval := VBlock 0 (map f l).

Definition enc_pair {A B} (f : A -> oval) (g : B -> oval) (p : A * B) : oval :=
  VBlock 0 [f (fst p); g (snd p)].

Definition enc_string (s : string) : oval := VString (to_list s).
