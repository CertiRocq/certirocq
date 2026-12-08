(** Definitions that [certirocq check] accepts only with some of the flags of its
    checker (run.sh) *)

(** The eta rule for functions (--eta) *)
Definition eta_fun (f : nat -> nat) : f = (fun x => f x) := eq_refl.

(** An index in a universe above that of its type: not with -indices-matter
    (--indices-matter) *)
Inductive index_type : Type -> Set := index_nat : index_type nat.

(** Prop as a subtype of Type (not with --no-prop-sub-type) *)
Definition prop_type : Type := True.

(** A universe inconsistency: only with -type-in-type (--type-in-type) *)
Unset Universe Checking.
Definition type_in_set : Set := Type.
Set Universe Checking.
