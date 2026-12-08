From CertiRocq.CertiRocqCheck Require Import Loader.

Definition foo := (fun x : nat => x + 0 = 0).

CertiRocqCheck foo.

(* The flags of the checker: the errors of the checker are Rocq errors *)
Definition eta_fun (f : nat -> nat) : f = (fun x => f x) := eq_refl.
Fail CertiRocqCheck eta_fun.
CertiRocqCheck --eta eta_fun.

Inductive index_type : Type -> Set := index_nat : index_type nat.
CertiRocqCheck index_type.
Fail CertiRocqCheck --indices-matter index_type.

Definition prop_type : Type := True.
CertiRocqCheck prop_type.
Fail CertiRocqCheck --no-prop-sub-type prop_type.

(* The definitions of a module and their dependencies, through one check of their
   environment *)
Module M.
  Definition two := S (S O).
  Definition four := two + two.
  Inductive tree := leaf | node (l r : tree).
End M.
CertiRocqCheck Module M.
(* Only the declarations of this library, those of Corelib trusted *)
CertiRocqCheck Module --library M.
Module Bad.
  Definition ok_def := M.four.
  Definition eta_fun (f : nat -> nat) : f = (fun x => f x) := eq_refl.
End Bad.
(* The check goes on after eta_fun, and reports it *)
Fail CertiRocqCheck Module Bad.
CertiRocqCheck Module --eta Bad.
