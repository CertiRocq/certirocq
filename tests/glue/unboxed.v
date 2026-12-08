From CertiRocq.Plugin Require Import CertiRocq.

Inductive tree := Leaf (n : nat) | Node (l r : tree).
CertiRocq Unbox Constructors [ Leaf ].
Definition t := Node (Leaf 0) (Node (Leaf 2) (Leaf 0)).
CertiRocq Compile --output "tree_anf" t.
CertiRocq Compile --cps --output "tree_cps" t.
CertiRocq Generate Glue --output "tree_glue_anf" [ nat, tree ].
CertiRocq Generate Glue --cps --output "tree_glue_cps" [ nat, tree ].

CertiRocq Extract Inductives [ tree => "tree" [ 1 0 ] ].
CertiRocq Compile --output "tree_remap_anf" t.
CertiRocq Compile --cps --output "tree_remap_cps" t.
CertiRocq Generate Glue --output "tree_glue_remap_anf" [ nat, tree ].
CertiRocq Generate Glue --cps --output "tree_glue_remap_cps" [ nat, tree ].

Module InvalidConstant.
  Inductive bad := C | U (n : nat).
  CertiRocq Unbox Constructors [ U ].
  Fail CertiRocq Generate Glue [ bad ].
End InvalidConstant.
Module InvalidArity.
  Inductive bad := U (n m : nat) | B (n : nat).
  CertiRocq Unbox Constructors [ U ].
  Fail CertiRocq Generate Glue [ bad ].
End InvalidArity.
Module InvalidMultiple.
  Inductive bad := U (n : nat) | V (n : nat).
  CertiRocq Unbox Constructors [ U, V ].
  Fail CertiRocq Generate Glue [ bad ].
End InvalidMultiple.
