(* Values of first-order inductive types, which certirocq eval --verified reads back with
   the verified readback (run.sh) *)
From Stdlib Require Import ZArith.

Inductive color := Red | Green | Blue.

(* The pipeline unboxes the constructors of one argument of inductive types with one
   constructor *)
Inductive wrap := Wrap (n : nat).
Inductive wrap2 := Wrap2 (w : wrap).

Inductive tree := Leaf | Node (l : tree) (c : color) (r : tree).

Record point := { px : Z; py : Z }.

Inductive shape :=
| Dot (p : point)
| Segment (a b : point)
| Boxed (w : wrap2) (c : color).

Definition v_color := match Red with Red => Blue | _ => Green end.
Definition v_z := (Z.of_nat 1000 - 2024)%Z.
Definition v_wrap := Wrap2 (Wrap (2 + 3)).
Definition v_tree := Node (Node Leaf Red Leaf) Blue (Node Leaf Green (Node Leaf Red Leaf)).
Definition v_shape := Segment {| px := 3; py := -4 |} {| px := 0; py := Z.pow 2 40 |}.
Definition v_boxed := Boxed (Wrap2 (Wrap 7)) Green.

(* Booleans: Loader.v reorders their constructors (CertiRocq Extract Inductives), which
   the verified pipeline keeps and the verified readback puts back *)
Record flags := { fa : bool; fb : bool; fc : color }.

Definition v_flags := {| fa := negb false; fb := andb true false; fc := Green |}.

(* Primitive arrays: the verified pipeline builds their literals, as the block of the default
   value and the elements, which the verified readback does not read back *)
From Corelib Require PrimArray.

Definition v_array : PrimArray.array color := [| Red; Green; Blue | Red |].
