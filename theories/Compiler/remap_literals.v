(** * The literals of the remappings of CertiRocq's plugin

    The literal functions of the constants of the constructors that the remappings of
    CertiRocq's plugin use ([CertiRocq Extract Inductive To Constants], in
    plugins/plugin), for [ERemapLiterals]: a remapped inductive type has literals when
    the constants of its constructors are these ones.
    - CertiRocq.Plugin.RemapBig: nat, positive, N and Z are integers, those in
      [-2^62, 2^62) being unboxed primitive integers (a value outside this range has no
      literal: its term is remapped as it is, its subterms being literals).
    - CertiRocq.Plugin.RemapString: MetaRocq's bytestrings are primitive strings, of the
      bytes of the string (the indices of their constructors).
    Supporting a new remapping is adding the literal functions of its constants here.

    That the constants of these constructors build the values that the literal functions
    give is trusted, as the remapping: RemapStringSpec.v proves it for the strings
    ([to_pstring_of_list]); RemapBig's arithmetic, in C, is not specified in Rocq. *)

From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Kernames.
Require Import Compiler.ERemapLiterals.

Import ListNotations.

Definition remap_big : modpath := MPfile ["RemapBig"; "Plugin"; "CertiRocq"]%bs.
Definition remap_string : modpath := MPfile ["RemapString"; "Plugin"; "CertiRocq"]%bs.

Definition certirocq_literals : literal_remapping :=
  {| lit_functions :=
       [ (* nat *)
         ((remap_big, "nat_O"), lit_const 0); ((remap_big, "nat_S"), lit_affine 1 1);
         (* positive *)
         ((remap_big, "pos_xI"), lit_affine 2 1); ((remap_big, "pos_xO"), lit_affine 2 0);
         ((remap_big, "pos_xH"), lit_const 1);
         (* N *)
         ((remap_big, "N_N0"), lit_const 0); ((remap_big, "N_Npos"), lit_affine 1 0);
         (* Z *)
         ((remap_big, "Z_Z0"), lit_const 0); ((remap_big, "Z_Zpos"), lit_affine 1 0);
         ((remap_big, "Z_Zneg"), lit_affine (-1) 0);
         (* MetaRocq's bytestrings *)
         ((remap_string, "bs_Empty"), lit_string_nil);
         ((remap_string, "bs_String"), lit_string_cons) ]%bs;
     (* The unboxed integers of RemapBig, and the primitive strings *)
     lit_prim := prim_int_string (- 2 ^ 62) (2 ^ 62) |}.
