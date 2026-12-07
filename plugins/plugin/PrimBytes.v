(* The comparisons of bytes as C functions (runtime/prim_bytes.h): Rocq defines them
   through binary numbers, which they allocate. Requiring this library makes CertiRocq
   compile them as calls to these functions, which are trusted, and tested, not
   verified: the unverified-remap variants of the bootstrapped compiler and checker are
   compiled with it (bootstrap/*/remap), not the verified ones. *)

From CertiRocq.Plugin Require Import CertiRocq.
From MetaRocq.Utils Require ByteCompare.
From Stdlib Require Strings.Byte.

CertiRocq Register [
  MetaRocq.Utils.ByteCompare.compare => "prim_byte_compare",
  MetaRocq.Utils.ByteCompare.eqb => "prim_byte_eqb",
  Stdlib.Strings.Byte.eqb => "prim_byte_eqb" ]
Include [ Library "prim_bytes.h" ].
