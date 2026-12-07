(* The comparisons of bytes and of MetaRocq's bytestrings as C functions
   (runtime/prim_bytes.h). Requiring this library makes CertiRocq compile them as calls
   to these functions, which are trusted, and tested, not verified: the unverified-remap
   variants of the bootstrapped compiler and checker are compiled with it
   (bootstrap/*/remap), not the verified ones. *)

From CertiRocq.Plugin Require Import CertiRocq.
From MetaRocq.Utils Require ByteCompare bytestring.
From Stdlib Require Strings.Byte.

(* Rocq defines the comparisons of bytes through binary numbers, which they allocate *)
CertiRocq Register [
  MetaRocq.Utils.ByteCompare.compare => "prim_byte_compare",
  MetaRocq.Utils.ByteCompare.eqb => "prim_byte_eqb",
  Stdlib.Strings.Byte.eqb => "prim_byte_eqb" ]
Include [ Library "prim_bytes.h" ].

(* The comparisons of bytestrings, and hence of names, stop at the tails that two
   strings share, so that the names that the plugins share
   (certirocq*_plugin_wrapper.ml) compare in constant time when they are equal *)
CertiRocq Register [
  MetaRocq.Utils.bytestring.String.compare => "prim_bs_compare",
  MetaRocq.Utils.bytestring.StringOT.compare => "prim_bs_compare",
  MetaRocq.Utils.bytestring.String.eqb => "prim_bs_eqb" ]
Include [ Library "prim_bytes.h" ].
