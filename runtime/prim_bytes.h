/* The comparisons of bytes (Corelib's byte), as primitives: the unverified-remap variants
   of the bootstrapped compiler and checker register MetaRocq's ByteCompare.compare and
   ByteCompare.eqb and Stdlib's Byte.eqb (plugins/plugin/PrimBytes.v), which Rocq
   defines through their conversions to binary numbers, allocated (MetaRocq's extraction
   to OCaml inlines ByteCompare.compare in the same way). These functions are trusted:
   the verified variants do not use them.

   byte has 256 constant constructors, which CertiRocq represents unboxed, in their
   order: the byte k is the value 2k+1, so that bytes compare as their values. The
   results are a comparison (Eq, Lt, Gt: 1, 3, 5) and a bool, whose constructors the
   plugin reorders (false, true: 1, 3, see mk_bool). */

#ifndef PRIM_BYTES_H
#define PRIM_BYTES_H 1

#include "values.h"

static inline value prim_byte_compare(value x, value y) {
  return (uintnat) x < (uintnat) y ? 3 : (uintnat) x > (uintnat) y ? 5 : 1;
}

static inline value prim_byte_eqb(value x, value y) {
  return x == y ? 3 : 1;
}

#endif
