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

/* The comparisons of MetaRocq's bytestrings (bytestring.v: String.compare, String.eqb),
   on CertiRocq's representation of String.t: EmptyString is the constant constructor 0,
   the value 1, and [String b s] a block of tag 0 whose fields are the byte b, unboxed as
   above, and s. They agree with the Rocq definitions, which compare the strings byte by
   byte, and, as both are reflexive (StringOT.compare_refl, String.eqb_compare), they can
   stop at a tail that the two strings share: names shared at the quotation of programs
   (bootstrap/certirocqchk/certirocqchk_plugin_wrapper.ml) compare in constant time when
   they are equal. Strings are immutable, so the physical equality of two tails implies
   that they denote the same string. */
static inline value prim_bs_compare(value x, value y) {
  for (;;) {
    if (x == y) return 1;
    if (!Is_block(x)) return 3;   /* x empty, y not */
    if (!Is_block(y)) return 5;   /* y empty, x not */
    value bx = Field(x, 0), by = Field(y, 0);
    if (bx != by) return (uintnat) bx < (uintnat) by ? 3 : 5;
    x = Field(x, 1);
    y = Field(y, 1);
  }
}

static inline value prim_bs_eqb(value x, value y) {
  for (;;) {
    if (x == y) return 3;
    if (!Is_block(x) || !Is_block(y) || Field(x, 0) != Field(y, 0)) return 1;
    x = Field(x, 1);
    y = Field(y, 1);
  }
}

#endif
