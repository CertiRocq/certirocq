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

#include <string.h>
#include "values.h"

static inline value prim_byte_compare(value x, value y) {
  return (uintnat) x < (uintnat) y ? 3 : (uintnat) x > (uintnat) y ? 5 : 1;
}

static inline value prim_byte_eqb(value x, value y) {
  return x == y ? 3 : 1;
}

/* MetaRocq's bytestrings (bytestring.v, String.t), in either of their two
   representations:
   - the list of bytes of the inductive type: EmptyString is the constant constructor 0,
     the value 1, and [String b s] a block of tag 0 whose fields are the byte b, unboxed
     as above, and s;
   - a flat string, a block of tag String_tag (252) laid out as an OCaml string, as
     PrimString's (prim_string.c): the variants of the bootstrapped compiler and checker
     that remap String.t to PrimString.string (plugins/plugin/RemapString.v) build only
     flat strings, but they can still be given lists (their inputs, from OCaml).
   A list never ends with a flat string: the lists come from the extracted code or the
   verified compiled code, which do not build flat strings, and flat strings are built
   whole. */
#define BS_FLAT_TAG 252

static inline int bs_is_flat(value s) {
  return Is_block(s) && Tag_val(s) == BS_FLAT_TAG;
}

/* The number of bytes of a flat string, as prim_strlen */
static inline uintnat bs_flat_len(value s) {
  uintnat last = Bosize_val(s) - 1;
  return last - Byte_u(s, last);
}

/* The bytes of a string in either representation, one by one */
struct bs_iter { value cell; const unsigned char *p; uintnat n; };

static inline void bs_iter_init(struct bs_iter *it, value s) {
  if (bs_is_flat(s)) { it->cell = 1; it->p = (const unsigned char *) s; it->n = bs_flat_len(s); }
  else { it->cell = s; it->p = 0; it->n = 0; }
}

/* The next byte, or -1 at the end */
static inline int bs_iter_next(struct bs_iter *it) {
  if (it->n > 0) { it->n--; return *it->p++; }
  if (!Is_block(it->cell)) return -1;
  int b = (int) Long_val(Field(it->cell, 0));
  it->cell = Field(it->cell, 1);
  return b;
}

/* The comparison of two strings, as -1, 0, 1, when one of them is flat */
static inline int bs_cmp_mixed(value x, value y) {
  if (bs_is_flat(x) && bs_is_flat(y)) {
    uintnat lx = bs_flat_len(x), ly = bs_flat_len(y);
    int c = memcmp((const void *) x, (const void *) y, lx < ly ? lx : ly);
    if (c != 0) return c < 0 ? -1 : 1;
    return lx < ly ? -1 : lx > ly;
  }
  struct bs_iter a, b;
  bs_iter_init(&a, x);
  bs_iter_init(&b, y);
  for (;;) {
    int ca = bs_iter_next(&a), cb = bs_iter_next(&b);
    if (ca != cb) return ca < cb ? -1 : 1;   /* the end (-1) comes first */
    if (ca < 0) return 0;
  }
}

/* The comparisons of bytestrings (String.compare, String.eqb). They agree with the Rocq
   definitions, which compare the strings byte by byte, in the unsigned order of the
   bytes (that of their constructors), and, as both are reflexive
   (StringOT.compare_refl, String.eqb_compare), they can stop at a tail that the two
   strings share: names shared at the quotation of programs
   (bootstrap/certirocqchk/certirocqchk_plugin_wrapper.ml) compare in constant time when
   they are equal. Strings are immutable, so the physical equality of two tails implies
   that they denote the same string. */
static inline value prim_bs_compare(value x, value y) {
  if (bs_is_flat(x) || bs_is_flat(y)) {
    if (x == y) return 1;
    int c = bs_cmp_mixed(x, y);
    return c == 0 ? 1 : (c < 0 ? 3 : 5);
  }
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
  if (bs_is_flat(x) || bs_is_flat(y)) {
    if (x == y) return 3;
    if (bs_is_flat(x) && bs_is_flat(y) && bs_flat_len(x) != bs_flat_len(y)) return 1;
    return bs_cmp_mixed(x, y) == 0 ? 3 : 1;
  }
  for (;;) {
    if (x == y) return 3;
    if (!Is_block(x) || !Is_block(y) || Field(x, 0) != Field(y, 0)) return 1;
    x = Field(x, 1);
    y = Field(y, 1);
  }
}

#endif
