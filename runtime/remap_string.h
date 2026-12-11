/* MetaRocq's bytestrings (bytestring.v, String.t) as flat strings, PrimString's
   representation, for the variants of the bootstrapped compiler and checker that remap
   String.t to PrimString.string (plugins/plugin/RemapString.v). The code that they
   compile builds flat strings only, but it accepts lists too (see prim_bytes.h): their
   inputs, which come from OCaml, may hold some.

   The functions below implement Rocq definitions on strings, which RemapString.v
   registers: they must agree with them, on both representations. Those that build a
   string take the thread_info: they allocate it in the heap, keeping their arguments
   alive if that collects (prim_reserve). */

#ifndef REMAP_STRING_H
#define REMAP_STRING_H

#include <stdlib.h>
#include <string.h>
#include "values.h"
#include "gc_stack.h"
#include "prim_int63.h"
#include "prim_bytes.h"

/* The identity: the conversions between a byte and its number, a character, which
   CertiRocq both represents by the number (char_of_byte, byte_of_char) */
static inline value bs_byte_id(value b) { return b; }

/* The number of bytes of a string */
static inline uintnat bs_len(value s) {
  if (bs_is_flat(s)) return bs_flat_len(s);
  uintnat n = 0;
  while (Is_block(s)) { n++; s = Field(s, 1); }
  return n;
}

/* Copies the bytes of [s] to [dst], and returns the end of the copy */
static inline unsigned char *bs_copy(unsigned char *dst, value s) {
  if (bs_is_flat(s)) {
    uintnat n = bs_flat_len(s);
    memcpy(dst, (const void *) s, n);
    return dst + n;
  }
  while (Is_block(s)) { *dst++ = (unsigned char) Long_val(Field(s, 0)); s = Field(s, 1); }
  return dst;
}

/* A flat string of [len] bytes, left for the caller to fill, as prim_string.c's
   alloc_string: the heap values roots[0..nroots) are kept alive and updated */
static inline value bs_alloc(struct thread_info *ti, uintnat len, value *roots,
                             uintnat nroots) {
  uintnat words = len / sizeof(value) + 1;
  uintnat last = words * sizeof(value) - 1;
  value *p;
  unsigned char *b;
  prim_reserve(ti, words + 1, roots, nroots);
  p = ti->alloc;
  *p = BS_FLAT_TAG | (words << 10);
  ti->alloc = p + words + 1;
  b = (unsigned char *) (p + 1);
  memset(b + len, 0, last - len);
  b[last] = (unsigned char) (last - len);
  return (value) (p + 1);
}

/* The flat string of [s]: [s] itself if it is flat. Its Rocq definition is the
   identity (RemapString.bs_flat). */
static inline value bs_flat(struct thread_info *ti, value s) {
  if (bs_is_flat(s)) return s;
  value roots[1] = { s };
  value r = bs_alloc(ti, bs_len(s), roots, 1);
  bs_copy((unsigned char *) r, roots[0]);
  return r;
}

/* String.append */
static inline value bs_append(struct thread_info *ti, value x, value y) {
  uintnat lx = bs_len(x), ly = bs_len(y);
  if (lx == 0) return y;
  if (ly == 0) return x;
  value roots[2] = { x, y };
  value r = bs_alloc(ti, lx + ly, roots, 2);
  bs_copy(bs_copy((unsigned char *) r, roots[0]), roots[1]);
  return r;
}

/* String.length, a nat: in the variants that remap String.t, nat is remapped too, to
   integers (plugins/plugin/RemapBig.v), a small one being an unboxed integer */
static inline value bs_length(value s) {
  return Val_long(bs_len(s));
}

/* String.concat sep l: the strings of [l] (a list: [] is 1, x :: l a block of tag 0),
   separated by [sep] */
static inline value bs_concat(struct thread_info *ti, value sep, value l) {
  uintnat ls = bs_len(sep), n = 0, k = 0;
  for (value c = l; Is_block(c); c = Field(c, 1)) { n += bs_len(Field(c, 0)); k++; }
  if (k == 1) return Field(l, 0);
  if (k > 1) n += ls * (k - 1);
  value roots[2] = { sep, l };
  value r = bs_alloc(ti, n, roots, 2);
  unsigned char *d = (unsigned char *) r;
  for (value c = roots[1]; Is_block(c); c = Field(c, 1)) {
    if (c != roots[1]) d = bs_copy(d, roots[0]);
    d = bs_copy(d, Field(c, 0));
  }
  return r;
}

/* Tree.to_string: the strings at the leaves of a tree (Tree.string s, a block of tag 0
   with one field, and Tree.append t t', a block of tag 1 with two), from left to right.
   MetaRocq computes it with appends to an accumulator, which copy the accumulator when
   strings are flat. The tree is walked with a stack of our own: it can be deep. */
struct bs_stack { value *v; uintnat n, cap; };

static inline void bs_push(struct bs_stack *st, value v) {
  if (st->n == st->cap) {
    st->cap = st->cap ? 2 * st->cap : 64;
    st->v = realloc(st->v, st->cap * sizeof(value));
    if (st->v == NULL) abort();
  }
  st->v[st->n++] = v;
}

/* Walks the leaves of [t] in order: copies them to [dst] if it is not NULL, and returns
   the number of their bytes */
static inline uintnat bs_tree_walk(struct bs_stack *st, value t, unsigned char *dst) {
  uintnat n = 0;
  st->n = 0;
  bs_push(st, t);
  while (st->n > 0) {
    value u = st->v[--st->n];
    if (Tag_val(u) == 0) {
      value s = Field(u, 0);
      if (dst) dst = bs_copy(dst, s); else n += bs_len(s);
    } else {
      bs_push(st, Field(u, 1));
      bs_push(st, Field(u, 0));
    }
  }
  return n;
}

static inline value bs_tree_to_string(struct thread_info *ti, value t) {
  struct bs_stack st = { NULL, 0, 0 };
  uintnat n = bs_tree_walk(&st, t, NULL);
  value roots[1] = { t };
  value r = bs_alloc(ti, n, roots, 1);
  bs_tree_walk(&st, roots[0], (unsigned char *) r);
  free(st.v);
  return r;
}

#endif
