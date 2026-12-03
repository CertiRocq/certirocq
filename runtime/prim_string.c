#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "certirocq_gc.h"
#include "prim_int63.h"

#define String_tag 252

typedef value primstring;

#define trace(...) // printf(__VA_ARGS__)

intnat prim_strlen(primstring s) {
  // number_of_words_in_block * sizeof(word) - last_byte_of_block - 1
  /* returns a number of bytes (chars) */
  intnat temp;
  temp = Bosize_val(s) - 1;
  return temp - Byte (s, temp);
}

/* PrimString.compare: the lexicographic order on the (unsigned) bytes, as
   Rocq's specification (PrimStringAxioms.compare_spec) and OCaml's
   String.compare. The result is a [comparison], represented as the
   constructors Eq, Lt and Gt, i.e. 1, 3 and 5, as by prim_int63_compare. */
value prim_string_compare(primstring x, primstring y)
{
  trace("Calling prim_string_compare\n");
  intnat lenx = prim_strlen(x);
  intnat leny = prim_strlen(y);
  intnat len = lenx < leny ? lenx : leny;
  for (intnat i = 0; i < len; i++) {
    unsigned char cx = Byte_u(x, i), cy = Byte_u(y, i);
    if (cx != cy) return cx < cy ? 3 : 5;
  }
  if (lenx == leny) return 1;
  return lenx < leny ? 3 : 5;
}

/* Out of bound access gives 0 (PrimStringAxioms.get_spec). */
primint prim_string_get(primstring x, primint i)
{
  uintnat n = Unsigned_long_val(i);
  if (n < (uintnat) prim_strlen(x)) return Val_long(Byte_u(x, n));
  else return Val_long(0);
}

primint prim_string_length(primstring x)
{
  return Val_long(prim_strlen(x));
}

/* As Rocq's kernel (Pstring.max_length): the maximum length of an OCaml
   string on 32-bit systems. */
#define PSTRING_MAX_LENGTH 16777211

primint prim_string_max_length() {
  return Val_long(PSTRING_MAX_LENGTH);
}

/* Allocates a string of [len] bytes, with its header and padding: its bytes
   are left for the caller to fill. If the allocation collects, the heap
   values roots[0..nroots) are kept alive and updated (see prim_reserve). */
static primstring alloc_string(struct thread_info *tinfo, uintnat len,
                               value *roots, uintnat nroots)
{
  uintnat words = len / sizeof(value) + 1;
  uintnat last = words * sizeof(value) - 1;
  value *p;
  char *strp;
  prim_reserve(tinfo, words + 1, roots, nroots);
  p = tinfo->alloc;
  *p = String_tag | (words << 10);
  tinfo->alloc = p + words + 1;
  strp = (char *) (p + 1);
  /* Fill the remaining bytes with 0s. The last byte is the number of 0s
     to trim to compute the length. */
  memset(strp + len, 0, last - len);
  strp[last] = (char) (last - len);
  return (value) (p + 1);
}

value mk_ocaml_string (struct thread_info *tinfo, char* str) {
  uintnat len = strlen(str);
  primstring s = alloc_string(tinfo, len, NULL, 0);
  memcpy(Bp_val(s), str, len);
  return s;
}

/* A string of [min(n, PSTRING_MAX_LENGTH)] bytes [c land 255]. */
primstring prim_string_make(struct thread_info* tinfo, primint n, primint c) {
  uintnat len = Unsigned_long_val(n);
  primstring s;
  if (len > PSTRING_MAX_LENGTH) len = PSTRING_MAX_LENGTH;
  s = alloc_string(tinfo, len, NULL, 0);
  memset(Bp_val(s), (int) (Unsigned_long_val(c) & 255), len);
  return s;
}

/* The empty string if [from] is out of bounds, else the (at most) [len]
   bytes of [x] from [from]. */
primstring prim_string_sub(struct thread_info* tinfo, primstring x,
                           primint from, primint len) {
  uintnat lenx = prim_strlen(x);
  uintnat off = Unsigned_long_val(from);
  uintnat n = Unsigned_long_val(len);
  value roots[1] = { x };
  primstring s;
  if (off >= lenx) { off = 0; n = 0; }
  else if (n > lenx - off) n = lenx - off;
  s = alloc_string(tinfo, n, roots, 1);
  memcpy(Bp_val(s), Bp_val(roots[0]) + off, n);
  return s;
}

/* Only the longest prefix of [y] that keeps the result within PSTRING_MAX_LENGTH
   is used. */
primstring prim_string_cat(struct thread_info* tinfo, primstring x,
                           primstring y) {
  uintnat lenx = prim_strlen(x);
  uintnat leny = prim_strlen(y);
  value roots[2] = { x, y };
  primstring s;
  if (lenx + leny > PSTRING_MAX_LENGTH) leny = PSTRING_MAX_LENGTH - lenx;
  s = alloc_string(tinfo, lenx + leny, roots, 2);
  memcpy(Bp_val(s), Bp_val(roots[0]), lenx);
  memcpy(Bp_val(s) + lenx, Bp_val(roots[1]), leny);
  return s;
}
