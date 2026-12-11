/* The readback of the strings of remap_string.h: see remap_string_readback.h */

#include "remap_string.h"
#include "remap_string_readback.h"

/* String b1 (String b2 ... EmptyString), where each byte is the constructor of its
   number. The bytes are copied first: the callbacks can run OCaml's collector, which
   does not move the string, but the copy keeps the loop simple for both
   representations. */
constr bs_readback(value s) {
  uintnat n = bs_len(s);
  unsigned char *buf = malloc(n == 0 ? 1 : n);
  if (buf == NULL) rocq_readback_error("bs_readback: out of memory");
  bs_copy(buf, s);
  constr t = rocq_global("MetaRocq.Utils.bytestring.String.t");
  constr byte = rocq_global("Corelib.Init.Byte.byte");
  constr cons = rocq_constructor(t, 1);
  constr r = rocq_constructor(t, 0);
  for (uintnat i = n; i-- > 0;) {
    constr args[2] = { rocq_constructor(byte, buf[i]), r };
    r = rocq_app(cons, 2, args);
  }
  free(buf);
  return r;
}
