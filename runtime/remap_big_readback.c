/* The readback of the numbers of remap_big.h: see remap_big_readback.h. A number is read
   from its sign and the limbs of its absolute value, least significant first. */

#include "remap_big.h"
#include "remap_big_readback.h"

#define LIMB_BITS (8 * (int) sizeof(uintnat))

/* The sign of a number, and the limbs of its absolute value, in [buf] for a small number */
static int rb_magnitude(value v, uintnat *buf, const uintnat **limbs, size_t *n) {
  if (RB_SMALL(v)) {
    intnat x = RB_INT(v);
    *buf = (uintnat) (x < 0 ? -x : x);
    *limbs = buf;
    *n = x == 0 ? 0 : 1;
    return x < 0 ? -1 : x > 0;
  }
  intnat size = RB_SIZE(v);
  *limbs = RB_LIMBS(v);
  *n = (size_t) (size < 0 ? -size : size);
  return size < 0 ? -1 : 1;
}

/* The positive of the limbs [limbs], [n] > 0, the last one non-zero: xH for its most
   significant bit, under xI or xO for each of the next ones */
static constr rb_positive_of_limbs(const uintnat *limbs, size_t n) {
  constr pos = rocq_global("Corelib.Numbers.BinNums.positive");
  constr xI = rocq_constructor(pos, 0), xO = rocq_constructor(pos, 1);
  constr t = rocq_constructor(pos, 2);
  int top = LIMB_BITS - 1 - __builtin_clzl(limbs[n - 1]);
  for (size_t i = n; i-- > 0;) {
    for (int j = (i == n - 1 ? top : LIMB_BITS) - 1; j >= 0; j--)
      t = rocq_app1((limbs[i] >> j) & 1 ? xI : xO, t);
  }
  return t;
}

constr rb_readback_positive(value v) {
  uintnat buf; const uintnat *limbs; size_t n;
  if (rb_magnitude(v, &buf, &limbs, &n) <= 0)
    rocq_readback_error("rb_readback_positive: the number is not positive");
  return rb_positive_of_limbs(limbs, n);
}

constr rb_readback_N(value v) {
  uintnat buf; const uintnat *limbs; size_t n;
  int sign = rb_magnitude(v, &buf, &limbs, &n);
  constr N = rocq_global("Corelib.Numbers.BinNums.N");
  if (sign < 0) rocq_readback_error("rb_readback_N: the number is negative");
  if (sign == 0) return rocq_constructor(N, 0);
  return rocq_app1(rocq_constructor(N, 1), rb_positive_of_limbs(limbs, n));
}

constr rb_readback_Z(value v) {
  uintnat buf; const uintnat *limbs; size_t n;
  int sign = rb_magnitude(v, &buf, &limbs, &n);
  constr Z = rocq_global("Corelib.Numbers.BinNums.Z");
  if (sign == 0) return rocq_constructor(Z, 0);
  return rocq_app1(rocq_constructor(Z, sign > 0 ? 1 : 2), rb_positive_of_limbs(limbs, n));
}

/* S (S ... O): only for the numbers below 2^24, whose terms are not too large */
constr rb_readback_nat(value v) {
  if (!RB_SMALL(v) || RB_INT(v) < 0 || RB_INT(v) >= (1 << 24))
    rocq_readback_error("rb_readback_nat: the number is negative, or too large (2^24 or more) \
to be a term of nat");
  constr nat = rocq_global("Corelib.Init.Datatypes.nat");
  constr S = rocq_constructor(nat, 1);
  constr t = rocq_constructor(nat, 0);
  for (intnat i = RB_INT(v); i > 0; i--) t = rocq_app1(S, t);
  return t;
}
