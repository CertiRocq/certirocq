#ifndef REMAP_INT_H
#define REMAP_INT_H

#include "values.h"

/* The arithmetic of positive, N, Z and nat on primitive integers, for the fast (unsafe)
   mode of vochk (see remap_int.v and remap_nat.v): the values of these types are 63-bit
   signed integers, tagged as primitive integers. Positives and naturals must stay below
   2^62, integers in [-2^62, 2^62). The additions, subtractions, multiplications, powers
   and shifts abort the program when they overflow; the constructors do not check.

   The operations are defined here, so that the C compiler can inline them in the code
   that CertiRocq generates, which includes this file: with the storage class
   REMAP_INT_DEF, static inline by default. remap_int.c defines it as empty before
   including this file, and so holds their external definitions. */

#ifndef REMAP_INT_DEF
#define REMAP_INT_DEF static inline
#endif

/* Prints that the operation op overflowed and aborts (remap_int.c) */
extern void ri_overflow(const char *op) __attribute__((noreturn, cold));

/* A value [v] is the tagged integer [2 n + 1], [n] signed */
#define RI_INT(v) ((intnat) (v) >> 1)                       /* the integer of a value */
#define RI_VAL(n) ((value) (((uintnat) (n) << 1) | 1))      /* the value of an integer */

/* The constructors of comparison and bool, as CertiRocq represents them */
#define RI_EQ ((value) 1)
#define RI_LT ((value) 3)
#define RI_GT ((value) 5)
#define RI_BOOL(b) ((value) ((b) ? 3 : 1))

/* [x + y] and [x - y] on values: the sum of [2 x + 1] and [2 y] (resp. difference)
   overflows exactly when [x + y] overflows 63 bits */
static inline value ri__add(value x, value y, const char *op) {
  value r;
  if (__builtin_add_overflow(x, y - 1, &r)) ri_overflow(op);
  return r;
}
static inline value ri__sub(value x, value y, const char *op) {
  value r;
  if (__builtin_sub_overflow(x, y - 1, &r)) ri_overflow(op);
  return r;
}
static inline value ri__mul(value x, value y, const char *op) {
  value r;
  if (__builtin_mul_overflow(RI_INT(x), y - 1, &r)) ri_overflow(op);
  return r + 1;
}

/* Shared by positive, N, Z and nat */
REMAP_INT_DEF value ri_compare(value x, value y) { return x == y ? RI_EQ : (x < y ? RI_LT : RI_GT); }
REMAP_INT_DEF value ri_eqb(value x, value y) { return RI_BOOL(x == y); }
REMAP_INT_DEF value ri_leb(value x, value y) { return RI_BOOL(x <= y); }
REMAP_INT_DEF value ri_ltb(value x, value y) { return RI_BOOL(x < y); }
REMAP_INT_DEF value ri_max(value x, value y) { return x < y ? y : x; }
REMAP_INT_DEF value ri_min(value x, value y) { return y < x ? y : x; }
REMAP_INT_DEF value ri_succ(value x) { return ri__add(x, RI_VAL(1), "succ"); }
REMAP_INT_DEF value ri_pred(value x) { return ri__sub(x, RI_VAL(1), "pred"); }
REMAP_INT_DEF value ri_add(value x, value y) { return ri__add(x, y, "add"); }
REMAP_INT_DEF value ri_sub(value x, value y) { return ri__sub(x, y, "sub"); }
REMAP_INT_DEF value ri_mul(value x, value y) { return ri__mul(x, y, "mul"); }
REMAP_INT_DEF value ri_double(value x) { return ri__add(x, x, "double"); }
REMAP_INT_DEF value ri_succ_double(value x) { return ri__add(ri__add(x, x, "succ_double"), RI_VAL(1), "succ_double"); }
REMAP_INT_DEF value ri_pred_double(value x) { return ri__sub(ri__add(x, x, "pred_double"), RI_VAL(1), "pred_double"); }
REMAP_INT_DEF value ri_id(value x) { return x; }
REMAP_INT_DEF value ri_land(value x, value y) { return x & y; }
REMAP_INT_DEF value ri_lor(value x, value y) { return x | y; }
REMAP_INT_DEF value ri_lxor(value x, value y) { return (x ^ y) | 1; }
REMAP_INT_DEF value ri_ldiff(value x, value y) { return (x & ~y) | 1; }
REMAP_INT_DEF value ri_even(value x) { return RI_BOOL(!(RI_INT(x) & 1)); }
REMAP_INT_DEF value ri_odd(value x) { return RI_BOOL(RI_INT(x) & 1); }

/* positive */
REMAP_INT_DEF value ri_pos_succ(value x) { return ri__add(x, RI_VAL(1), "Pos.succ"); }
REMAP_INT_DEF value ri_pos_pred(value x) { return x == RI_VAL(1) ? x : x - 2; }
REMAP_INT_DEF value ri_pos_add(value x, value y) { return ri__add(x, y, "Pos.add"); }
REMAP_INT_DEF value ri_pos_add_carry(value x, value y) { return ri__add(ri__add(x, y, "Pos.add_carry"), RI_VAL(1), "Pos.add_carry"); }
REMAP_INT_DEF value ri_pos_pred_double(value x) { return ri__add(x, x, "Pos.pred_double") - 2; }
REMAP_INT_DEF value ri_pos_pred_N(value x) { return x - 2; }
REMAP_INT_DEF value ri_pos_sub(value x, value y) { return x <= y ? RI_VAL(1) : x - y + 1; }
REMAP_INT_DEF value ri_pos_mul(value x, value y) { return ri__mul(x, y, "Pos.mul"); }
REMAP_INT_DEF value ri_pos_div2(value x) { return x == RI_VAL(1) ? x : RI_VAL(RI_INT(x) >> 1); }
REMAP_INT_DEF value ri_pos_div2_up(value x) { return RI_VAL((RI_INT(x) + 1) >> 1); }
REMAP_INT_DEF value ri_pos_compare_cont(value r, value x, value y) { return x == y ? r : (x < y ? RI_LT : RI_GT); }

/* N (and nat, remap_nat.v) */
REMAP_INT_DEF value ri_N_succ(value x) { return ri__add(x, RI_VAL(1), "N.succ"); }
REMAP_INT_DEF value ri_N_pred(value x) { return x == RI_VAL(0) ? x : x - 2; }
REMAP_INT_DEF value ri_N_sub(value x, value y) { return x <= y ? RI_VAL(0) : x - y + 1; }
REMAP_INT_DEF value ri_N_double(value x) { return ri__add(x, x, "N.double"); }
REMAP_INT_DEF value ri_N_succ_double(value x) { return ri__add(ri__add(x, x, "N.succ_double"), RI_VAL(1), "N.succ_double"); }
REMAP_INT_DEF value ri_N_div2(value x) { return RI_VAL(RI_INT(x) >> 1); }
REMAP_INT_DEF value ri_N_div(value x, value y) { return y == RI_VAL(0) ? RI_VAL(0) : RI_VAL(RI_INT(x) / RI_INT(y)); }
REMAP_INT_DEF value ri_N_modulo(value x, value y) { return y == RI_VAL(0) ? x : RI_VAL(RI_INT(x) % RI_INT(y)); }
REMAP_INT_DEF value ri_N_shiftl(value x, value y) {
  intnat n = RI_INT(x), k = RI_INT(y);
  if (n == 0) return x;
  if (k >= 62 || (n >> (62 - k)) != 0) ri_overflow("N.shiftl");
  return RI_VAL((uintnat) n << k);
}
REMAP_INT_DEF value ri_N_shiftr(value x, value y) { intnat k = RI_INT(y); return k >= 63 ? RI_VAL(0) : RI_VAL(RI_INT(x) >> k); }

/* N and nat: [x ^ y], by squaring */
REMAP_INT_DEF value ri_pow(value x, value y) {
  intnat b = RI_INT(x), e = RI_INT(y), r = 1;
  while (e > 0) {
    if (e & 1) { if (__builtin_mul_overflow(r, b, &r) || r >= ((intnat) 1 << 62)) ri_overflow("pow"); }
    e >>= 1;
    if (e > 0 && (__builtin_mul_overflow(b, b, &b) || b >= ((intnat) 1 << 62))) ri_overflow("pow");
  }
  return RI_VAL(r);
}

/* Z */
REMAP_INT_DEF value ri_opp(value x) { return ri__sub(RI_VAL(0), x, "Z.opp"); }
REMAP_INT_DEF value ri_abs(value x) { return x < RI_VAL(0) ? ri__sub(RI_VAL(0), x, "Z.abs") : x; }
REMAP_INT_DEF value ri_sgn(value x) { return x == RI_VAL(0) ? x : (x < RI_VAL(0) ? RI_VAL(-1) : RI_VAL(1)); }
REMAP_INT_DEF value ri_Z_geb(value x, value y) { return RI_BOOL(x >= y); }
REMAP_INT_DEF value ri_Z_gtb(value x, value y) { return RI_BOOL(x > y); }
REMAP_INT_DEF value ri_Z_to_N(value x) { return x < RI_VAL(0) ? RI_VAL(0) : x; }
REMAP_INT_DEF value ri_Z_to_pos(value x) { return x <= RI_VAL(0) ? RI_VAL(1) : x; }
/* Floor division and its remainder, which has the sign of the divisor; by 0: 0 and x */
REMAP_INT_DEF value ri_Z_div(value x, value y) {
  intnat a = RI_INT(x), b = RI_INT(y), q;
  if (b == 0) return RI_VAL(0);
  q = a / b;
  if ((a % b != 0) && ((a < 0) != (b < 0))) q--;
  return RI_VAL(q);
}
REMAP_INT_DEF value ri_Z_modulo(value x, value y) {
  intnat a = RI_INT(x), b = RI_INT(y), r;
  if (b == 0) return x;
  r = a % b;
  if (r != 0 && ((r < 0) != (b < 0))) r += b;
  return RI_VAL(r);
}
/* Truncated division and its remainder, which has the sign of the dividend */
REMAP_INT_DEF value ri_Z_quot(value x, value y) { return y == RI_VAL(0) ? RI_VAL(0) : RI_VAL(RI_INT(x) / RI_INT(y)); }
REMAP_INT_DEF value ri_Z_rem(value x, value y) { return y == RI_VAL(0) ? x : RI_VAL(RI_INT(x) % RI_INT(y)); }
REMAP_INT_DEF value ri_Z_div2(value x) { return RI_VAL(RI_INT(x) >> 1); }
/* The shifts by a negative amount shift the other way */
REMAP_INT_DEF value ri_Z_shiftl(value x, value y);
REMAP_INT_DEF value ri_Z_shiftr(value x, value y) {
  intnat n = RI_INT(x), k = RI_INT(y);
  if (k < 0) return ri_Z_shiftl(x, RI_VAL(-k));
  return k >= 63 ? RI_VAL(n < 0 ? -1 : 0) : RI_VAL(n >> k);
}
REMAP_INT_DEF value ri_Z_shiftl(value x, value y) {
  intnat n = RI_INT(x), k = RI_INT(y);
  if (k < 0) return ri_Z_shiftr(x, RI_VAL(-k));
  if (n == 0) return x;
  if (k >= 62 || ((n >> (62 - k)) != 0 && (n >> (62 - k)) != -1)) ri_overflow("Z.shiftl");
  return RI_VAL((uintnat) n << k);
}

/* Uint63.to_Z: the unsigned integer, which must be below 2^62 */
REMAP_INT_DEF value ri_uint63_to_Z(value x) {
  if (x < 0) ri_overflow("Uint63.to_Z");
  return x;
}

#endif
