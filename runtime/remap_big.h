/* The binary numbers positive, N and Z, and nat, as integers of arbitrary size, for the
   variants of the bootstrapped compiler and checker that remap them (remap_big.v): a
   number is either small, the tagged integer 2n+1 of a primitive integer n in
   [-2^62, 2^62), or big, a block of the heap that holds its digits, which GMP computes
   with. The representation is canonical: a number that is small is never a block.

   A big number is a block of tag RB_TAG, which the collector does not scan, whose first
   word is the signed number of its limbs (negative for a negative number, as in GMP's
   mpz_t) and the next ones its limbs, the least significant first, with a non-zero
   most significant limb. OCaml reads it as an abstract block (its tag is Abstract_tag).

   positive, N and nat use the nonnegative numbers, Z all of them. The operations are
   the ones of the Rocq definitions that remap_big.v registers; their names say which
   type they are specific to (rb_pos_, rb_N_, rb_Z_), the others agree on all the types.
   The ones that can return a new big number take the thread_info: they allocate it in
   the heap, and can call the collector, after they have read their arguments, which
   they do not use afterwards. The fast paths, on small numbers, are defined here, to be
   inlined in the code that CertiRocq generates; the slow paths are in remap_big.c. */

#ifndef REMAP_BIG_H
#define REMAP_BIG_H

#include "values.h"
#include "gc_stack.h"

#define RB_TAG No_scan_tag

/* Whether a number is small, the integer of a small number, the small number of an
   integer in [-2^62, 2^62) */
#define RB_SMALL(v) (((v) & 1) != 0)
#define RB_INT(v) ((intnat) (v) >> 1)
#define RB_VAL(n) ((value) (((uintnat) (n) << 1) | 1))
/* Both numbers are small */
#define RB_SMALL2(x, y) (((x) & (y) & 1) != 0)

/* The signed number of limbs of a big number, and its limbs */
#define RB_SIZE(v) (((intnat *) (v))[0])
#define RB_LIMBS(v) (((uintnat *) (v)) + 1)

/* The constructors of comparison and bool, as CertiRocq represents them */
#define RB_EQ ((value) 1)
#define RB_LT ((value) 3)
#define RB_GT ((value) 5)
#define RB_BOOL(b) ((value) ((b) ? 3 : 1))

/* The operations of the slow paths */
enum rb_op {
  /* binary */
  RB_ADD, RB_ADD_CARRY, RB_SUB, RB_POS_SUB, RB_N_SUB, RB_MUL,
  RB_FDIV, RB_FMOD, RB_TDIV, RB_TREM,
  RB_LAND, RB_LOR, RB_LXOR, RB_LDIFF, RB_SHIFTL, RB_SHIFTR, RB_POW,
  /* unary */
  RB_SUCC, RB_PRED, RB_POS_PRED, RB_N_PRED, RB_DOUBLE, RB_SUCC_DOUBLE, RB_PRED_DOUBLE,
  RB_OPP, RB_ABS, RB_HALF, RB_HALF_UP, RB_UINT63_TO_Z
};

/* The result of an operation, by GMP, for the arguments that are not both small, or
   whose result is not small */
extern value rb_slow2(struct thread_info *ti, enum rb_op op, value x, value y);
extern value rb_slow1(struct thread_info *ti, enum rb_op op, value x);
/* The comparison of two numbers that are not both small, as -1, 0 or 1 */
extern int rb_cmp_slow(value x, value y);
/* The primitive integer of a big number, modulo 2^63 */
extern value rb_slow_uint63_of_Z(value x);

#define RB_LIKELY(c) __builtin_expect((c), 1)

/* Comparisons */
static inline int rb_cmp(value x, value y) {
  if (RB_SMALL2(x, y)) return x < y ? -1 : x > y;
  return rb_cmp_slow(x, y);
}
static inline value rb_compare(value x, value y) {
  int c = rb_cmp(x, y);
  return c == 0 ? RB_EQ : (c < 0 ? RB_LT : RB_GT);
}
/* A small number is never equal to a big one */
static inline value rb_eqb(value x, value y) {
  return RB_BOOL(x == y || (!RB_SMALL(x | y) && rb_cmp_slow(x, y) == 0));
}
static inline value rb_leb(value x, value y) { return RB_BOOL(rb_cmp(x, y) <= 0); }
static inline value rb_ltb(value x, value y) { return RB_BOOL(rb_cmp(x, y) < 0); }
static inline value rb_Z_geb(value x, value y) { return RB_BOOL(rb_cmp(x, y) >= 0); }
static inline value rb_Z_gtb(value x, value y) { return RB_BOOL(rb_cmp(x, y) > 0); }
static inline value rb_max(value x, value y) { return rb_cmp(x, y) < 0 ? y : x; }
static inline value rb_min(value x, value y) { return rb_cmp(y, x) < 0 ? y : x; }
static inline value rb_pos_compare_cont(value r, value x, value y) {
  int c = rb_cmp(x, y);
  return c == 0 ? r : (c < 0 ? RB_LT : RB_GT);
}

/* Tests, for the eliminators */
static inline int rb_neg(value x) { return RB_SMALL(x) ? x < RB_VAL(0) : RB_SIZE(x) < 0; }
static inline int rb_odd_(value x) { return RB_SMALL(x) ? (x >> 1) & 1 : RB_LIMBS(x)[0] & 1; }
static inline value rb_is_zero(value x) { return RB_BOOL(x == RB_VAL(0)); }
static inline value rb_is_one(value x) { return RB_BOOL(x == RB_VAL(1)); }
static inline value rb_is_neg(value x) { return RB_BOOL(rb_neg(x)); }
static inline value rb_even(value x) { return RB_BOOL(!rb_odd_(x)); }
static inline value rb_odd(value x) { return RB_BOOL(rb_odd_(x)); }

/* The operations that return one of their arguments or a small number */
static inline value rb_id(value x) { return x; }
static inline value rb_sgn(value x) {
  return x == RB_VAL(0) ? x : (rb_neg(x) ? RB_VAL(-1) : RB_VAL(1));
}
static inline value rb_Z_to_N(value x) { return rb_neg(x) ? RB_VAL(0) : x; }
static inline value rb_Z_to_pos(value x) { return rb_neg(x) || x == RB_VAL(0) ? RB_VAL(1) : x; }
static inline value rb_uint63_of_Z(value x) { return RB_SMALL(x) ? x : rb_slow_uint63_of_Z(x); }

/* Additions and subtractions. On small numbers, the sum of [2x+1] and [2y] (resp. the
   difference) overflows exactly when [x+y] is not small */
#define RB_ARITH2(name, op, small)                                              \
  static inline value name(struct thread_info *ti, value x, value y) {          \
    value r;                                                                    \
    if (RB_LIKELY(RB_SMALL2(x, y) && !(small))) return r;                      \
    return rb_slow2(ti, op, x, y);                                              \
  }
#define RB_ARITH1(name, op, small)                                              \
  static inline value name(struct thread_info *ti, value x) {                   \
    value r;                                                                    \
    if (RB_LIKELY(RB_SMALL(x) && !(small))) return r;                          \
    return rb_slow1(ti, op, x);                                                 \
  }

RB_ARITH2(rb_add, RB_ADD, __builtin_add_overflow(x, y - 1, &r))
RB_ARITH2(rb_sub, RB_SUB, __builtin_sub_overflow(x, y - 1, &r))
RB_ARITH2(rb_pos_add_carry, RB_ADD_CARRY,
          __builtin_add_overflow(x, y - 1, &r) || __builtin_add_overflow(r, 2, &r))
RB_ARITH2(rb_mul, RB_MUL,
          (__builtin_mul_overflow(RB_INT(x), y - 1, &r) || (r += 1, 0)))
/* Pos.sub and N.sub (and Nat.sub) cut off at 1 and at 0 */
RB_ARITH2(rb_pos_sub, RB_POS_SUB, (r = x <= y ? RB_VAL(1) : x - y + 1, 0))
RB_ARITH2(rb_N_sub, RB_N_SUB, (r = x <= y ? RB_VAL(0) : x - y + 1, 0))

RB_ARITH1(rb_succ, RB_SUCC, __builtin_add_overflow(x, 2, &r))
RB_ARITH1(rb_pred, RB_PRED, __builtin_sub_overflow(x, 2, &r))
RB_ARITH1(rb_pos_pred, RB_POS_PRED, (r = x == RB_VAL(1) ? x : x - 2, 0))
RB_ARITH1(rb_N_pred, RB_N_PRED, (r = x == RB_VAL(0) ? x : x - 2, 0))
RB_ARITH1(rb_double, RB_DOUBLE, __builtin_add_overflow(x, x - 1, &r))
RB_ARITH1(rb_succ_double, RB_SUCC_DOUBLE,
          __builtin_add_overflow(x, x, &r) || __builtin_add_overflow(r, 1, &r))
RB_ARITH1(rb_pred_double, RB_PRED_DOUBLE,
          __builtin_add_overflow(x, x - 1, &r) || __builtin_sub_overflow(r, 2, &r))
RB_ARITH1(rb_opp, RB_OPP, __builtin_sub_overflow((value) 2, x, &r))
RB_ARITH1(rb_abs, RB_ABS, (x < RB_VAL(0) ? __builtin_sub_overflow((value) 2, x, &r) : (r = x, 0)))
/* Halves, rounded down (Pos.div2, N.div2, Z.div2: Pos.div2 1 = 1) and up (Pos.div2_up) */
RB_ARITH1(rb_half, RB_HALF, (r = RB_VAL(RB_INT(x) >> 1), 0))
RB_ARITH1(rb_pos_div2, RB_HALF, (r = x == RB_VAL(1) ? x : RB_VAL(RB_INT(x) >> 1), 0))
RB_ARITH1(rb_pos_div2_up, RB_HALF_UP, (r = RB_VAL((RB_INT(x) + 1) >> 1), 0))
/* Uint63.to_Z: the unsigned integer of a primitive integer, which is small below 2^62 */
RB_ARITH1(rb_uint63_to_Z, RB_UINT63_TO_Z, (r = x, x < 0))

/* The bitwise operations, in two's complement on Z */
RB_ARITH2(rb_land, RB_LAND, (r = x & y, 0))
RB_ARITH2(rb_lor, RB_LOR, (r = x | y, 0))
RB_ARITH2(rb_lxor, RB_LXOR, (r = (x ^ y) | 1, 0))
RB_ARITH2(rb_ldiff, RB_LDIFF, (r = (x & ~y) | 1, 0))

/* The divisions: rounded down (N.div, Z.div, with the remainders N.modulo, Z.modulo,
   which have the sign of the divisor) and towards 0 (Z.quot, Z.rem, with the sign of the
   dividend). By 0, the quotients are 0 and the remainders the dividend. The only small
   quotient that is not small is (-2^62) / (-1). */
static inline value rb_Z_div(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y) && y != RB_VAL(-1))) {
    intnat a = RB_INT(x), b = RB_INT(y), q;
    if (b == 0) return RB_VAL(0);
    q = a / b;
    if ((a % b != 0) && ((a < 0) != (b < 0))) q--;
    return RB_VAL(q);
  }
  return rb_slow2(ti, RB_FDIV, x, y);
}
static inline value rb_Z_modulo(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y))) {
    intnat a = RB_INT(x), b = RB_INT(y), r;
    if (b == 0) return x;
    r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) r += b;
    return RB_VAL(r);
  }
  return rb_slow2(ti, RB_FMOD, x, y);
}
static inline value rb_Z_quot(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y) && y != RB_VAL(-1)))
    return y == RB_VAL(0) ? RB_VAL(0) : RB_VAL(RB_INT(x) / RB_INT(y));
  return rb_slow2(ti, RB_TDIV, x, y);
}
static inline value rb_Z_rem(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y)))
    return y == RB_VAL(0) ? x : RB_VAL(RB_INT(x) % RB_INT(y));
  return rb_slow2(ti, RB_TREM, x, y);
}
/* On nonnegative numbers, the two roundings agree */
static inline value rb_N_div(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y)))
    return y == RB_VAL(0) ? RB_VAL(0) : RB_VAL(RB_INT(x) / RB_INT(y));
  return rb_slow2(ti, RB_FDIV, x, y);
}
static inline value rb_N_modulo(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y)))
    return y == RB_VAL(0) ? x : RB_VAL(RB_INT(x) % RB_INT(y));
  return rb_slow2(ti, RB_FMOD, x, y);
}

/* The shifts, of Z (by a negative amount, they shift the other way) and of N. Shifting
   right rounds down. */
static inline value rb_shiftl(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y))) {
    intnat n = RB_INT(x), k = RB_INT(y);
    if (n == 0) return x;
    if (k >= 0 && k < 62 && ((n >> (62 - k)) == 0 || (n >> (62 - k)) == -1))
      return RB_VAL((uintnat) n << k);
    if (k < 0) return RB_VAL(k <= -63 ? (n < 0 ? -1 : 0) : n >> -k);
  }
  return rb_slow2(ti, RB_SHIFTL, x, y);
}
static inline value rb_shiftr(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y) && y >= RB_VAL(0))) {
    intnat n = RB_INT(x), k = RB_INT(y);
    return RB_VAL(k >= 63 ? (n < 0 ? -1 : 0) : n >> k);
  }
  return rb_slow2(ti, RB_SHIFTR, x, y);
}

/* N.pow and Nat.pow, by squaring */
static inline value rb_pow(struct thread_info *ti, value x, value y) {
  if (RB_LIKELY(RB_SMALL2(x, y))) {
    intnat b = RB_INT(x), e = RB_INT(y), r = 1;
    const intnat lim = (intnat) 1 << 62;
    while (e > 0) {
      if ((e & 1) && (__builtin_mul_overflow(r, b, &r) || r >= lim)) goto slow;
      e >>= 1;
      if (e > 0 && (__builtin_mul_overflow(b, b, &b) || b >= lim)) goto slow;
    }
    return RB_VAL(r);
  }
 slow:
  return rb_slow2(ti, RB_POW, x, y);
}

#endif
