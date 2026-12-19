/* The slow paths of the operations of remap_big.h, with GMP: on big numbers, and on
   small numbers whose result is not small. The arguments are read in place, as
   read-only mpz_t; the result is computed in an mpz_t of GMP's own, then copied to a new
   block of the heap if it is not small. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>
#include "remap_big.h"

_Static_assert(sizeof(mp_limb_t) == sizeof(value), "a GMP limb is a word");

/* The mpz_t of a number, read only. A small number's single limb is in buf. */
static void rb_get(value v, mpz_t z, mp_limb_t *buf) {
  if (RB_SMALL(v)) {
    intnat n = RB_INT(v);
    buf[0] = n < 0 ? - (mp_limb_t) n : (mp_limb_t) n;
    mpz_roinit_n(z, buf, n < 0 ? -1 : n > 0);
  } else
    mpz_roinit_n(z, (const mp_limb_t *) RB_LIMBS(v), RB_SIZE(v));
}

static void rb_abort(const char *msg) __attribute__((noreturn, cold));
static void rb_abort(const char *msg) {
  fprintf(stderr, "remap_big: %s\n", msg);
  abort();
}

/* The number of an mpz_t, which it clears. Allocating the block can call the collector,
   which can move the arguments of the operation: they must not be read any more. */
static value rb_make(struct thread_info *ti, mpz_t r) {
  size_t n = mpz_size(r);
  int neg = mpz_sgn(r) < 0;
  value *p;
  if (n <= 1) {
    mp_limb_t l = n == 0 ? 0 : mpz_getlimbn(r, 0);
    const mp_limb_t half = (mp_limb_t) 1 << 62;
    if (neg ? l <= half : l < half) {
      mpz_clear(r);
      return RB_VAL(neg ? - (intnat) (l - 1) - 1 : (intnat) l);
    }
  }
  if (n + 2 > (size_t) (ti->limit - ti->alloc)) {
    ti->nalloc = n + 2;
    garbage_collect(ti);
  }
  p = ti->alloc;
  ti->alloc += n + 2;
  p[0] = (value) (((header_t) (n + 1) << 10) | RB_TAG);
  p[1] = (value) (neg ? - (intnat) n : (intnat) n);
  memcpy(p + 2, mpz_limbs_read(r), n * sizeof(mp_limb_t));
  mpz_clear(r);
  return (value) (p + 1);
}

/* A shift amount, which must be below 2^32 for GMP: larger shifts left would not fit in
   memory. Shifts right by more give 0 or -1, as they do by 2^32. */
static mp_bitcnt_t rb_shift_amount(mpz_t k, int left) {
  if (mpz_cmp_ui(k, 1UL << 32) < 0) return mpz_get_ui(k);
  if (left) rb_abort("shift too large");
  return 1UL << 32;
}

value rb_slow2(struct thread_info *ti, enum rb_op op, value x, value y) {
  mp_limb_t bx[1], by[1];
  mpz_t a, b, r;
  rb_get(x, a, bx);
  rb_get(y, b, by);
  mpz_init(r);
  switch (op) {
  case RB_ADD: mpz_add(r, a, b); break;
  case RB_ADD_CARRY: mpz_add(r, a, b); mpz_add_ui(r, r, 1); break;
  case RB_SUB: mpz_sub(r, a, b); break;
  case RB_POS_SUB:
    if (mpz_cmp(a, b) <= 0) mpz_set_ui(r, 1); else mpz_sub(r, a, b);
    break;
  case RB_N_SUB:
    if (mpz_cmp(a, b) <= 0) mpz_set_ui(r, 0); else mpz_sub(r, a, b);
    break;
  case RB_MUL: mpz_mul(r, a, b); break;
  case RB_FDIV: if (mpz_sgn(b) != 0) mpz_fdiv_q(r, a, b); break;
  case RB_FMOD: if (mpz_sgn(b) != 0) mpz_fdiv_r(r, a, b); else mpz_set(r, a); break;
  case RB_TDIV: if (mpz_sgn(b) != 0) mpz_tdiv_q(r, a, b); break;
  case RB_TREM: if (mpz_sgn(b) != 0) mpz_tdiv_r(r, a, b); else mpz_set(r, a); break;
  case RB_LAND: mpz_and(r, a, b); break;
  case RB_LOR: mpz_ior(r, a, b); break;
  case RB_LXOR: mpz_xor(r, a, b); break;
  case RB_LDIFF: mpz_com(r, b); mpz_and(r, a, r); break;
  case RB_SHIFTL:
  case RB_SHIFTR: {
    /* Shifting left by a negative amount shifts right, and conversely. Shifting 0 gives
       0 (r), by any amount. */
    int left = (op == RB_SHIFTL) == (mpz_sgn(b) >= 0);
    mpz_t k;
    if (mpz_sgn(a) == 0) break;
    mpz_roinit_n(k, b->_mp_d, mpz_size(b));
    if (left) mpz_mul_2exp(r, a, rb_shift_amount(k, 1));
    else mpz_fdiv_q_2exp(r, a, rb_shift_amount(k, 0));
    break;
  }
  case RB_POW:
    if (mpz_cmp_ui(a, 1) <= 0) mpz_set_ui(r, mpz_sgn(b) == 0 || mpz_sgn(a) != 0);
    else if (mpz_fits_ulong_p(b) && mpz_get_ui(b) < (1UL << 32)) mpz_pow_ui(r, a, mpz_get_ui(b));
    else rb_abort("power too large");
    break;
  default: rb_abort("unknown binary operation");
  }
  return rb_make(ti, r);
}

value rb_slow1(struct thread_info *ti, enum rb_op op, value x) {
  mp_limb_t bx[1];
  mpz_t a, r;
  if (op == RB_UINT63_TO_Z) {
    /* x is a primitive integer, at least 2^62 as an unsigned one */
    mpz_init_set_ui(r, (uintnat) x >> 1);
    return rb_make(ti, r);
  }
  rb_get(x, a, bx);
  mpz_init(r);
  switch (op) {
  case RB_SUCC: mpz_add_ui(r, a, 1); break;
  case RB_PRED: mpz_sub_ui(r, a, 1); break;
  case RB_POS_PRED: if (mpz_cmp_ui(a, 1) == 0) mpz_set(r, a); else mpz_sub_ui(r, a, 1); break;
  case RB_N_PRED: if (mpz_sgn(a) == 0) mpz_set(r, a); else mpz_sub_ui(r, a, 1); break;
  case RB_DOUBLE: mpz_mul_2exp(r, a, 1); break;
  case RB_SUCC_DOUBLE: mpz_mul_2exp(r, a, 1); mpz_add_ui(r, r, 1); break;
  case RB_PRED_DOUBLE: mpz_mul_2exp(r, a, 1); mpz_sub_ui(r, r, 1); break;
  case RB_OPP: mpz_neg(r, a); break;
  case RB_ABS: mpz_abs(r, a); break;
  case RB_HALF: mpz_fdiv_q_2exp(r, a, 1); break;
  case RB_HALF_UP: mpz_cdiv_q_2exp(r, a, 1); break;
  default: rb_abort("unknown unary operation");
  }
  return rb_make(ti, r);
}

int rb_cmp_slow(value x, value y) {
  mp_limb_t bx[1], by[1];
  mpz_t a, b;
  int c;
  rb_get(x, a, bx);
  rb_get(y, b, by);
  c = mpz_cmp(a, b);
  return c < 0 ? -1 : c > 0;
}

/* The two's complement of a big number, modulo 2^63 */
value rb_slow_uint63_of_Z(value x) {
  uintnat l = RB_LIMBS(x)[0];
  if (RB_SIZE(x) < 0) l = - l;
  return (value) ((l << 1) | 1);
}
