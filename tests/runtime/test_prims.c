/* Unit tests of the C implementations of Rocq's primitive integers, floats,
   strings and arrays (runtime/prim_int63.c, prim_floats.c, prim_string.c,
   prim_array.c), called
   directly, without compiling a Rocq program. The expected values are those
   of Rocq's kernel (kernel/uint63_63.ml, float64_common.ml, pstring.ml) and
   of its test-suite (test-suite/primitive). tests/primitives checks the same
   primitives in programs compiled by CertiRocq.

   The collector is gc_stack.c, included below, wrapped so that every
   collection, also through garbage_collect_with_roots (certirocq_gc.c),
   poisons the part of the nursery it frees, and the older generations it
   empties: a primitive that uses its arguments (or a value it allocated)
   after a collection reads the poison, instead of a stale copy that happens
   to be intact. force_gc()
   makes the next allocation of a primitive collect.

   The malloc of gc_stack.c is test_malloc, which fails when fail_malloc is
   set: the creation of a generation then fails.

   Prints the failed checks and exits with status 1 if there are any. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <float.h>
#include <unistd.h>
#include <sys/wait.h>

static int fail_malloc = 0;
static void *test_malloc(size_t n) { return fail_malloc ? NULL : malloc(n); }

#define garbage_collect certirocq_real_garbage_collect
#define malloc test_malloc
#include "gc_stack.c"
#undef malloc
#undef garbage_collect

#include "prim_int63.h"
#include "prim_floats.h"
#include "prim_string.h"
#include "prim_array.h"

extern primfloat mk_float(struct thread_info *tinfo, double x);

static int collections = 0;

static void poison_nursery(struct thread_info *ti)
{
  memset(ti->alloc, 0xA5, (ti->limit - ti->alloc) * sizeof(value));
}

/* The generations that hold nothing, which a collection emptied, except for
   their remembered sets (from limit to rem_limit) */
static void poison_empty_generations(struct thread_info *ti)
{
  int i;
  for (i = 1; i < MAX_SPACES; i++) {
    struct space *s = ti->heap->spaces + i;
    if (s->start != NULL && s->next == s->start)
      memset(s->start, 0xA5, (s->limit - s->start) * sizeof(value));
  }
}

void garbage_collect(struct thread_info *ti)
{
  certirocq_real_garbage_collect(ti);
  collections++;
  poison_nursery(ti);
  poison_empty_generations(ti);
}

/* Its garbage_collect_with_roots calls the wrapper above. */
#include "certirocq_gc.c"

/* Fills the nursery (with unreachable data) so that the next allocation
   collects. */
static void force_gc(struct thread_info *ti) { ti->alloc = ti->limit; }

/* ------------------------------------------------------------------ */

static int checks = 0, failures = 0;

static void report(int ok, int line, const char *what)
{
  checks++;
  if (!ok) {
    failures++;
    printf("FAIL line %d: %s\n", line, what);
  }
}

#define CHECK(cond) report((cond), __LINE__, #cond)

typedef unsigned long long u64;
#define MAX63 0x7FFFFFFFFFFFFFFFULL
#define I(n) ((value) Val_long((u64) (n)))  /* an uint63 (mod 2^63) */
#define U(v) ((u64) Unsigned_long_val(v))   /* its value, unsigned */
#define S(n) I((long long) (n))             /* a sint63 */

/* [true], [false], the constructors of [comparison] and [float_comparison],
   as the primitives return them. */
#define TRUE 3
#define FALSE 1
#define EQ 1
#define LT 3
#define GT 5
#define FEQ 1
#define FLT 3
#define FGT 5
#define FNC 7

static int is_int(value v, u64 n) { return Is_long(v) && U(v) == (n & MAX63); }

/* C0 n / C1 n */
static int is_carry(value v, int c, u64 n)
{
  return Is_block(v) && Tag_val(v) == c && Wosize_val(v) == 1
    && is_int(Field(v, 0), n);
}

/* (a, b) */
static int is_pair(value v, u64 a, u64 b)
{
  return Is_block(v) && Tag_val(v) == 0 && Wosize_val(v) == 2
    && is_int(Field(v, 0), a) && is_int(Field(v, 1), b);
}

/* Floats are equal when their bits are, or when both are NaNs (as Rocq's
   [eq_refl] checks, which tell 0 from -0). */
static int same_float(double x, double y)
{
  if (isnan(x) || isnan(y)) return isnan(x) && isnan(y);
  return memcmp(&x, &y, sizeof x) == 0;
}

static int is_float(value v, double d)
{
  return Is_block(v) && Tag_val(v) == Double_tag && Wosize_val(v) == 1
    && same_float(Double_val(v), d);
}

/* A well formed string block, of contents [s] (of length [n]). */
static int is_string_n(value v, const char *s, u64 n)
{
  u64 words, last;
  if (!Is_block(v) || Tag_val(v) != String_tag) return 0;
  words = Wosize_val(v);
  last = words * sizeof(value) - 1;
  if (words != n / sizeof(value) + 1) return 0;
  if ((u64) Byte_u(v, last) != last - n) return 0;
  for (u64 i = n; i < last; i++) if (Byte(v, i) != 0) return 0;
  return (u64) prim_strlen(v) == n && memcmp(Bp_val(v), s, n) == 0;
}

static int is_string(value v, const char *s)
{
  return is_string_n(v, s, strlen(s));
}

/* ------------------------------------------------------------------ */

/* Collects now, so that a group of tests does not collect unexpectedly
   (their values are not in a frame). */
static void fresh_nursery(struct thread_info *ti)
{
  ti->nalloc = 0;
  garbage_collect(ti);
}

/* A reference model of the primitives with carries or double words, on
   128-bit integers. */
static const unsigned long long samples[] = {
  0, 1, 2, 3, 5, 7, 0xFFFFFFFFULL, 0x80000000ULL, 0x100000000ULL,
  0x123456789ABCDEFULL, (1ULL << 61) - 1, 1ULL << 61, (1ULL << 62) - 1,
  1ULL << 62, (1ULL << 62) + 1, (1ULL << 62) + (1ULL << 61) + 3,
  0x5555555555555555ULL, 0x2AAAAAAAAAAAAAAAULL, MAX63 - 1, MAX63 };
#define NSAMPLES (sizeof samples / sizeof samples[0])

static void test_uint63_model(struct thread_info *ti)
{
  typedef unsigned __int128 u128;
  for (unsigned i = 0; i < NSAMPLES; i++)
    for (unsigned j = 0; j < NSAMPLES; j++) {
      u64 x = samples[i], y = samples[j];
      u128 p = (u128) x * y;
      fresh_nursery(ti);
      report(is_pair(prim_int63_mulc(ti, I(x), I(y)), (u64) (p >> 63),
                     (u64) p & MAX63), __LINE__, "mulc model");
      report(is_carry(prim_int63_addc(ti, I(x), I(y)), x + y > MAX63,
                      x + y), __LINE__, "addc model");
      report(is_carry(prim_int63_addcarryc(ti, I(x), I(y)),
                      x + y + 1 > MAX63, x + y + 1), __LINE__,
             "addcarryc model");
      report(is_carry(prim_int63_subc(ti, I(x), I(y)), x < y, x - y),
             __LINE__, "subc model");
      report(is_carry(prim_int63_subcarryc(ti, I(x), I(y)), x <= y,
                      x - y - 1), __LINE__, "subcarryc model");
      report(prim_int63_leb(I(x), I(y)) == (x <= y ? TRUE : FALSE),
             __LINE__, "leb model");
      report(prim_int63_ltb(I(x), I(y)) == (x < y ? TRUE : FALSE),
             __LINE__, "ltb model");
      report(prim_int63_compare(I(x), I(y))
             == (x == y ? EQ : x < y ? LT : GT), __LINE__, "compare model");
      if (y != 0)
        report(is_pair(prim_int63_diveucl(ti, I(x), I(y)), x / y, x % y),
               __LINE__, "diveucl model");
      for (unsigned k = 0; k < NSAMPLES; k++) {
        u64 z = samples[k];
        u128 n = ((u128) x << 63) | z;
        if (x < y)
          report(is_pair(prim_int63_diveucl_21(ti, I(x), I(z), I(y)),
                         (u64) (n / y), (u64) (n % y)), __LINE__,
                 "diveucl_21 model");
        else
          report(is_pair(prim_int63_diveucl_21(ti, I(x), I(z), I(y)), 0, 0),
                 __LINE__, "diveucl_21 model");
      }
    }
}

static void test_uint63(struct thread_info *ti)
{
  const u64 m = MAX63, h = 1ULL << 62;

  /* add, sub, mul */
  CHECK(is_int(prim_int63_add(I(2), I(3)), 5));
  CHECK(is_int(prim_int63_add(I(m), I(1)), 0));
  CHECK(is_int(prim_int63_add(I(h - 1), I(1)), h));
  CHECK(is_int(prim_int63_sub(I(3), I(2)), 1));
  CHECK(is_int(prim_int63_sub(I(0), I(1)), m));
  CHECK(is_int(prim_int63_mul(I(2), I(3)), 6));
  CHECK(is_int(prim_int63_mul(I(m), I(2)), m - 1));
  CHECK(is_int(prim_int63_mul(I(h), I(2)), 0));

  /* div, mod: by 0, 0 and x */
  CHECK(is_int(prim_int63_div(I(6), I(3)), 2));
  CHECK(is_int(prim_int63_div(I(3), I(2)), 1));
  CHECK(is_int(prim_int63_div(I(1), I(m)), 0));
  CHECK(is_int(prim_int63_div(I(m), I(2)), h - 1));
  CHECK(is_int(prim_int63_div(I(5), I(0)), 0));
  CHECK(is_int(prim_int63_mod(I(6), I(3)), 0));
  CHECK(is_int(prim_int63_mod(I(5), I(3)), 2));
  CHECK(is_int(prim_int63_mod(I(3), I(m)), 3));
  CHECK(is_int(prim_int63_mod(I(m), I(h)), h - 1));
  CHECK(is_int(prim_int63_mod(I(5), I(0)), 5));

  /* bitwise operations */
  CHECK(is_int(prim_int63_land(I(m), I(0)), 0));
  CHECK(is_int(prim_int63_land(I(12), I(10)), 8));
  CHECK(is_int(prim_int63_lor(I(m), I(0)), m));
  CHECK(is_int(prim_int63_lor(I(12), I(10)), 14));
  CHECK(is_int(prim_int63_lxor(I(m), I(0)), m));
  CHECK(is_int(prim_int63_lxor(I(m), I(m)), 0));
  CHECK(is_int(prim_int63_lxor(I(12), I(10)), 6));

  /* shifts: by 63 or more, 0 */
  CHECK(is_int(prim_int63_lsl(I(3), I(61)), 3ULL << 61));
  CHECK(is_int(prim_int63_lsl(I(2), I(62)), 0));
  CHECK(is_int(prim_int63_lsl(I(1), I(62)), h));
  CHECK(is_int(prim_int63_lsl(I(1), I(63)), 0));
  CHECK(is_int(prim_int63_lsl(I(1), I(m)), 0));
  CHECK(is_int(prim_int63_lsr(I(3ULL << 61), I(61)), 3));
  CHECK(is_int(prim_int63_lsr(I(h), I(62)), 1));
  CHECK(is_int(prim_int63_lsr(I(m), I(63)), 0));
  CHECK(is_int(prim_int63_lsr(I(m), I(h)), 0));

  /* head0, tail0 (63 for 0) */
  CHECK(is_int(prim_int63_head0(I(3)), 61));
  CHECK(is_int(prim_int63_head0(I(h)), 0));
  CHECK(is_int(prim_int63_head0(I(0)), 63));
  CHECK(is_int(prim_int63_head0(I(1)), 62));
  CHECK(is_int(prim_int63_head0(I(1ULL << 31)), 31));
  CHECK(is_int(prim_int63_head0(I(1ULL << 32)), 30));
  CHECK(is_int(prim_int63_tail0(I(1)), 0));
  CHECK(is_int(prim_int63_tail0(I(1ULL << 61)), 61));
  CHECK(is_int(prim_int63_tail0(I(h)), 62));
  CHECK(is_int(prim_int63_tail0(I(0)), 63));
  CHECK(is_int(prim_int63_tail0(I(1ULL << 32)), 32));

  /* comparisons: unsigned, also for arguments >= 2^62 (#186) */
  CHECK(prim_int63_eqb(I(1), I(1)) == TRUE);
  CHECK(prim_int63_eqb(I(m), I(0)) == FALSE);
  CHECK(prim_int63_eqb(I(h - 1), I(0)) == FALSE);
  CHECK(prim_int63_leb(I(1), I(1)) == TRUE);
  CHECK(prim_int63_leb(I(1), I(2)) == TRUE);
  CHECK(prim_int63_leb(I(m), I(0)) == FALSE);
  CHECK(prim_int63_leb(I(0), I(m)) == TRUE);
  CHECK(prim_int63_leb(I(h), I(h - 1)) == FALSE);
  CHECK(prim_int63_ltb(I(1), I(1)) == FALSE);
  CHECK(prim_int63_ltb(I(1), I(2)) == TRUE);
  CHECK(prim_int63_ltb(I(m), I(0)) == FALSE);
  CHECK(prim_int63_ltb(I(0), I(m)) == TRUE);
  CHECK(prim_int63_ltb(I(h - 1), I(h)) == TRUE);
  CHECK(prim_int63_compare(I(1), I(1)) == EQ);
  CHECK(prim_int63_compare(I(1), I(2)) == LT);
  CHECK(prim_int63_compare(I(m), I(0)) == GT);
  CHECK(prim_int63_compare(I(0), I(m)) == LT);
  CHECK(prim_int63_compare(I(h), I(h - 1)) == GT);

  /* addc, addcarryc, subc, subcarryc */
  CHECK(is_carry(prim_int63_addc(ti, I(2), I(3)), 0, 5));
  CHECK(is_carry(prim_int63_addc(ti, I(m), I(2)), 1, 1));
  CHECK(is_carry(prim_int63_addc(ti, I(h), I(h)), 1, 0));
  CHECK(is_carry(prim_int63_addc(ti, I(h), I(h - 1)), 0, m));
  CHECK(is_carry(prim_int63_addcarryc(ti, I(2), I(3)), 0, 6));
  CHECK(is_carry(prim_int63_addcarryc(ti, I(m), I(2)), 1, 2));
  CHECK(is_carry(prim_int63_addcarryc(ti, I(m), I(0)), 1, 0));
  CHECK(is_carry(prim_int63_addcarryc(ti, I(h), I(h - 2)), 0, m));
  CHECK(is_carry(prim_int63_addcarryc(ti, I(h), I(h - 1)), 1, 0));
  CHECK(is_carry(prim_int63_addcarryc(ti, I(m), I(m)), 1, m));
  CHECK(is_carry(prim_int63_subc(ti, I(3), I(2)), 0, 1));
  CHECK(is_carry(prim_int63_subc(ti, I(0), I(1)), 1, m));
  CHECK(is_carry(prim_int63_subc(ti, I(m), I(0)), 0, m));
  CHECK(is_carry(prim_int63_subc(ti, I(h), I(1)), 0, h - 1));
  CHECK(is_carry(prim_int63_subc(ti, I(1), I(h)), 1, h + 1));
  CHECK(is_carry(prim_int63_subc(ti, I(m), I(m)), 0, 0));
  CHECK(is_carry(prim_int63_subcarryc(ti, I(3), I(1)), 0, 1));
  CHECK(is_carry(prim_int63_subcarryc(ti, I(0), I(1)), 1, m - 1));
  CHECK(is_carry(prim_int63_subcarryc(ti, I(m), I(0)), 0, m - 1));
  CHECK(is_carry(prim_int63_subcarryc(ti, I(h), I(1)), 0, h - 2));
  CHECK(is_carry(prim_int63_subcarryc(ti, I(m), I(m)), 1, m));
  CHECK(is_carry(prim_int63_subcarryc(ti, I(1), I(h)), 1, h));

  /* mulc: (high, low) */
  CHECK(is_pair(prim_int63_mulc(ti, I(2), I(3)), 0, 6));
  CHECK(is_pair(prim_int63_mulc(ti, I(m), I(2)), 1, m - 1));
  CHECK(is_pair(prim_int63_mulc(ti, I(m), I(m)), m - 1, 1));
  CHECK(is_pair(prim_int63_mulc(ti, I(h), I(h)), h >> 1, 0));
  CHECK(is_pair(prim_int63_mulc(ti, I(h), I(2)), 1, 0));
  /* both >= 2^62, with a carry out of the low half: (2^62 + 1) * (2^62 + 2)
     = 2^124 + 3 * 2^62 + 2 = 2^61 * 2^63 + (2^63 + 2^62 + 2) */
  CHECK(is_pair(prim_int63_mulc(ti, I(h + 1), I(h + 2)), (h >> 1) + 1,
                h + 2));
  /* (2^62 + 3) * (2^62 + 2^61) = 2^124 + 2^123 + 9 * 2^61
     = (2^61 + 2^60 + 2) * 2^63 + 2^61 */
  CHECK(is_pair(prim_int63_mulc(ti, I(h + 3), I(h + (h >> 1))),
                (h >> 1) + (h >> 2) + 2, h >> 1));

  /* diveucl: (x / y, x mod y), (0, x) for y = 0 */
  CHECK(is_pair(prim_int63_diveucl(ti, I(6), I(3)), 2, 0));
  CHECK(is_pair(prim_int63_diveucl(ti, I(5), I(3)), 1, 2));
  CHECK(is_pair(prim_int63_diveucl(ti, I(5), I(0)), 0, 5));
  CHECK(is_pair(prim_int63_diveucl(ti, I(m), I(h)), 1, h - 1));

  /* diveucl_21 xh xl y: (0, 0) when y <= xh */
  CHECK(is_pair(prim_int63_diveucl_21(ti, I(1), I(1), I(2)), h, 1));
  CHECK(is_pair(prim_int63_diveucl_21(ti, I(3), I(1), I(2)), 0, 0));
  CHECK(is_pair(prim_int63_diveucl_21(ti, I(1), I(1), I(0)), 0, 0));
  CHECK(is_pair(prim_int63_diveucl_21(ti, I(0), I(7), I(2)), 3, 1));
  /* ((2^63 - 2) * 2^63 + 2^63 - 1) / (2^63 - 1) = 2^63 - 1, rem. 2^63 - 2 */
  CHECK(is_pair(prim_int63_diveucl_21(ti, I(m - 1), I(m), I(m)), m, m - 1));

  /* addmuldiv p x y = (x << p) lor (y >> (63 - p)), 0 for p > 63 */
  CHECK(is_int(prim_int63_addmuldiv(I(32), I(3), I(5629499534213120ULL)),
               12887523328ULL));
  CHECK(is_int(prim_int63_addmuldiv(I(0), I(256), I(m)), 256));
  CHECK(is_int(prim_int63_addmuldiv(I(63), I(256), I(7)), 7));
  CHECK(is_int(prim_int63_addmuldiv(I(64), I(256), I(7)), 0));
  CHECK(is_int(prim_int63_addmuldiv(I(1), I(h), I(m)), 1));
}

static void test_sint63(struct thread_info *ti)
{
  const long long mn = -(1LL << 62), mx = (1LL << 62) - 1;

  CHECK(is_int(prim_int63_add(S(mx), S(1)), (u64) mn));
  CHECK(is_int(prim_int63_mul(S(-2), S(3)), (u64) -6));

  /* divs: towards 0, 0 for 0, min_int / -1 = min_int */
  CHECK(is_int(prim_int63_divs(S(6), S(3)), 2));
  CHECK(is_int(prim_int63_divs(S(-6), S(3)), (u64) -2));
  CHECK(is_int(prim_int63_divs(S(-7), S(2)), (u64) -3));
  CHECK(is_int(prim_int63_divs(S(7), S(-2)), (u64) -3));
  CHECK(is_int(prim_int63_divs(S(1), S(-1)), (u64) -1));
  CHECK(is_int(prim_int63_divs(S(5), S(0)), 0));
  CHECK(is_int(prim_int63_divs(S(mn), S(-1)), (u64) mn));

  /* mods: with the sign of the dividend, x for 0 */
  CHECK(is_int(prim_int63_mods(S(6), S(3)), 0));
  CHECK(is_int(prim_int63_mods(S(-6), S(3)), 0));
  CHECK(is_int(prim_int63_mods(S(3), S(-1)), 0));
  CHECK(is_int(prim_int63_mods(S(-7), S(2)), (u64) -1));
  CHECK(is_int(prim_int63_mods(S(7), S(-2)), 1));
  CHECK(is_int(prim_int63_mods(S(-7), S(-2)), (u64) -1));
  CHECK(is_int(prim_int63_mods(S(-5), S(0)), (u64) -5));
  CHECK(is_int(prim_int63_mods(S(mn), S(-1)), 0));

  /* asr: sign-extending; by 63 or more: 0 or -1; by a negative: 0 */
  CHECK(is_int(prim_int63_asr(S(-(1LL << 61)), S(61)), (u64) -1));
  CHECK(is_int(prim_int63_asr(S(1LL << 61), S(62)), 0));
  CHECK(is_int(prim_int63_asr(S(-8), S(1)), (u64) -4));
  CHECK(is_int(prim_int63_asr(S(-7), S(1)), (u64) -4));
  CHECK(is_int(prim_int63_asr(S(8), S(2)), 2));
  CHECK(is_int(prim_int63_asr(S(-8), S(63)), (u64) -1));
  CHECK(is_int(prim_int63_asr(S(8), S(63)), 0));
  CHECK(is_int(prim_int63_asr(S(-8), S(-1)), 0));
  CHECK(is_int(prim_int63_asr(S(mn), S(62)), (u64) -1));

  /* lsl by a sint63 */
  CHECK(is_int(prim_int63_lsl(S(3), S(61)), (u64) -(1LL << 61)));

  /* signed comparisons */
  CHECK(prim_int63_lesb(S(1), S(1)) == TRUE);
  CHECK(prim_int63_lesb(S(1), S(2)) == TRUE);
  CHECK(prim_int63_lesb(S(-1), S(0)) == TRUE);
  CHECK(prim_int63_lesb(S(mx), S(mn)) == FALSE);
  CHECK(prim_int63_ltsb(S(1), S(1)) == FALSE);
  CHECK(prim_int63_ltsb(S(1), S(2)) == TRUE);
  CHECK(prim_int63_ltsb(S(-1), S(0)) == TRUE);
  CHECK(prim_int63_ltsb(S(mn), S(mx)) == TRUE);
  CHECK(prim_int63_compares(S(1), S(1)) == EQ);
  CHECK(prim_int63_compares(S(1), S(2)) == LT);
  CHECK(prim_int63_compares(S(-1), S(0)) == LT);
  CHECK(prim_int63_compares(S(mx), S(mn)) == GT);
  CHECK(prim_int63_compares(S(mn), S(mx)) == LT);
}

static value F(struct thread_info *ti, double d) { return mk_float(ti, d); }

static void test_float(struct thread_info *ti)
{
  const double nan = NAN; /* inf is INFINITY (prim_floats.h) */
  const double min_denorm = 0x0.0000000000001p-1022;
  value p;

  /* compare (#186), eqb, ltb, leb */
  CHECK(prim_float_compare(F(ti, 1), F(ti, 2)) == FLT);
  CHECK(prim_float_compare(F(ti, 2), F(ti, 1)) == FGT);
  CHECK(prim_float_compare(F(ti, 1), F(ti, 1)) == FEQ);
  CHECK(prim_float_compare(F(ti, 0.), F(ti, -0.)) == FEQ);
  CHECK(prim_float_compare(F(ti, -inf), F(ti, inf)) == FLT);
  CHECK(prim_float_compare(F(ti, nan), F(ti, nan)) == FNC);
  CHECK(prim_float_compare(F(ti, 1), F(ti, nan)) == FNC);
  CHECK(prim_float_eqb(F(ti, 0.), F(ti, -0.)) == TRUE);
  CHECK(prim_float_eqb(F(ti, nan), F(ti, nan)) == FALSE);
  CHECK(prim_float_eqb(F(ti, 1), F(ti, 1)) == TRUE);
  CHECK(prim_float_ltb(F(ti, 1), F(ti, 2)) == TRUE);
  CHECK(prim_float_ltb(F(ti, 2), F(ti, 1)) == FALSE);
  CHECK(prim_float_ltb(F(ti, nan), F(ti, 1)) == FALSE);
  CHECK(prim_float_leb(F(ti, 1), F(ti, 1)) == TRUE);
  CHECK(prim_float_leb(F(ti, -0.), F(ti, 0.)) == TRUE);
  CHECK(prim_float_leb(F(ti, nan), F(ti, nan)) == FALSE);

  /* classify: PNormal, NNormal, PSubn, NSubn, PZero, NZero, PInf, NInf,
     NaN */
  CHECK(prim_float_classify(F(ti, 1)) == I(0));
  CHECK(prim_float_classify(F(ti, -1)) == I(1));
  CHECK(prim_float_classify(F(ti, min_denorm)) == I(2));
  CHECK(prim_float_classify(F(ti, -min_denorm)) == I(3));
  CHECK(prim_float_classify(F(ti, 0.)) == I(4));
  CHECK(prim_float_classify(F(ti, -0.)) == I(5));
  CHECK(prim_float_classify(F(ti, inf)) == I(6));
  CHECK(prim_float_classify(F(ti, -inf)) == I(7));
  CHECK(prim_float_classify(F(ti, nan)) == I(8));

  /* arithmetic */
  CHECK(is_float(prim_float_add(ti, F(ti, 0.5), F(ti, 0.25)), 0.75));
  CHECK(is_float(prim_float_add(ti, F(ti, 0x1p53), F(ti, 1)), 0x1p53));
  CHECK(is_float(prim_float_add(ti, F(ti, inf), F(ti, -inf)), nan));
  CHECK(is_float(prim_float_sub(ti, F(ti, 1), F(ti, 1)), 0.));
  CHECK(is_float(prim_float_sub(ti, F(ti, -0.), F(ti, 0.)), -0.));
  CHECK(is_float(prim_float_mul(ti, F(ti, 0x1p1023), F(ti, 2)), inf));
  CHECK(is_float(prim_float_mul(ti, F(ti, -0.), F(ti, 1)), -0.));
  CHECK(is_float(prim_float_mul(ti, F(ti, inf), F(ti, 0.)), nan));
  CHECK(is_float(prim_float_div(ti, F(ti, 0x1p1023), F(ti, 0x0.8p-1022)),
                 inf));
  CHECK(is_float(prim_float_div(ti, F(ti, 1), F(ti, 0x0.8p-1022)),
                 0x1p1023));
  CHECK(is_float(prim_float_div(ti, F(ti, 0.), F(ti, 0.)), nan));
  CHECK(is_float(prim_float_div(ti, F(ti, 0x1p1023), F(ti, -inf)), -0.));
  CHECK(is_float(prim_float_opp(ti, F(ti, 0.)), -0.));
  CHECK(is_float(prim_float_opp(ti, F(ti, -inf)), inf));
  CHECK(is_float(prim_float_abs(ti, F(ti, -0.)), 0.));
  CHECK(is_float(prim_float_abs(ti, F(ti, -inf)), inf));
  CHECK(is_float(prim_float_sqrt(ti, F(ti, 9)), 3));
  CHECK(is_float(prim_float_sqrt(ti, F(ti, -0.)), -0.));
  CHECK(is_float(prim_float_sqrt(ti, F(ti, -1)), nan));
  CHECK(is_float(prim_float_sqrt(ti, F(ti, inf)), inf));

  /* of_uint63: unsigned, also for arguments >= 2^62 (#186) */
  CHECK(is_float(prim_float_of_uint63(ti, I(3)), 3));
  CHECK(is_float(prim_float_of_uint63(ti, I(1ULL << 62)), 0x1p62));
  CHECK(is_float(prim_float_of_uint63(ti, I(MAX63)), 0x1p63));
  CHECK(is_float(prim_float_of_uint63(ti, I((1ULL << 53) + 1)), 0x1p53));

  /* normfr_mantissa */
  CHECK(is_int(prim_float_normfr_mantissa(F(ti, 1)), 0));
  CHECK(is_int(prim_float_normfr_mantissa(F(ti, 0.5)), 1ULL << 52));
  CHECK(is_int(prim_float_normfr_mantissa(F(ti, -0.5)), 1ULL << 52));
  CHECK(is_int(prim_float_normfr_mantissa(F(ti, 0.75)), 3ULL << 51));
  CHECK(is_int(prim_float_normfr_mantissa(F(ti, 0.)), 0));
  CHECK(is_int(prim_float_normfr_mantissa(F(ti, nan)), 0));

  /* frshiftexp f = (m, e + 2101) with f = m * 2^e, 0.5 <= |m| < 1;
     (f, 0) for zeros, infinities and NaNs */
  p = prim_float_frshiftexp(ti, F(ti, 8));
  CHECK(Is_block(p) && is_float(Field(p, 0), 0.5) && is_int(Field(p, 1), 2105));
  p = prim_float_frshiftexp(ti, F(ti, -0.75));
  CHECK(Is_block(p) && is_float(Field(p, 0), -0.75)
        && is_int(Field(p, 1), 2101));
  p = prim_float_frshiftexp(ti, F(ti, min_denorm));
  CHECK(Is_block(p) && is_float(Field(p, 0), 0.5)
        && is_int(Field(p, 1), 2101 - 1073));
  p = prim_float_frshiftexp(ti, F(ti, -0.));
  CHECK(Is_block(p) && is_float(Field(p, 0), -0.) && is_int(Field(p, 1), 0));
  p = prim_float_frshiftexp(ti, F(ti, inf));
  CHECK(Is_block(p) && is_float(Field(p, 0), inf) && is_int(Field(p, 1), 0));

  /* ldshiftexp f e = f * 2^(min(e, 4202) - 2101) (#186) */
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 1), I(2104)), 8));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 1), I(2098)), 0.125));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 0.5), I(2105)), 8));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 1), I(2101 - 1074)),
                 min_denorm));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 1), I(2101 - 1075)), 0.));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 1), I(0)), 0.));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, -1), I(0)), -0.));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 1), I(2101 + 1024)), inf));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, 1), I(MAX63)), inf));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, min_denorm), I(4202)),
                 inf));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, min_denorm),
                                       I(2101 + 1074)), 1));
  CHECK(is_float(prim_float_ldshiftexp(ti, F(ti, nan), I(2101)), nan));

  /* next_up, next_down */
  CHECK(is_float(prim_float_next_up(ti, F(ti, 0.)), min_denorm));
  CHECK(is_float(prim_float_next_up(ti, F(ti, -0.)), min_denorm));
  CHECK(is_float(prim_float_next_down(ti, F(ti, 0.)), -min_denorm));
  CHECK(is_float(prim_float_next_down(ti, F(ti, -0.)), -min_denorm));
  CHECK(is_float(prim_float_next_up(ti, F(ti, 1)), 1 + DBL_EPSILON));
  CHECK(is_float(prim_float_next_down(ti, F(ti, 2)), 2 - DBL_EPSILON));
  CHECK(is_float(prim_float_next_up(ti, F(ti, DBL_MAX)), inf));
  CHECK(is_float(prim_float_next_down(ti, F(ti, inf)), DBL_MAX));
  CHECK(is_float(prim_float_next_up(ti, F(ti, -inf)), -DBL_MAX));
  CHECK(is_float(prim_float_next_down(ti, F(ti, -inf)), -inf));
  CHECK(is_float(prim_float_next_up(ti, F(ti, inf)), inf));
  CHECK(is_float(prim_float_next_up(ti, F(ti, nan)), nan));
  CHECK(is_float(prim_float_next_down(ti, F(ti, nan)), nan));
}

static value Str(struct thread_info *ti, const char *s)
{
  return mk_ocaml_string(ti, (char *) s);
}

static void test_string(struct thread_info *ti)
{
  const u64 maxlen = 16777211;
  value s;

  /* mk_ocaml_string, for every length modulo the word size */
  CHECK(is_string(Str(ti, ""), ""));
  CHECK(is_string(Str(ti, "a"), "a"));
  CHECK(is_string(Str(ti, "abcdefg"), "abcdefg"));
  CHECK(is_string(Str(ti, "abcdefgh"), "abcdefgh"));
  CHECK(is_string(Str(ti, "abcdefghi"), "abcdefghi"));

  CHECK(is_int(prim_string_max_length(), maxlen));

  /* length */
  CHECK(is_int(prim_string_length(Str(ti, "")), 0));
  CHECK(is_int(prim_string_length(Str(ti, "abcdefgh")), 8));

  /* make: length clamped to max_length, the char masked to a byte */
  CHECK(is_string(prim_string_make(ti, I(0), I('a')), ""));
  CHECK(is_string(prim_string_make(ti, I(5), I('a')), "aaaaa"));
  CHECK(is_string(prim_string_make(ti, I(8), I('a')), "aaaaaaaa"));
  CHECK(is_string(prim_string_make(ti, I(1), I(256 + 'h')), "h"));
  CHECK(is_string(prim_string_make(ti, I(2), I(MAX63)), "\xff\xff"));
  s = prim_string_make(ti, I(42), I('a'));
  CHECK(is_int(prim_string_length(s), 42));
  /* Strings of max_length bytes (more than the nursery of the collector)
     cannot be allocated: the clamping of the lengths of make and cat to
     max_length is not tested. */

  /* get: unsigned bytes, 0 out of bounds */
  s = Str(ti, "abcdefg");
  CHECK(prim_string_get(s, I(0)) == I('a'));
  CHECK(prim_string_get(s, I(5)) == I('f'));
  CHECK(prim_string_get(s, I(6)) == I('g'));
  CHECK(prim_string_get(s, I(7)) == I(0));
  CHECK(prim_string_get(s, I(1000000)) == I(0));
  CHECK(prim_string_get(s, I(MAX63)) == I(0));
  CHECK(prim_string_get(Str(ti, "\xd1"), I(0)) == I(0xd1));

  /* sub: empty when the offset is out of bounds, else the available
     suffix */
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(0), I(0)), ""));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(0), I(7)),
                  "abcdefg"));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(0), I(6)),
                  "abcdef"));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(1), I(6)),
                  "bcdefg"));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(6), I(1)), "g"));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(6), I(0)), ""));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(7), I(0)), ""));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(4), I(10)),
                  "efg"));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(7), I(2)), ""));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(73), I(42)),
                  ""));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(2), I(MAX63)),
                  "cdefg"));
  CHECK(is_string(prim_string_sub(ti, Str(ti, "abcdefg"), I(MAX63), I(1)),
                  ""));

  /* cat: the result is truncated to max_length */
  CHECK(is_string(prim_string_cat(ti, Str(ti, ""), Str(ti, "")), ""));
  CHECK(is_string(prim_string_cat(ti, Str(ti, "a"), Str(ti, "b")), "ab"));
  CHECK(is_string(prim_string_cat(ti, Str(ti, "aa"), Str(ti, "")), "aa"));
  CHECK(is_string(prim_string_cat(ti, Str(ti, ""), Str(ti, "bb")), "bb"));
  CHECK(is_string(prim_string_cat(ti, Str(ti, "hello, "), Str(ti, "world!")),
                  "hello, world!"));

  /* compare: lexicographic, on unsigned bytes */
  CHECK(prim_string_compare(Str(ti, ""), Str(ti, "")) == EQ);
  CHECK(prim_string_compare(Str(ti, "a"), Str(ti, "")) == GT);
  CHECK(prim_string_compare(Str(ti, ""), Str(ti, "a")) == LT);
  CHECK(prim_string_compare(Str(ti, "a"), Str(ti, "b")) == LT);
  CHECK(prim_string_compare(Str(ti, "b"), Str(ti, "a")) == GT);
  CHECK(prim_string_compare(Str(ti, "a"), Str(ti, "ab")) == LT);
  CHECK(prim_string_compare(Str(ti, "ab"), Str(ti, "a")) == GT);
  CHECK(prim_string_compare(Str(ti, "abc"), Str(ti, "abd")) == LT);
  CHECK(prim_string_compare(Str(ti, "\xff"), Str(ti, "a")) == GT);
  CHECK(prim_string_compare(Str(ti, "abcdefgh"), Str(ti, "abcdefgh")) == EQ);
}

/* The primitives that allocate, when the allocation collects: their heap
   arguments must survive the collection. */
static void test_gc(struct thread_info *ti)
{
  int before = collections;
  value s, t, p;

  s = Str(ti, "hello, ");
  t = Str(ti, "world!");
  force_gc(ti);
  CHECK(is_string(prim_string_cat(ti, s, t), "hello, world!"));

  s = Str(ti, "abcdefghijklmnop");
  force_gc(ti);
  CHECK(is_string(prim_string_sub(ti, s, I(3), I(9)), "defghijkl"));

  force_gc(ti);
  CHECK(is_string(prim_string_make(ti, I(3), I('z')), "zzz"));

  force_gc(ti);
  CHECK(is_string(Str(ti, "after a collection"), "after a collection"));

  s = F(ti, 0.);
  force_gc(ti);
  /* (x, 0) for x = 0: x is a heap value kept by the pair */
  p = prim_float_frshiftexp(ti, s);
  CHECK(Is_block(p) && is_float(Field(p, 0), 0.) && is_int(Field(p, 1), 0));

  /* the float the primitive allocates before the pair */
  s = F(ti, 8);
  ti->alloc = ti->limit - 2;
  p = prim_float_frshiftexp(ti, s);
  CHECK(Is_block(p) && is_float(Field(p, 0), 0.5) && is_int(Field(p, 1), 2105));

  s = F(ti, 1);
  force_gc(ti);
  CHECK(is_float(prim_float_ldshiftexp(ti, s, I(2104)), 8));

  force_gc(ti);
  CHECK(is_pair(prim_int63_mulc(ti, I(MAX63), I(2)), 1, MAX63 - 1));
  force_gc(ti);
  CHECK(is_pair(prim_int63_diveucl(ti, I(5), I(3)), 1, 2));
  force_gc(ti);
  CHECK(is_carry(prim_int63_addc(ti, I(MAX63), I(2)), 1, 1));

  /* the tests above did collect */
  CHECK(collections - before >= 10);

  /* Many allocations, collecting several times (as many as it takes, which depends
     on the size of the nursery, LOG_NURSERY_SIZE). As in the code CertiRocq
     generates, the values live across an allocation are kept in a frame. */
  {
    value roots[1];
    struct stack_frame frame = { roots + 1, roots, ti->fp };
    int start = collections, n;
    ti->fp = &frame;
    roots[0] = Str(ti, "");
    for (n = 0; n < 2000 || collections - start < 2; n++) {
      t = Str(ti, "ab");
      roots[0] = prim_string_cat(ti, roots[0], t);
    }
    s = roots[0];
    ti->fp = frame.prev;
    CHECK(collections - start >= 2);
    CHECK(is_int(prim_string_length(s), 2 * n));
    CHECK(prim_string_get(s, I(2 * n - 2)) == I('a')
          && prim_string_get(s, I(2 * n - 1)) == I('b'));
  }
}

/* ------------------------------------------------------------------ */

/* Primitive arrays whose store is allocated in the nursery if it fits there,
   else in an older generation (certirocq_alloc): issue #234. */

static int cmp_cells(const void *a, const void *b)
{
  value x = *(const value *) a, y = *(const value *) b;
  return x < y ? -1 : x > y;
}

/* The remembered set of generation j, sorted. The nursery's grows down from
   its end to tinfo->limit, an older generation's from rem_limit to limit. */
static value *remembered_set(struct thread_info *ti, int j, size_t *len)
{
  struct space *s = ti->heap->spaces + j;
  value *lo = j == 0 ? ti->limit : s->limit;
  size_t n = s->rem_limit - lo;
  value *set = malloc((n ? n : 1) * sizeof(value));
  memcpy(set, lo, n * sizeof(value));
  qsort(set, n, sizeof(value), cmp_cells);
  *len = n;
  return set;
}

/* The invariants of the heap that CertiGraph's proof of the collector
   (CertiGC/GCGraph.v, gc_spec.v) assumes when the mutator calls it, as they
   can be read from the heap. Prints the first that fails, with the line of
   the check, and returns whether they all hold:
   - the generations that exist are 0 to some m (graph_has_gen);
   - generation i has NURSERY_SIZE * 2^i words (ti_size_spec);
   - generation i + 1 has room for all of generation i (safe_to_copy_heap);
   - a field of a block of generation g that points into a younger generation
     j is in the remembered set of some generation k <= j
     (no_unrecorded_backward_edge): a collection of j or of a younger
     generation then forwards it. */
static int invariants(struct thread_info *ti, int line)
{
  struct heap *h = ti->heap;
  value *sets[MAX_SPACES];
  size_t lens[MAX_SPACES];
  int g, j, k, ok = 1;
  for (g = 0; g < MAX_SPACES; g++) {
    struct space *s = h->spaces + g;
    if (s->start == NULL) continue;
    if (g > 0 && h->spaces[g - 1].start == NULL) {
      printf("line %d: generation %d exists, not generation %d\n", line, g, g - 1);
      return 0;
    }
    if (s->rem_limit - s->start != ((uintnat) NURSERY_SIZE << g)) {
      printf("line %d: generation %d has %ld words\n", line, g,
             (long) (s->rem_limit - s->start));
      return 0;
    }
    if (g > 0 && h->spaces[g - 1].rem_limit - h->spaces[g - 1].start
                 > s->limit - s->next) {
      printf("line %d: generation %d has no room for generation %d\n", line, g, g - 1);
      return 0;
    }
  }
  for (j = 0; j < MAX_SPACES; j++)
    sets[j] = h->spaces[j].start ? remembered_set(ti, j, lens + j) : NULL;
  for (g = 1; g < MAX_SPACES && ok; g++) {
    struct space *s = h->spaces + g;
    value *p;
    if (s->start == NULL) continue;
    for (p = s->start; p < s->next && ok; p += Wosize_hd(*p) + 1) {
      mlsize_t i, sz = Wosize_hd(*p);
      if (No_scan(Tag_hd(*p))) continue;
      for (i = 1; i <= sz && ok; i++) {
        value cell = (value) (p + i);
        int found = 0;
        j = certirocq_generation(ti, p[i]);
        if (j < 0 || j >= g) continue;
        for (k = 0; k <= j && !found; k++)
          found = bsearch(&cell, sets[k], lens[k], sizeof(value), cmp_cells) != NULL;
        if (!found) {
          printf("line %d: a field of generation %d points into generation %d"
                 " and is in no remembered set of generation <= %d\n", line, g, j, j);
          ok = 0;
        }
      }
    }
  }
  for (j = 0; j < MAX_SPACES; j++) free(sets[j]);
  return ok;
}

#define INVARIANTS(ti) CHECK(invariants((ti), __LINE__))

/* Whether no field of the block s points into a younger generation than s:
   then it adds nothing to the remembered sets */
static int no_younger_field(struct thread_info *ti, value s)
{
  int g = certirocq_generation(ti, s);
  mlsize_t i;
  for (i = 0; i < Wosize_val(s); i++) {
    int j = certirocq_generation(ti, Field(s, i));
    if (j >= 0 && j < g) return 0;
  }
  return 1;
}

/* Whether the default of the array a and its elements i, for i in is, are
   strings of contents s */
static int elements_are(struct thread_info *ti, value a, const char *s,
                        const uintnat *is, int n)
{
  int k;
  if (!is_string(prim_array_default(ti, 0, a), s)) return 0;
  for (k = 0; k < n; k++)
    if (!is_string(prim_array_get(ti, 0, a, I(is[k])), s)) return 0;
  return 1;
}

/* Collects n times; the values to keep are in a frame */
static void collect_times(struct thread_info *ti, int n)
{
  while (n-- > 0) {
    ti->nalloc = 0;
    garbage_collect(ti);
  }
}

static void test_parray_pretenure(struct thread_info *ti)
{
  /* A store (the default value, then the elements) goes into the nursery if
     it fits there, after a collection of it if needed, else into an older
     generation. A store of [big] words fits neither in the nursery nor in
     generation 1, which keeps room for all of the nursery. */
  uintnat n = NURSERY_SIZE / 16, big = NURSERY_SIZE + 4096;
  value roots[3];
  struct stack_frame frame = { roots + 3, roots, ti->fp };
  value s;
  roots[0] = roots[1] = roots[2] = I(0);

  /* Large arrays in a new heap, which has only the nursery: of integers, then
     of a block */
  {
    struct thread_info *t1 = make_tinfo();
    value a = prim_array_make(t1, 0, I(big), I(7));
    INVARIANTS(t1);
    CHECK(prim_array_get(t1, 0, a, I(big - 1)) == I(7));
  }
  {
    struct thread_info *t2 = make_tinfo();
    uintnat is[] = { 0, big - 1 };
    struct stack_frame f2 = { roots + 3, roots, NULL };
    t2->fp = &f2;
    roots[0] = mk_ocaml_string(t2, "new");
    roots[1] = prim_array_make(t2, 0, I(big), roots[0]);
    INVARIANTS(t2);
    CHECK(no_younger_field(t2, prim_array_contents(t2, roots[1])));
    collect_times(t2, 3);
    CHECK(elements_are(t2, roots[1], "new", is, 2));
    INVARIANTS(t2);
    roots[0] = roots[1] = I(0);
  }

  ti->fp = &frame;
  INVARIANTS(ti);

  /* A default value in the nursery, in arrays that fit there: when the
     nursery has room, then when it is full, after a collection of it, which
     moves the default value to generation 1 */
  {
    uintnat is[] = { 0, 1, n / 2, n - 1 };
    roots[0] = Str(ti, "young");
    roots[1] = prim_array_make(ti, 0, I(n), roots[0]);
    s = prim_array_contents(ti, roots[1]);
    CHECK(certirocq_generation(ti, s) == 0);
    INVARIANTS(ti);
    CHECK(elements_are(ti, roots[1], "young", is, 4));
    roots[1] = I(0);
    force_gc(ti);
    roots[1] = prim_array_make(ti, 0, I(NURSERY_SIZE - 64), roots[0]);
    s = prim_array_contents(ti, roots[1]);
    CHECK(certirocq_generation(ti, s) == 0);
    CHECK(certirocq_generation(ti, roots[0]) == 1);
    INVARIANTS(ti);
    collect_times(ti, 3);
    CHECK(elements_are(ti, roots[1], "young", is, 4));
    INVARIANTS(ti);
  }

  /* A default value in generation 1, in an array that does not fit there */
  {
    uintnat is[] = { 0, big / 2, big - 1 };
    roots[1] = I(0);
    roots[0] = Str(ti, "middle");
    collect_times(ti, 1);
    CHECK(certirocq_generation(ti, roots[0]) == 1);
    roots[1] = prim_array_make(ti, 0, I(big), roots[0]);
    s = prim_array_contents(ti, roots[1]);
    CHECK(certirocq_generation(ti, s) >= 2);
    CHECK(no_younger_field(ti, s));
    INVARIANTS(ti);
    /* Collections of generation 1 move the default value */
    collect_times(ti, 4);
    CHECK(elements_are(ti, roots[1], "middle", is, 3));
    INVARIANTS(ti);
  }

  /* A copy of that array, with two elements in generation 1: few enough
     that copying them does not collect. set records them in the nursery's
     remembered set (k = 0). */
  {
    roots[2] = Str(ti, "fresh");
    roots[1] = prim_array_set(ti, 0, roots[1], I(1), roots[2]);
    roots[1] = prim_array_set(ti, 0, roots[1], I(big / 2 + 1), roots[2]);
    INVARIANTS(ti);
    collect_times(ti, 1);
    CHECK(certirocq_generation(ti, roots[2]) == 1);
    INVARIANTS(ti);
    roots[2] = I(0);
    roots[1] = prim_array_copy(ti, 0, roots[1]);
    s = prim_array_contents(ti, roots[1]);
    CHECK(certirocq_generation(ti, s) >= 1);
    CHECK(no_younger_field(ti, s));
    INVARIANTS(ti);
    collect_times(ti, 4);
    CHECK(is_string(prim_array_get(ti, 0, roots[1], I(0)), "middle"));
    CHECK(is_string(prim_array_get(ti, 0, roots[1], I(1)), "fresh"));
    CHECK(is_string(prim_array_get(ti, 0, roots[1], I(big / 2 + 1)), "fresh"));
    CHECK(is_string(prim_array_get(ti, 0, roots[1], I(big - 1)), "middle"));
    INVARIANTS(ti);
  }

  ti->fp = frame.prev;
}

/* When malloc fails to create the generation that a large store needs, the
   program runs out of memory, as in garbage_collect: it exits with status 2
   (certirocq_out_of_memory), not 1 (abort_with). In a child process, on a new
   heap, which has only the nursery. */
static void test_parray_oom(void)
{
  int status = 0;
  pid_t pid;
  fflush(stdout);
  pid = fork();
  if (pid == 0) {
    struct thread_info *t = make_tinfo();
    freopen("/dev/null", "w", stderr);
    fail_malloc = 1;
    prim_array_make(t, 0, I(NURSERY_SIZE + 4096), I(7));
    _exit(0);
  }
  CHECK(pid > 0 && waitpid(pid, &status, 0) == pid);
  CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 2);
}

int main(void)
{
  struct thread_info *ti = make_tinfo();
  fresh_nursery(ti);
  test_uint63(ti);
  test_uint63_model(ti);
  fresh_nursery(ti);
  test_sint63(ti);
  fresh_nursery(ti);
  test_float(ti);
  fresh_nursery(ti);
  test_string(ti);
  fresh_nursery(ti);
  test_gc(ti);
  fresh_nursery(ti);
  test_parray_pretenure(ti);
  test_parray_oom();
  printf("%d/%d checks passed (%d collections)\n", checks - failures, checks,
         collections);
  return failures ? 1 : 0;
}
