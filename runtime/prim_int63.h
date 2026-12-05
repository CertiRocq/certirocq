#include "values.h"

#ifndef PRIM_INT63_H
#define PRIM_INT63_H

typedef value primint;
typedef value primbool;
typedef value primintcarry;
typedef value primintpair;
typedef primint primcompare; // Lt (-1) | Eq (0) | Gt (1) (as primints)

struct thread_info;


/* Ensures that n words can be allocated, collecting if needed. The heap
   values roots[0..nroots) (at most MAX_ARGS), which a primitive still needs
   after the allocation, are kept alive and updated: the code calling the
   primitive keeps its own live values in its frame, but not the primitive's
   copies of its arguments. */
extern void prim_reserve(struct thread_info *ti, uintnat n, value *roots,
                         uintnat nroots);

/* The pair (x, y), keeping x and y alive if it collects. */
extern value mk_pair(struct thread_info *ti, value x, value y);




/* The operations that do not allocate are defined here, so that the C compiler
   inlines them in the generated code: they are [static inline], unless
   PRIM_INT63_DEF is defined before this file is included. prim_int63.c defines
   it as empty, for the external definitions that code compiled otherwise calls
   (the Asm that CompCert produces from the Clight of CompileIO). */
#ifndef PRIM_INT63_DEF
#define PRIM_INT63_DEF static inline
#endif

#define PRIM_INT63_MAXUINT 0x7FFFFFFFFFFFFFFF
// Beware, the fact is is an arithmetic right shift is implementation dependent
#define PRIM_INT63_SLONG_VAL(x) ((signed long long)(x) >> 1)

/* The boolean b (true is 3, false 1) */
#define mk_bool(b) ((primbool) ((b) ? 3 : 1))

PRIM_INT63_DEF primint prim_int63_add(primint x, primint y)
{
  return (Val_long (Unsigned_long_val(x) + Unsigned_long_val(y)));
}

PRIM_INT63_DEF primint prim_int63_sub(primint x, primint y)
{
  unsigned long long xr = Unsigned_long_val(x);
  unsigned long long yr = Unsigned_long_val(y);
  return (Val_long (xr - yr));
}

PRIM_INT63_DEF primint prim_int63_mul(primint x, primint y)
{
  return (Val_long (Unsigned_long_val(x) * Unsigned_long_val(y)));
}

PRIM_INT63_DEF primint prim_int63_mod(primint x, primint y)
{
  unsigned long long yr = Unsigned_long_val(y);
  if (yr == 0) return x;
  else return (Val_long (Unsigned_long_val(x) % Unsigned_long_val(y)));
}

PRIM_INT63_DEF primint prim_int63_div(primint x, primint y)
{
  unsigned long long yr = Unsigned_long_val(y);
  if (yr == 0) return Val_long(0);
  else return (Val_long (Unsigned_long_val(x) / Unsigned_long_val(y)));
}

/* Signed remainder, with the sign of [x] (OCaml's [mod]), as the kernel's
   [Uint63.rems]. */
PRIM_INT63_DEF primint prim_int63_mods(primint x, primint y)
{
  intnat yr = Long_val(y);
  if (yr == 0) return x;
  else return (Val_long (Long_val(x) % yr));
}

PRIM_INT63_DEF primint prim_int63_divs(primint x, primint y)
{
  signed long long yr = Long_val(y);
  if (yr == 0) return Val_long(0);
  else return (Val_long (Long_val(x) / yr));
}

PRIM_INT63_DEF primint prim_int63_land(primint x, primint y)
{
  unsigned long long xr = Unsigned_long_val(x);
  unsigned long long yr = Unsigned_long_val(y);
  return (Val_long (xr & yr));
}

PRIM_INT63_DEF primint prim_int63_lsl(primint x, primint y)
{
  unsigned long long xr = Unsigned_long_val(x);
  unsigned long long yr = Unsigned_long_val(y);
  if (0 <= yr && yr < 63) return (Val_long ((xr << yr)));
  else return (Val_long(0));
}

PRIM_INT63_DEF primint prim_int63_lsr(primint x, primint y)
{
  unsigned long long xr = Unsigned_long_val(x);
  unsigned long long yr = Unsigned_long_val(y);
  if (0 <= yr && yr < 63) return (Val_long ((xr >> yr)));
  else return (Val_long(0));
}

/* Arithmetic shift of the signed [x], as the kernel's [Uint63.a_sr]: [y] is
   signed too, and a shift by 63 or more gives the sign of [x], unless [y] is
   negative. As [PRIM_INT63_SLONG_VAL] below, this relies on [>>] being an arithmetic
   shift on signed integers. */
PRIM_INT63_DEF primint prim_int63_asr(primint x, primint y)
{
  intnat xr = Long_val(x);
  intnat yr = Long_val(y);
  if (0 <= yr && yr < 63) return (Val_long (xr >> yr));
  else if (0 <= xr || yr < 0) return (Val_long(0));
  else return (Val_long(-1));
}

PRIM_INT63_DEF primint prim_int63_lor(primint x, primint y)
{
  return (Val_long (Unsigned_long_val(x) | Unsigned_long_val(y)));
}

PRIM_INT63_DEF primint prim_int63_lxor(primint x, primint y)
{
  return (Val_long (Unsigned_long_val(x) ^ Unsigned_long_val(y)));
}

PRIM_INT63_DEF primint prim_int63_head0(primint init)
{
  unsigned long long r = 0;
  unsigned long long x = Unsigned_long_val (init);
  if ((x & 0x7FFFFFFF00000000) == 0) { r = r + 31; }
  else { x = x >> 31; }
  if ((x & 0xFFFF0000) == 0) { x = (x << 16) & PRIM_INT63_MAXUINT; r = r + 16; };
  if ((x & 0xFF000000) == 0) { x = (x << 8) & PRIM_INT63_MAXUINT; r = r + 8; };
  if ((x & 0xF0000000) == 0) { x = (x << 4) & PRIM_INT63_MAXUINT; r = r + 4; };
  if ((x & 0xC0000000) == 0) { x = (x << 2) & PRIM_INT63_MAXUINT; r = r + 2; };
  if ((x & 0x80000000) == 0) { x = (x << 1) & PRIM_INT63_MAXUINT; r = r + 1; };
  if ((x & 0x80000000) == 0) { r = r + 1; };
  return Val_long(r);
}

PRIM_INT63_DEF primint prim_int63_tail0(primint init)
{
  unsigned long long r = 0;
  unsigned long long x = Unsigned_long_val (init);
  if ((x & 0xFFFFFFFF) == 0) { x = x >> 32; r = r + 32; };
  if ((x & 0xFFFF) == 0)     { x = x >> 16; r = r + 16; };
  if ((x & 0xFF) == 0)       { x = x >> 8; r = r + 8; };
  if ((x & 0xF) == 0)        { x = x >> 4; r = r + 4; };
  if ((x & 0x3) == 0)        { x = x >> 2; r = r + 2; };
  if ((x & 0x1) == 0)        { r = r + 1; };
  return Val_long(r);
}

PRIM_INT63_DEF primbool prim_int63_eqb(primint x, primint y)
{
  unsigned long long xr = Unsigned_long_val(x);
  unsigned long long yr = Unsigned_long_val(y);
  return (mk_bool (xr == yr));
}

PRIM_INT63_DEF primbool prim_int63_leb(primint x, primint y)
{
  /* An unsigned comparison: [value] is signed, and the tagged [x] has its top
     bit set when [x >= 2^62]. */
  return (mk_bool (Unsigned_long_val(x) <= Unsigned_long_val(y)));
}

PRIM_INT63_DEF primbool prim_int63_lesb(primint x, primint y)
{
  return (mk_bool (PRIM_INT63_SLONG_VAL(x) <= PRIM_INT63_SLONG_VAL(y)));
}

PRIM_INT63_DEF primbool prim_int63_ltb(primint x, primint y)
{
  return (mk_bool (Unsigned_long_val(x) < Unsigned_long_val(y)));
}

PRIM_INT63_DEF primbool prim_int63_ltsb(primint x, primint y)
{
  return (mk_bool (PRIM_INT63_SLONG_VAL(x) < PRIM_INT63_SLONG_VAL(y)));
}

/* The result is a [comparison]: Eq, Lt or Gt, i.e. 1, 3 or 5. */
PRIM_INT63_DEF value prim_int63_compare(primint x, primint y)
{
  uintnat xr = Unsigned_long_val(x);
  uintnat yr = Unsigned_long_val(y);
  if (xr == yr) return 1;
  else if (xr < yr) return 3;
  else return 5;
}

PRIM_INT63_DEF value prim_int63_compares(primint x, primint y)
{
  intnat xr = PRIM_INT63_SLONG_VAL(x);
  intnat yr = PRIM_INT63_SLONG_VAL(y);
  if (xr == yr) return 1;
  else if (xr < yr) return 3;
  else return 5;
}

extern primintcarry prim_int63_addc(struct thread_info *, primint x, primint y);
extern primintcarry prim_int63_addcarryc(struct thread_info *, primint x, primint y);
extern primintcarry prim_int63_subc(struct thread_info *, primint x, primint y);
extern primintcarry prim_int63_subcarryc(struct thread_info *, primint x, primint y);
extern primintpair prim_int63_mulc(struct thread_info *, primint x, primint y);

/* [div21 xh xl y] returns [q % 2^63, r]
    s.t. [xh * 2^63 + xl = q * y + r] and [r < y].
    When [y] is [0], returns [0, 0]. */
extern primintpair prim_int63_diveucl_21(struct thread_info *, primint x, primint y, primint z);
extern primintpair prim_int63_diveucl(struct thread_info *, primint x, primint y);

extern primint prim_int63_addmuldiv(primint x, primint y, primint z);

#endif /* PRIM_INT63_H */
