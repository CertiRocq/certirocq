/* The external definitions of the operations that prim_int63.h defines (see
   PRIM_INT63_DEF there) */
#define PRIM_INT63_DEF
#include <stdio.h>
#include <stdlib.h>
#include "certirocq_gc.h"
#include "prim_int63.h"

#define trace(...) // printf(__VA_ARGS__)


unsigned long long prim_int63_make_Coq_Numbers_Cyclic_Abstract_CarryType_carry_C0(unsigned long long $arg0, unsigned long long *$argv)
{
  *((unsigned long long *) $argv + 0LLU) = 1024LLU;
  *((unsigned long long *) $argv + 1LLU) = $arg0;
  return ((unsigned long long) $argv) + 1LLU;
}

value prim_int63_alloc_make_Coq_Numbers_Cyclic_Abstract_CarryType_carry_C0(struct thread_info *$tinfo, unsigned long long $arg0)
{
  // trace("Calling mkC0 with %llu (%p)\n", Unsigned_long_val($arg0), (void*)$arg0);
  register value *$alloc;
  register value *$limit;
  $limit = (*$tinfo).limit;
  $alloc = (*$tinfo).alloc;
 if (!(2LLU <= $limit - $alloc)) {
    /*skip*/;
    (*$tinfo).nalloc = 2LLU;
    garbage_collect($tinfo);
    /*skip*/;
    $alloc = (*$tinfo).alloc;
    $limit = (*$tinfo).limit;
  }
  *($alloc + 0LLU) = 1024LLU;
  *($alloc + 1LLU) = $arg0;
  (*$tinfo).alloc = (*$tinfo).alloc + 2LLU;
  // trace ("addc returns adress: %p", (void*)(((unsigned long long *) $alloc) + 1LLU));
  return (value) ((unsigned long long *) $alloc + 1LLU);
}

value prim_int63_make_Coq_Numbers_Cyclic_Abstract_CarryType_carry_C1(unsigned long long $arg0, unsigned long long *$argv)
{
  *((unsigned long long *) $argv + 0LLU) = 1025LLU;
  *((unsigned long long *) $argv + 1LLU) = $arg0;
  return ((unsigned long long) $argv) + 1LLU;
}

value prim_int63_alloc_make_Coq_Numbers_Cyclic_Abstract_CarryType_carry_C1(struct thread_info *$tinfo, unsigned long long $arg0)
{
  // trace("Calling mkC1\n");
  register value *$alloc;
  register value *$limit;
  $limit = (*$tinfo).limit;
  $alloc = (*$tinfo).alloc;
  if (!(2LLU <= $limit - $alloc)) {
    (*$tinfo).nalloc = 2LLU;
    garbage_collect($tinfo);
    $alloc = (*$tinfo).alloc;
    $limit = (*$tinfo).limit;
  }
  *($alloc + 0LLU) = 1025LLU;
  *($alloc + 1LLU) = $arg0;
  (*$tinfo).alloc = (*$tinfo).alloc + 2LLU;
  return (value) ($alloc + 1LLU);
}

primintcarry mk_C0(struct thread_info *ti, primint x)
{
  return prim_int63_alloc_make_Coq_Numbers_Cyclic_Abstract_CarryType_carry_C0(ti, x);
}

primintcarry mk_C1(struct thread_info *ti, primint x)
{
  return prim_int63_alloc_make_Coq_Numbers_Cyclic_Abstract_CarryType_carry_C1(ti, x);
}

value prim_int63_make_Coq_Init_Datatypes_prod_pair(unsigned long long $arg0, unsigned long long $arg1, value *$argv)
{
  *($argv + 0LLU) = 2048LLU;
  *($argv + 1LLU) = $arg0;
  *($argv + 2LLU) = $arg1;
  return (value) ($argv + 1LLU);
}

value prim_int63_alloc_make_Coq_Init_Datatypes_prod_pair(struct thread_info *$tinfo, unsigned long long $arg0, unsigned long long $arg1)
{
  register value *$argv;
  $argv = (*$tinfo).alloc;
  *($argv + 0LLU) = 2048LLU;
  *($argv + 1LLU) = $arg0;
  *($argv + 2LLU) = $arg1;
  (*$tinfo).alloc = (*$tinfo).alloc + 3LLU;
  return (value) ($argv + 1LLU);
}

void prim_reserve(struct thread_info *ti, uintnat n, value *roots,
                  uintnat nroots)
{
  uintnat i;
  if ((uintnat) (ti->limit - ti->alloc) >= n) return;
  for (i = 0; i < nroots; i++) ti->args[i] = roots[i];
  garbage_collect_with_roots(ti, (value) nroots, (value) n);
  for (i = 0; i < nroots; i++) roots[i] = ti->args[i];
}

/* The pair (x, y). [x] and [y] may be heap values (see prim_float_frshiftexp):
   they are kept alive if the allocation collects. */
primintpair mk_pair(struct thread_info *ti, value x, value y)
{
  value roots[2] = { x, y };
  prim_reserve(ti, 3, roots, 2);
  return prim_int63_alloc_make_Coq_Init_Datatypes_prod_pair(ti, roots[0],
                                                            roots[1]);
}

primintcarry prim_int63_addc(struct thread_info *ti, primint x, primint y)
{
  unsigned long long xr = Unsigned_long_val(x);
  unsigned long long yr = Unsigned_long_val(y);
  trace("Calling prim_int63_addc on %llu and %llu\n", xr, yr);
  register unsigned long long r = xr + yr;
  trace("Result: %llu\n", r);
  if (r > PRIM_INT63_MAXUINT) { return mk_C1(ti, Val_long (r)); }
  else { return mk_C0(ti, Val_long (r)); }
}

primintcarry prim_int63_addcarryc(struct thread_info *ti, primint x, primint y)
{
  trace("Calling prim_int63_addcarryc\n");
  /* At most 2^64 - 1: the carry is the bit 63 of the sum. */
  uintnat r = Unsigned_long_val(x) + Unsigned_long_val(y) + 1;
  if (r > PRIM_INT63_MAXUINT) { return mk_C1(ti, Val_long(r)); }
  else { return mk_C0(ti, Val_long(r)); }
}

primintcarry prim_int63_subc(struct thread_info *ti, primint x, primint y)
{ 
  unsigned long long xr = Unsigned_long_val(x);
  unsigned long long yr = Unsigned_long_val(y);
  register unsigned long long r = xr - yr;
  trace("Calling prim_int63_subc on %llu and %llu: %llu\n", xr, yr, r);
  if (yr <= xr) { return mk_C0(ti, Val_long(r)); }
  else { return mk_C1(ti, Val_long(r)); }
}

primintcarry prim_int63_subcarryc(struct thread_info *ti, primint x, primint y)
{
  trace("Calling prim_int63_subcarryc\n");
  uintnat xr = Unsigned_long_val(x);
  uintnat yr = Unsigned_long_val(y);
  uintnat r = xr - yr - 1;
  if (yr < xr) { return mk_C0(ti, Val_long(r)); }
  else { return mk_C1(ti, Val_long(r)); }
}

#define maxuint31 0x7FFFFFFF

/* The kernel's [Uint63.mulc_aux]: [x * y = h * 2^63 + l].
   precondition : (x lsr 62 = 0 || y lsr 62 = 0) */
static void mulc_aux(unsigned long long x, unsigned long long y,
                     unsigned long long *hp, unsigned long long *lp) {
  unsigned long long lx = x & maxuint31;
  unsigned long long ly = y & maxuint31;
  unsigned long long hx = x >> 31;
  unsigned long long hy = y >> 31;
  // hx and hy are 32 bits value but at most one is 32
  unsigned long long hxy = hx * hy; // 63 bits
  unsigned long long hxly = hx * ly; // 63 bits
  unsigned long long lxhy = lx * hy; // 63 bits
  unsigned long long lxy  = lx * ly; // 62 bits
  unsigned long long l  = lxy | (hxy << 62); // 63 bits
  unsigned long long h  = hxy >> 1; // 62 bits
  unsigned long long hl = (hxly + lxhy) & PRIM_INT63_MAXUINT; // We can have a carry
  if (hl < hxly) h = h + (1ULL << 31);
  unsigned long long hl2 = (hl << 31) & PRIM_INT63_MAXUINT;
  l = (l + hl2) & PRIM_INT63_MAXUINT;
  if (l < hl2) h = h + 1;
  h  = h + (hl >> 32);
  trace("Multiplication mulc_aux gives: (%llu, %llu)\n", h, l);
  *hp = h;
  *lp = l;
}

primintpair prim_int63_mulc (struct thread_info *ti, primint xp, primint yp) {
  unsigned long long x = Unsigned_long_val(xp);
  unsigned long long y = Unsigned_long_val(yp);
  unsigned long long h, l;
  trace("Calling prim_int63_mulc on %llu and %llu\n", x, y);
  if (x >> 62 == 0 || y >> 62 == 0)
    mulc_aux(x, y, &h, &l);
  else {
    unsigned long long yl = y ^ (1ULL << 62);
    mulc_aux(x, yl, &h, &l);
    /* h << 63 + l = x * yl
       x * y = x * (1 << 62 + yl)  =
       x << 62 + x*yl = x << 62 + h << 63 + l
       The sum l + x << 62 is taken modulo 2^63, as in the kernel. */
    unsigned long long l2 = (l + ((x << 62) & PRIM_INT63_MAXUINT)) & PRIM_INT63_MAXUINT;
    if (l2 < l) h = h + 1;
    h = h + (x >> 1);
    l = l2;
  }
  trace("Multiplication gives: (%llu, %llu)\n", h, l);
  return (mk_pair (ti, Val_long(h), Val_long(l)));
}

/* [div21 xh xl y] returns [q % 2^63, r]
    s.t. [xh * 2^63 + xl = q * y + r] and [r < y].
    When [y] is [0], returns [0, 0]. */

/* division of two numbers by one
   precondition: xh < y *)
  outputs: q, r s.t. x = q * y + r, r < y */

primintpair prim_int63_diveucl_21_long(struct thread_info *ti, unsigned long long xh, unsigned long long xl, 
  unsigned long long y)
{   
  trace("Calling prim_int63_diveucl_21 with %llu, %llu and %llu\n", xh, xl, y);
  /* nh might temporarily grow as large as 2*y - 1 in the loop body,
     so we store it as a 64-bit unsigned integer */
  unsigned long long nh = xh & PRIM_INT63_MAXUINT;
  unsigned long long nl = xl & PRIM_INT63_MAXUINT;
  unsigned long long q = 0;
  unsigned int i = 0;
  if (((nh & (1LLU << 63)) != 0)) trace("msb is set\n");
  for (i = 0; i < 63; i++) {
    /* invariants: 0 <= nh < y, nl = (xl*2^i) % 2^63,
       (q*y + nh) * 2^(63-i) + (xl % 2^(63-i)) = (xh%y) * 2^63 + xl */
    nh = (nh << 1) | (nl >> 62);
    nl = (nl << 1) & PRIM_INT63_MAXUINT;
    q = q << 1;
    if (nh >= y) { q = q | 1LLU; nh = nh - y; }
  }
  trace("Result: %llu, %llu\n", q, nh & 18446744073709551615ULL);
  return mk_pair(ti, Val_long(q), Val_long(nh & 18446744073709551615ULL));
}

primintpair prim_int63_diveucl_21(struct thread_info *ti, primint xh, primint xl, primint y) {
  unsigned long long xhl = Unsigned_long_val(xh);
  unsigned long long xll = Unsigned_long_val(xl);
  unsigned long long yl = Unsigned_long_val(y);
  if (yl <= xhl) return mk_pair (ti, Val_long(0), Val_long(0));
  else
    return prim_int63_diveucl_21_long(ti, xhl, xll, yl);
}

primintpair prim_int63_diveucl(struct thread_info *ti, primint xp, primint yp)
{
  unsigned long long x = Unsigned_long_val(xp);
  unsigned long long y = Unsigned_long_val(yp);
  trace("Calling prim_int63_diveucl\n");
  if (y == 0) return (mk_pair (ti, Val_long(0), Val_long(x)));
  else 
    return (mk_pair (ti, Val_long(x / y), Val_long(x % y)));
}

#define uint_size 63

primint prim_int63_addmuldiv(primint pp, primint xp, primint yp)
{
  trace("Calling prim_int63_addmuldiv\n");
  unsigned long long p = Unsigned_long_val(pp);
  unsigned long long x = Unsigned_long_val(xp);
  unsigned long long y = Unsigned_long_val(yp);
  if (63 < p) return Val_long(0);
  else { 
    unsigned long long r = ((x << p) & PRIM_INT63_MAXUINT) | y >> (uint_size - p);
    trace("Calling addmuldiv with %llu, %llu and %llu: %llu\n", p, x, y, r);
    return Val_long(r);
  }
}
