#ifndef CERTIROCQ_GC_H
#define CERTIROCQ_GC_H

/* CertiRocq's additions to the interface of CertiGraph's collector.
   gc_stack.c, gc_stack.h and values.h are CertiGraph's verified files
   (CertiGC/GC_Source), unchanged: do not edit them, add here instead. */

#include "values.h"
#include "gc_stack.h"

void garbage_collect_with_roots(struct thread_info *ti, value n, value nalloc);
/* Like garbage_collect, with ti->args[0..n) as additional roots
   and ti->nalloc set to nalloc.  The generated code calls it. */

static inline _Bool certirocq_is_ptr(value x)
/* Tells whether x is a pointer.  If it is not, it is an integer.
   The generated code calls it. */
{
  return (((intnat) x) & 1) == 0;
}

value closure_call(struct thread_info *, value, value);
/* Applies a closure of the generated code to an argument. */

/* Floating-point numbers. */
#define Double_tag 253
#define Double_wosize ((sizeof(double) / sizeof(value)))
#define Double_val(v) (* (double *)(v))
#define Store_double_val(v,d) (* (double *)(v) = (d))

#endif /* CERTIROCQ_GC_H */
