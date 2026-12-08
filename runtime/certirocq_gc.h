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

/* Pretenuring: large blocks allocated directly in an older generation.

   The collector stops collecting at the first generation i + 1 that has room
   for a collection of all of generation i (the words of its blocks and of its
   remembered set): so each generation k >= 1 has room for all of generation
   k - 1. certirocq_alloc_old keeps that true: it allocates n words in the
   first generation k >= 1 that still has room for all of generation k - 1
   afterwards, creating k if needed (with the size the collector would give
   it, RATIO times that of k - 1, and possibly leaving lower generations
   uncreated). It returns NULL if there is none. The caller writes the header
   at the address returned, then initialises the n - 1 words that follow it
   before anything can collect. A pointer from such a block to a value of a
   younger generation must be written with mutable_update, as for any older
   block. */

int certirocq_generation(struct thread_info *ti, value v);
/* The generation of v, or -1 if v is not a pointer into the heap. */

value *certirocq_alloc_old(struct thread_info *ti, uintnat n, int *gen);
/* n words (the header included) in an older generation, *gen, as above. */

value closure_call(struct thread_info *, value, value);
/* Applies a closure of the generated code to an argument. */

/* Floating-point numbers. */
#define Double_tag 253
#define Double_wosize ((sizeof(double) / sizeof(value)))
#define Double_val(v) (* (double *)(v))
#define Store_double_val(v,d) (* (double *)(v) = (d))

#endif /* CERTIROCQ_GC_H */
