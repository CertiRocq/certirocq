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
   first generation k >= 1 that, empty, has room for them and for all of
   generation k - 1, creating it if needed (with the size the collector would
   give it, RATIO times that of k - 1).

   First it collects generations 0 to k - 1 (certirocq_collect_younger). So
   every value the block can point to when it is initialised is in generation
   k or an older one: the block points to no younger generation, and the
   remembered sets need nothing. It returns NULL, without collecting, if there
   is no such k. The caller writes the header at the address returned, then
   initialises the n - 1 words that follow it before anything can collect.

   Both keep the invariants of CertiGraph's proof of the collector
   (CertiGC/GCGraph.v, gc_spec.v): the generations that exist are 0 to some
   m, generation i has NURSERY_SIZE * 2^i words (ti_size_spec), each has room
   for all of the one below it (safe_to_copy_heap), do_generation collects a
   generation when all the younger ones are empty, and a pointer from a block
   to a younger generation j is in the remembered set of some generation
   k <= j (no_unrecorded_backward_edge: a later write to the block goes
   through mutable_update, which records it in the nursery's, k = 0). Issue
   #234: the earlier certirocq_alloc_old could create generation k before
   generations 1 to k - 1, and recorded a remembered-set entry for every word
   of the block that pointed to a younger generation. */

int certirocq_generation(struct thread_info *ti, value v);
/* The generation of v, or -1 if v is not a pointer into the heap. */

void certirocq_collect_younger(struct thread_info *ti, int k, uintnat n,
                              value *roots, uintnat nroots);
/* Collects generations 0 to k - 1 (k >= 1), and on, as the collector does,
   until a generation i + 1 >= k has room for all of generation i, and for n
   more words if i + 1 = k, with roots[0..nroots) as additional roots, kept
   alive and updated. Then every value is in generation k or an older one, and
   the nursery is empty. */

value *certirocq_alloc_old(struct thread_info *ti, uintnat n, int *gen,
                          value *roots, uintnat nroots);
/* n words (the header included) in an older generation, *gen, as above,
   after collecting the younger generations, with roots[0..nroots) as
   additional roots. */

value closure_call(struct thread_info *, value, value);
/* Applies a closure of the generated code to an argument. */

/* Floating-point numbers. */
#define Double_tag 253
#define Double_wosize ((sizeof(double) / sizeof(value)))
#define Double_val(v) (* (double *)(v))
#define Store_double_val(v,d) (* (double *)(v) = (d))

#endif /* CERTIROCQ_GC_H */
