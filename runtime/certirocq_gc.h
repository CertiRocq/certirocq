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

/* Blocks allocated outside of the generated code's own allocation (the stores
   of primitive arrays), possibly in an older generation if the nursery is too
   small for them: issue #234.

   certirocq_alloc looks for room for the n words in generations k = 0, 1, ...
   in turn. If generation k has room, the block goes there, without
   collecting. Otherwise it collects generation k into generation k + 1, and
   the block goes into generation k if that made room for it. Else it tries
   generation k + 1. Generation k has room when it has n free words and then
   still m free words in the nursery for k = 0 (the caller's next
   allocations), or room for all of generation k - 1 for k >= 1.

   Collecting generation k into k + 1 goes on, as the collector does, until a
   generation has room for all of the one below it (it creates the next one
   if needed, of RATIO times the size of the one below). Generation k is
   tried only after generations 0 to k - 1 were collected, so they are empty:
   every value the block can point to when it is initialised is in
   generation k or an older one, and the remembered sets need nothing. The
   caller writes the header at the address returned, then initialises the
   n - 1 words that follow it before anything can collect.

   This keeps the invariants of CertiGraph's proof of the collector
   (CertiGC/GCGraph.v, gc_spec.v): the generations that exist are 0 to some
   m, generation i has NURSERY_SIZE * 2^i words (ti_size_spec), each has room
   for all of the one below (safe_to_copy_heap), do_generation collects a
   generation when all the younger ones are empty, and a pointer from a block
   to a younger generation j is in the remembered set of some generation
   k <= j (no_unrecorded_backward_edge: a later write to the block goes
   through mutable_update, which records it in the nursery's, k = 0). Issue
   #234: the earlier allocation of large stores could create generation k
   before generations 1 to k - 1, and recorded a remembered-set entry for
   every word of the block that pointed to a younger generation. */

int certirocq_generation(struct thread_info *ti, value v);
/* The generation of v, or -1 if v is not a pointer into the heap. */

value *certirocq_alloc(struct thread_info *ti, uintnat n, uintnat m, int *gen,
                       value *roots, uintnat nroots);
/* n words (the header included) in generation *gen, as above, and then m
   words free in the nursery (m <= NURSERY_SIZE), with roots[0..nroots) as
   additional roots, kept alive and updated, if it collects. */

value closure_call(struct thread_info *, value, value);
/* Applies a closure of the generated code to an argument. */

/* Floating-point numbers. */
#define Double_tag 253
#define Double_wosize ((sizeof(double) / sizeof(value)))
#define Double_val(v) (* (double *)(v))
#define Store_double_val(v,d) (* (double *)(v) = (d))

#endif /* CERTIROCQ_GC_H */
