#include "values.h"
#include "prim_int63.h"

#ifndef PRIM_ARRAY_H
#define PRIM_ARRAY_H 1

/* Primitive arrays (Corelib.Array.PrimArray): persistent arrays, as in Rocq's
   kernel (kernel/parray.ml), whose algorithm and costs this follows.

   An array is one of:

   - A literal: the block [default; v_0; ...; v_{n-1}] of tag
     PARRAY_LITERAL_TAG (0), that the generated code builds as the constructor
     [array_ctor_tag] of LambdaANF (see theories/LambdaANF/term.v). The
     compiler treats it as immutable data, and may share it between several
     evaluations of the literal (e.g. when it lifts closed literals to the
     toplevel): it is never written to. [set] and [copy] on a literal copy it
     (copy on write); the other operations read it.

   - A reference: the block [kind] of tag PARRAY_REF_TAG, whose kind is
     either a store, the block [default; v_0; ...; v_{n-1}] of tag
     PARRAY_STORE_TAG (Array (store, default) in parray.ml), or a diff node,
     the block [i; v; next] of tag PARRAY_DIFF_TAG (Updated (i, v, next) in
     parray.ml): the array [next] with [v] at index [i].

   Each store belongs to one reference, the root of a tree of references whose
   diff nodes lead to it. As in parray.ml, every operation on a reference
   first reroots it: it moves the store to it, inverting the diff nodes on the
   way. [set] then updates the store in place, and turns its argument into a
   diff node to the result.

   A write that makes an older block point to a younger one goes through the
   collector's write barrier (mutable_update), so that its remembered set
   records it; the others need not, and do not. Small arrays are allocated in
   the nursery; large stores directly in an older generation (pretenured, see
   certirocq_alloc_old in certirocq_gc.h).

   Each operation takes first the type of the elements, erased: it is unused.
   All but max_length take the thread info, as rerooting may collect. */

typedef value primarray;

/* The tag of a block. Not Tag_val of values.h, which indexes its pointer
   with an unsigned offset (-sizeof(value)), an overflow that UBSan rejects */
#define Parray_tag(v) Tag_hd(Hd_val(v))

#define PARRAY_LITERAL_TAG 0
#define PARRAY_REF_TAG 1
#define PARRAY_STORE_TAG 2
#define PARRAY_DIFF_TAG 3

/* The same bound as Rocq's kernel, so that [length] gives the same results */
#define PARRAY_MAX_LENGTH 4194303

struct thread_info;

/* Makes the reference roots[0] the root of its tree. If that collects, the
   heap values roots[0..nroots) are kept alive and updated. nroots <= 4. */
extern void prim_array_reroot(struct thread_info *tinfo, value *roots,
                              uintnat nroots);

/* The operations that do not allocate are inlined, as in prim_int63.h:
   prim_array.c defines PRIM_ARRAY_DEF as empty for their external
   definitions. */
#ifndef PRIM_ARRAY_DEF
#define PRIM_ARRAY_DEF static inline
#endif

/* The block [default; v_0; ...] of [a]: [a] itself if it is a literal, else
   its store, after rerooting it */
static inline value prim_array_contents(struct thread_info *tinfo, primarray a)
{
  if (Parray_tag(a) == PARRAY_LITERAL_TAG) return a;
  if (Parray_tag(Field(a, 0)) != PARRAY_STORE_TAG) prim_array_reroot(tinfo, &a, 1);
  return Field(a, 0);
}

/* [a.[i]]: the default value if [i] is out of bounds */
PRIM_ARRAY_DEF value prim_array_get(struct thread_info *tinfo, value ty,
                                    primarray a, primint i)
{
  value s = prim_array_contents(tinfo, a);
  uintnat n = Wosize_val(s) - 1;
  uintnat j = Unsigned_long_val(i);
  return j < n ? Field(s, j + 1) : Field(s, 0);
}

PRIM_ARRAY_DEF value prim_array_default(struct thread_info *tinfo, value ty,
                                        primarray a)
{
  return Field(prim_array_contents(tinfo, a), 0);
}

PRIM_ARRAY_DEF primint prim_array_length(struct thread_info *tinfo, value ty,
                                         primarray a)
{
  return Val_long(Wosize_val(prim_array_contents(tinfo, a)) - 1);
}

PRIM_ARRAY_DEF primint prim_array_max_length(void)
{
  return Val_long(PARRAY_MAX_LENGTH);
}

/* An array of length min(n, PARRAY_MAX_LENGTH), all of whose values are d */
extern primarray prim_array_make(struct thread_info *tinfo, value ty,
                                 primint n, value d);
/* [a] with [v] at [i], or [a] itself if [i] is out of bounds */
extern primarray prim_array_set(struct thread_info *tinfo, value ty,
                                primarray a, primint i, value v);
/* A new array, with the same values as [a] */
extern primarray prim_array_copy(struct thread_info *tinfo, value ty,
                                 primarray a);

#endif // PRIM_ARRAY_H
