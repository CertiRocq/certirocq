#include <string.h>
#include "certirocq_gc.h"
/* The external definitions of the operations that prim_array.h inlines */
#define PRIM_ARRAY_DEF
#include "prim_array.h"

/* Whether writing [v] to the field [*p] of a block makes it point from an
   older generation to a younger one, which the collector must then remember.
   Never if [v] is not a pointer or if the field is in the nursery; else if
   [v] is in the nursery, or in a younger generation than the field. A value
   in the same or an older generation needs nothing: the generations younger
   than a collected one are collected with it. */
static inline int old_to_young(struct thread_info *tinfo, value *p, value v)
{
  struct space *nursery = tinfo->heap->spaces;
  int g;
  if (!certirocq_is_ptr(v)) return 0;
  if (nursery->start <= p && p < nursery->rem_limit) return 0;
  if (nursery->start <= (value *) v && (value *) v < nursery->rem_limit) return 1;
  g = certirocq_generation(tinfo, v);
  return g >= 0 && g < certirocq_generation(tinfo, (value) p);
}

/* Writes [v] to [*p], through the collector's write barrier if it makes an
   older block point to a younger one: the remembered set then takes one word
   of the nursery, which the caller has reserved. */
static inline void write_field(struct thread_info *tinfo, value *p, value v)
{
  if (old_to_young(tinfo, p, v)) mutable_update(tinfo, p, v);
  else *p = v;
}

#define WRITE(p, v) write_field(tinfo, &(p), (v))

/* Allocates a block of [wosize] words and tag [tag], in room that the caller
   has reserved. The caller initialises its words. */
static value alloc_block(struct thread_info *tinfo, uintnat wosize, uintnat tag)
{
  value *p = tinfo->alloc;
  *p = (value) ((wosize << 10) | tag);
  tinfo->alloc = p + wosize + 1;
  return (value) (p + 1);
}

/* The words of a reference to a store of length n, and of the store */
#define REF_WORDS 2
#define STORE_WORDS(n) ((n) + 2)
/* The words of a diff node */
#define DIFF_WORDS 4

/* The end of a chain of references (not a pointer) */
#define NIL Val_long(0)

void prim_array_reroot(struct thread_info *tinfo, value *roots, uintnat nroots)
{
  /* rerootk of parray.ml, without its recursion: first walk from the
     reference roots[0] to the root of its tree, inverting the [next] links of
     the diff nodes on the way; then walk back, moving the store one step at a
     time, as each continuation [k'] of rerootk does. Each step may collect:
     the references [cur] and [prev] are kept with the caller's roots. */
  value buf[6];
  uintnat i, nb = nroots + 2, cur = nroots, prev = nroots + 1;
  for (i = 0; i < nroots; i++) buf[i] = roots[i];
  buf[cur] = roots[0];
  buf[prev] = NIL;

  /* Down to the root, inverting the links */
  while (Parray_tag(Field(buf[cur], 0)) == PARRAY_DIFF_TAG) {
    value c, d, parent;
    prim_reserve(tinfo, 1, buf, nb);
    c = buf[cur];
    d = Field(c, 0);
    parent = Field(d, 2);
    WRITE(Field(d, 2), buf[prev]);
    buf[prev] = c;
    buf[cur] = parent;
  }

  /* Back to roots[0], moving the store: [r], the root, with store [a],
     and its child [t], with diff node [d] = (j, v, next): afterwards [t] has
     the store, with [v] at [j], and [r] the diff node (j, a[j], t) */
  while (buf[prev] != NIL) {
    value r, a, t, d, next, v, old;
    uintnat j;
    prim_reserve(tinfo, 5, buf, nb);
    r = buf[cur];
    a = Field(r, 0);
    t = buf[prev];
    d = Field(t, 0);
    next = Field(d, 2);
    j = Long_val(Field(d, 0));
    v = Field(d, 1);
    old = Field(a, j + 1);
    WRITE(Field(a, j + 1), v);
    WRITE(Field(d, 1), old);
    WRITE(Field(d, 2), t);
    WRITE(Field(t, 0), a);
    WRITE(Field(r, 0), d);
    buf[cur] = t;
    buf[prev] = next;
  }

  for (i = 0; i < nroots; i++) roots[i] = buf[i];
}

/* Stores of at least this many words are allocated directly in an older
   generation (pretenured), as large arrays are likely to live long: it saves
   copying them out of the nursery, and arrays larger than the nursery can
   only be allocated so. A guess, not measured. */
#ifndef PARRAY_PRETENURE_WORDS
#define PARRAY_PRETENURE_WORDS (NURSERY_SIZE / 16)
#endif

/* The remembered-set words reserved at a time when filling a pretenured
   store with values of younger generations */
#define BARRIER_BATCH 1024

/* A new reference to a new store of length [n]: a copy of the words of
   roots[0] (a store or a literal of length [n]) if [copy], else [n + 1] times
   roots[0] (the default value, then the values). If that collects,
   roots[0..nroots) are kept alive and updated. nroots <= 2. */
static primarray new_array(struct thread_info *tinfo, uintnat n, int copy,
                           value *roots, uintnat nroots)
{
  value buf[3];
  uintnat i, st = nroots, nb = nroots + 1;
  value store, ref, *p;
  int k;
  for (i = 0; i < nroots; i++) buf[i] = roots[i];

  if (STORE_WORDS(n) >= PARRAY_PRETENURE_WORDS
      && (p = certirocq_alloc_old(tinfo, STORE_WORDS(n), &k)) != NULL) {
    /* Pretenured in generation k. Its words are integers first, as the
       writes below may collect: those of the values of younger generations,
       through the write barrier, in batches of reserved words */
    uintnat room = 0;
    *p = (value) (((n + 1) << 10) | PARRAY_STORE_TAG);
    store = (value) (p + 1);
    for (i = 0; i <= n; i++) Field(store, i) = Val_long(0);
    buf[st] = store;
    for (i = 0; i <= n; i++) {
      value v = copy ? Field(buf[0], i) : buf[0];
      if (old_to_young(tinfo, &Field(buf[st], i), v)) {
        if (room == 0) {
          prim_reserve(tinfo, BARRIER_BATCH, buf, nb);
          room = BARRIER_BATCH;
          /* The collection may have moved the store and the values */
          v = copy ? Field(buf[0], i) : buf[0];
        }
        mutable_update(tinfo, &Field(buf[st], i), v);
        room--;
      } else {
        Field(buf[st], i) = v;
      }
    }
    prim_reserve(tinfo, REF_WORDS, buf, nb);
  } else {
    prim_reserve(tinfo, STORE_WORDS(n) + REF_WORDS, buf, nroots);
    store = alloc_block(tinfo, n + 1, PARRAY_STORE_TAG);
    if (copy)
      memcpy(&Field(store, 0), &Field(buf[0], 0), (n + 1) * sizeof(value));
    else
      for (i = 0; i <= n; i++) Field(store, i) = buf[0];
    buf[st] = store;
  }
  ref = alloc_block(tinfo, 1, PARRAY_REF_TAG);
  Field(ref, 0) = buf[st];
  for (i = 0; i < nroots; i++) roots[i] = buf[i];
  return ref;
}

primarray prim_array_make(struct thread_info *tinfo, value ty, primint n,
                          value d)
{
  /* trunc_size of parray.ml */
  uintnat len = Unsigned_long_val(n);
  value roots[1] = { d };
  if (len > PARRAY_MAX_LENGTH) len = PARRAY_MAX_LENGTH;
  return new_array(tinfo, len, 0, roots, 1);
}

primarray prim_array_set(struct thread_info *tinfo, value ty, primarray a,
                         primint i, value v)
{
  uintnat j = Unsigned_long_val(i);
  value roots[2] = { a, v };
  value s, old, t, d;
  uintnat n;

  if (Parray_tag(a) == PARRAY_LITERAL_TAG) {
    /* Copy on write: the literal stays as it is */
    n = Wosize_val(a) - 1;
    if (j >= n) return a;
    t = new_array(tinfo, n, 1, roots, 2);
    /* The store may be pretenured */
    roots[0] = t;
    prim_reserve(tinfo, 1, roots, 2);
    WRITE(Field(Field(roots[0], 0), j + 1), roots[1]);
    return roots[0];
  }

  /* set of parray.ml: the store [s] of [a], updated in place, goes to a new
     reference [t], and [a] becomes the diff node (j, s[j], t) */
  prim_array_reroot(tinfo, roots, 2);
  n = Wosize_val(Field(roots[0], 0)) - 1;
  if (j >= n) return roots[0];
  prim_reserve(tinfo, REF_WORDS + DIFF_WORDS + 2, roots, 2);
  a = roots[0];
  v = roots[1];
  s = Field(a, 0);
  old = Field(s, j + 1);
  t = alloc_block(tinfo, 1, PARRAY_REF_TAG);
  Field(t, 0) = s;
  d = alloc_block(tinfo, 3, PARRAY_DIFF_TAG);
  Field(d, 0) = Val_long(j);
  Field(d, 1) = old;
  Field(d, 2) = t;
  WRITE(Field(s, j + 1), v);
  WRITE(Field(a, 0), d);
  return t;
}

primarray prim_array_copy(struct thread_info *tinfo, value ty, primarray a)
{
  value roots[1] = { a };
  value s = prim_array_contents(tinfo, a);
  uintnat n = Wosize_val(s) - 1;
  roots[0] = s;
  return new_array(tinfo, n, 1, roots, 1);
}
