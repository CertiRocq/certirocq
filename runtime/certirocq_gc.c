/* CertiRocq's additions to CertiGraph's collector, see certirocq_gc.h. */

#include <stddef.h>
#include "certirocq_gc.h"

void garbage_collect_with_roots(struct thread_info *ti, value n, value nalloc)
/* See the header file for the interface-spec of this function. */
{
  struct stack_frame frame;
  frame.root = ti->args;
  frame.next = ti->args + (uintnat) n;
  frame.prev = ti->fp;
  ti->fp = &frame;
  ti->nalloc = (uintnat) nalloc;
  garbage_collect(ti);
  ti->fp = frame.prev;
}

/* The ratio of the sizes of consecutive generations, as in gc_stack.c */
#ifndef RATIO
#define RATIO 2
#endif

/* Defined in gc_stack.c */
void create_space(struct space *s, uintnat n);
void do_generation(struct space *from, struct space *to, struct stack_frame *fr);
void resume(struct thread_info *ti);
void certirocq_out_of_memory(void);

int certirocq_generation(struct thread_info *ti, value v)
{
  struct heap *h = ti->heap;
  int i;
  if (!certirocq_is_ptr(v)) return -1;
  for (i = 0; i < MAX_SPACES; i++) {
    struct space *s = h->spaces + i;
    if (s->start != NULL && s->start <= (value *) v && (value *) v < s->rem_limit)
      return i;
  }
  return -1;
}

/* The size of generation i: of the generation if it exists, else the one
   the collector would give it */
static uintnat space_size(struct heap *h, int i)
{
  struct space *s = h->spaces + i;
  if (s->start != NULL) return (uintnat) (s->rem_limit - s->start);
  return RATIO * space_size(h, i - 1);
}

void certirocq_collect_younger(struct thread_info *ti, int k, uintnat n,
                              value *roots, uintnat nroots)
{
  struct heap *h = ti->heap;
  struct stack_frame frame;
  int i;
  frame.root = roots;
  frame.next = roots + nroots;
  frame.prev = ti->fp;
  ti->fp = &frame;
  h->spaces[0].limit = ti->limit;
  h->spaces[0].next = ti->alloc;
  for (i = 0; ; i++) {
    struct space *to = h->spaces + i + 1;
    if (i + 1 == MAX_SPACES) certirocq_out_of_memory();
    if (to->start == NULL) create_space(to, RATIO * space_size(h, i));
    do_generation(h->spaces + i, to, ti->fp);
    if (i + 1 >= k) {
      uintnat room = (uintnat) (to->limit - to->next), below = space_size(h, i);
      if (room >= below && room - below >= (i + 1 == k ? n : 0)) break;
    }
  }
  ti->fp = frame.prev;
  ti->nalloc = 0;
  resume(ti);
}

value *certirocq_alloc_old(struct thread_info *ti, uintnat n, int *gen,
                          value *roots, uintnat nroots)
{
  struct heap *h = ti->heap;
  value *p;
  int k;
  /* k: the first generation >= 1 that, empty, has room for the n words and
     for all of generation k - 1 */
  for (k = 1; k < MAX_SPACES; k++) {
    uintnat size = space_size(h, k), below = space_size(h, k - 1);
    if (size >= below && size - below >= n) break;
  }
  if (k == MAX_SPACES) return NULL;
  certirocq_collect_younger(ti, k, n, roots, nroots);
  /* Generation k was emptied, and has room for the n words and for all of
     generation k - 1 by the choice of k, or the collection stopped at k,
     with that room */
  p = h->spaces[k].next;
  h->spaces[k].next += n;
  *gen = k;
  return p;
}

struct closure {
  value (*func)(struct thread_info *, value, value);
  value env;
};

value closure_call(struct thread_info *$tinfo, value $clo, value $arg)
{
  register value (*$f)(struct thread_info*, value, value);
  register value $envi;
  register value $tmp;
  $f = (*((struct closure *) $clo)).func;
  $envi = (*((struct closure *) $clo)).env;
  $tmp = $f($tinfo, $envi, $arg);
  return $tmp;
}
