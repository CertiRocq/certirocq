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

value *certirocq_alloc_old(struct thread_info *ti, uintnat n, int *gen)
{
  struct heap *h = ti->heap;
  int k;
  for (k = 1; k < MAX_SPACES; k++) {
    struct space *s = h->spaces + k;
    uintnat below = space_size(h, k - 1);
    if (s->start == NULL) {
      uintnat size = space_size(h, k);
      if (size < below || size - below < n) continue;
      create_space(s, size);
    }
    if ((uintnat) (s->limit - s->next) >= below
        && (uintnat) (s->limit - s->next) - below >= n) {
      value *p = s->next;
      s->next += n;
      *gen = k;
      return p;
    }
  }
  return NULL;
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
