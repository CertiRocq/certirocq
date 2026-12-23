/* CertiRocq's additions to CertiGraph's collector, see certirocq_gc.h. */

#include <stddef.h>
#include "certirocq_gc.h"

void garbage_collect_with_roots(struct thread_info *ti, value n, value nalloc)
/* See the header file for the interface-spec of this function.
   The arguments ti->args[0..n) are copied into a local array of roots, which a pushed
   frame describes, and copied back after the collection; garbage_collect does not read
   ti->args.  (A frame over ti->args itself would make the frame's roots and the thread
   info overlap, and garbage_collect's specification cannot be met then.) */
{
  struct stack_frame frame;
  value roots[MAX_ARGS];
  uintnat k = (uintnat) n;
  uintnat i;
  for (i = 0; i < k; i++)
    roots[i] = ti->args[i];
  frame.next = roots + k;
  frame.root = roots;
  frame.prev = ti->fp;
  ti->fp = &frame;
  ti->nalloc = (uintnat) nalloc;
  garbage_collect(ti);
  for (i = 0; i < k; i++)
    ti->args[i] = roots[i];
  ti->fp = frame.prev;
}

/* The ratio of the sizes of consecutive generations, as in gc_stack.c */
#ifndef RATIO
#define RATIO 2
#endif

/* Defined in gc_stack.c */
void create_space_with(struct space *s, uintnat n, void (*fail)(char *));
void oom_with(char *s);
void do_generation(struct space *from, struct space *to, struct stack_frame *fr);
void resume(struct thread_info *ti);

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

/* The size of generation i, which exists */
static uintnat space_size(struct heap *h, int i)
{
  struct space *s = h->spaces + i;
  return (uintnat) (s->rem_limit - s->start);
}

/* Collects generation k into generation k + 1, then, as the collector does,
   each generation into the next, until one has room for all of the one below
   it, with roots[0..nroots) as additional roots. Generations 0 to k - 1 are
   empty. */
static void collect_from(struct thread_info *ti, int k,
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
  for (i = k; ; i++) {
    struct space *to = h->spaces + i + 1;
    /* As in garbage_collect, the program runs out of memory when the generations
       run out, or when malloc fails to create the next one */
    if (i + 1 == MAX_SPACES) oom_with("Ran out of generations\n");
    if (to->start == NULL) create_space_with(to, RATIO * space_size(h, i), oom_with);
    do_generation(h->spaces + i, to, ti->fp);
    if (space_size(h, i) <= (uintnat) (to->limit - to->next)) break;
  }
  ti->fp = frame.prev;
  ti->nalloc = 0;
  resume(ti);
}

/* Whether generation k (which exists) has room for n words, and then still
   for m words in the nursery if k = 0, or for all of generation k - 1 if
   k >= 1 */
static int has_room(struct thread_info *ti, int k, uintnat n, uintnat m)
{
  struct heap *h = ti->heap;
  uintnat room, below;
  if (k == 0) {
    room = (uintnat) (ti->limit - ti->alloc);
    return room >= n && room - n >= m;
  }
  room = (uintnat) (h->spaces[k].limit - h->spaces[k].next);
  below = space_size(h, k - 1);
  return room >= below && room - below >= n;
}

value *certirocq_alloc(struct thread_info *ti, uintnat n, uintnat m, int *gen,
                       value *roots, uintnat nroots)
{
  struct heap *h = ti->heap;
  value *p;
  int k;
  for (k = 0; ; k++) {
    /* Generations 0 to k - 1 are empty */
    if (has_room(ti, k, n, m)) break;
    collect_from(ti, k, roots, nroots);
    if (has_room(ti, k, n, m)) break;
  }
  if (k == 0) {
    p = ti->alloc;
    ti->alloc += n;
  } else {
    p = h->spaces[k].next;
    h->spaces[k].next += n;
  }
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
