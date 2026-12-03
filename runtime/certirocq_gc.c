/* CertiRocq's additions to CertiGraph's collector, see certirocq_gc.h. */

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
