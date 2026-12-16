/* The eliminator of cnum (remap.v): the branches are closures, the one of CZero takes tt */
#include "values.h"
#include "cnum_elim.h"

value cnum_elim(struct thread_info *tinfo, value n, value zero, value succ) {
  if (Long_val(n) == 0) return closure_call(tinfo, zero, Val_long(0));
  return closure_call(tinfo, succ, Val_long(Long_val(n) - 1));
}
