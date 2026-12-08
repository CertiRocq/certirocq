#include <assert.h>
#include <stdint.h>
#include "gc_stack.h"
#include GLUE_HEADER

extern value body(struct thread_info *);

int main(void) {
  struct thread_info *ti = make_tinfo();
  value f = body(ti);
  assert(get_tests_singleton_tag(make_tests_singleton_Single()) == 0);
  value b = make_Corelib_Init_Datatypes_bool_false();
  value storage[2] = {0, 0};
  value *before = ti->alloc;
  value d = alloc_make_tests_D_K(ti, b);
  assert(d == b && ti->alloc == before);
  assert(make_tests_D_K(b, storage) == b && storage[0] == 0);
  assert(get_tests_D_tag(d) == 0);
  assert(call(ti, f, d) == make_Corelib_Init_Datatypes_bool_true());

  value zero = make_Corelib_Init_Datatypes_nat_O();
  value n = make_Corelib_Init_Datatypes_nat_S(zero, storage);
  assert(n == (value)(uintptr_t)(storage + 1));
  assert(get_Corelib_Init_Datatypes_nat_tag(n) == 1);
  assert(get_args(n)[0] == zero);
  before = ti->alloc;
  assert(alloc_make_tests_N_Wrap(ti, n) == n && ti->alloc == before);
  assert(get_tests_N_tag(n) == 0);
  assert(alloc_make_tests_P_Pack(ti, b) == b && ti->alloc == before);
  assert(get_tests_P_tag(b) == 0);
  n = alloc_make_Corelib_Init_Datatypes_nat_S(ti, zero);
  assert(ti->alloc == before + 2 && get_args(n)[0] == zero);
  return 0;
}
