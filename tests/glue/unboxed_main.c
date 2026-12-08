#include <assert.h>
#include "gc_stack.h"
#include GLUE_HEADER

extern value body(struct thread_info *);

int main(void) {
  struct thread_info *ti = make_tinfo();
  value t = body(ti);
  unsigned leaf = REMAPPED ? 1 : 0;
  unsigned node = REMAPPED ? 0 : 1;
  assert(get_unboxed_tree_tag(t) == node);
  value left = get_args(t)[0];
  assert((left & 1) && get_unboxed_tree_tag(left) == leaf);
  value right = get_args(t)[1];
  assert(get_unboxed_tree_tag(right) == node);
  value two = get_args(right)[0];
  assert(!(two & 1) && get_unboxed_tree_tag(two) == leaf);
  assert(get_Corelib_Init_Datatypes_nat_tag(get_args(two)[0]) == 1);
  assert(get_unboxed_tree_tag(get_args(right)[1]) == leaf);

  value zero = make_Corelib_Init_Datatypes_nat_O();
  value storage[2];
  value boxed = make_unboxed_tree_Leaf(zero, storage);
  assert(!(boxed & 1) && get_unboxed_tree_tag(boxed) == leaf);
  assert(get_args(boxed)[0] == zero);
  boxed = alloc_make_unboxed_tree_Leaf(ti, zero);
  assert(get_unboxed_tree_tag(boxed) == leaf && get_args(boxed)[0] == zero);
  return 0;
}
