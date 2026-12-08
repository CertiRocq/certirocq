/* Raw programs: values that the code that CertiRocq compiles shares between plugins,
   without copying them to the OCaml heap.

   A plugin that runs compiled code (the reader of .vo files, rocq-voreader-plugin) can
   give its result to another one (the compiled compiler or checker) as it is, in the
   heap of its garbage collector, which it keeps rather than freeing it. OCaml holds the
   value through a custom block (whose finalizer frees the heap), and the C stubs of the
   other plugins pass the value itself to their compiled code. The representations of
   the two compiled programs are the same: CertiRocq compiles both.

   The value can point to the blocks of the heap, to blocks outside of any heap (that
   the garbage collectors leave in place), and to the code of the plugin that made it:
   erased proofs are closures. The compiled code that reads the value never moves nor
   follows those pointers, as for its other arguments; a copy of what it gives back must
   copy the blocks of the heap (the custom block can be freed afterwards), and can
   replace the pointers to code, which are erased proofs.

   Include it after gc_stack.h (or gc.h), for [struct heap], and after the headers of
   OCaml. */

#ifndef CERTIROCQ_RAW_H
#define CERTIROCQ_RAW_H

#include <stdint.h>
#include <string.h>
#include <caml/mlvalues.h>
#include <caml/custom.h>

#define CERTIROCQ_RAW_IDENTIFIER "certirocq.raw_program"

struct certirocq_raw {
  value program;                  /* The value */
  struct heap *heap;              /* The heap of its blocks */
  uintptr_t code_start, code_end; /* The code of the plugin that made it */
};

/* The raw program that [v] holds, or NULL if [v] is not a custom block of one */
static inline struct certirocq_raw *certirocq_raw_val(value v) {
  if (Is_block(v) && Tag_val(v) == Custom_tag &&
      strcmp(Custom_ops_val(v)->identifier, CERTIROCQ_RAW_IDENTIFIER) == 0)
    return *((struct certirocq_raw **) Data_custom_val(v));
  return NULL;
}

#ifdef MAX_SPACES /* The definition of [struct heap] (gc_stack.h) */
/* Whether [v] is a block of the heap of [r] */
static inline int certirocq_raw_in_heap(const struct certirocq_raw *r, value v) {
  size_t i;
  if (r == NULL || Is_long(v)) return 0;
  for (i = 0; i < MAX_SPACES; i++) {
    const struct space *s = &r->heap->spaces[i];
    if (s->start != NULL && (value *) v >= s->start && (value *) v < s->rem_limit)
      return 1;
  }
  return 0;
}

#endif

/* Whether [v] points to the code of the plugin that made [r] */
static inline int certirocq_raw_in_code(const struct certirocq_raw *r, value v) {
  return r != NULL && (uintptr_t) v >= r->code_start && (uintptr_t) v < r->code_end;
}

#endif
