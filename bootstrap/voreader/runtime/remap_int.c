/* The external definitions of the operations that remap_int.h defines (see
   REMAP_INT_DEF there), and the function that reports their overflows */

#define REMAP_INT_DEF
#include <stdio.h>
#include <stdlib.h>
#include "remap_int.h"

void ri_overflow(const char *op) {
  fprintf(stderr, "remap_int: overflow in %s\n", op);
  abort();
}
