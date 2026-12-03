/* Runs a test program of Programs.v: prints the names of the checks that
   fail, and the number of checks. Exits with status 1 if a check fails. */

#include <stdio.h>
#include "gc_stack.h"
#include "prim_string.h"

extern value body(struct thread_info *);

int main(int argc, char *argv[])
{
  /* the pair of the number of checks and of the list of the names of
     those that fail */
  value r = body(make_tinfo());
  long checks = (long) Long_val(Field(r, 0));
  long failures = 0;
  for (value l = Field(r, 1); Is_block(l); l = Field(l, 1)) {
    value name = Field(l, 0);
    printf("FAIL %s: %.*s\n", argv[0], (int) prim_strlen(name),
           Bp_val(name));
    failures++;
  }
  printf("%s: %ld/%ld checks passed\n", argv[0], checks - failures, checks);
  return failures != 0;
}
