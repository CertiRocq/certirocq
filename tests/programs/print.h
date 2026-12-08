/* Test-side renderers for the concrete datatypes used by these programs. */
#ifndef CERTIROCQ_TEST_PRINT_H
#define CERTIROCQ_TEST_PRINT_H

#include <stdint.h>
#include <stdio.h>
#include "gc_stack.h"

static value field(value v, size_t n) { return ((value *)(uintptr_t)v)[n]; }
static unsigned tag(value v) {
  return (v & 1) ? (unsigned)((uintptr_t)v >> 1)
                 : (unsigned)(((value *)(uintptr_t)v)[-1] & 255);
}
/* Loader.v maps bool constructors to [false; true]. */
static void print_bool(value v) { fputs(tag(v) == 0 ? "false" : "true", stdout); }
static void print_nat(value v) {
  if (v & 1) fputs("O", stdout);
  else { fputs("(S ", stdout); print_nat(field(v, 0)); fputs(")", stdout); }
}
static void print_list(value v, void (*elem)(value)) {
  if (v & 1) fputs("nil", stdout);
  else {
    fputs("(cons ", stdout); elem(field(v, 0)); fputs(" ", stdout);
    print_list(field(v, 1), elem); fputs(")", stdout);
  }
}
static void print_positive(value v) {
  unsigned t = tag(v);
  if (v & 1) fputs("xH", stdout);
  else {
    fputs(t == 0 ? "(xI " : "(xO ", stdout);
    print_positive(field(v, 0)); fputs(")", stdout);
  }
}
static void print_Z(value v) {
  unsigned t = tag(v);
  if (v & 1) fputs("Z0", stdout);
  else {
    fputs(t == 0 ? "(Zpos " : "(Zneg ", stdout);
    print_positive(field(v, 0)); fputs(")", stdout);
  }
}
static void print_pair(value v, void (*first)(value), void (*second)(value)) {
  fputs("(pair ", stdout); first(field(v, 0)); fputs(" ", stdout);
  second(field(v, 1)); fputs(")", stdout);
}
#endif
