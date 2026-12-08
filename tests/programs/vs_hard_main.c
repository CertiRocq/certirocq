#include "print.h"
extern value body(struct thread_info *);
int main(void) {
  print_bool(body(make_tinfo()));
  printf("\n");
  return 0;
}
