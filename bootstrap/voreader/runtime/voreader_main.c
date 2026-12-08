/* The main program of the reader (see voreader.v), in place of the runtime's
   certirocq_run_main.c: the binary holds the reader compiled in each mode, and
   [--mode M] chooses one:
   - verified (the default): voreader.main;
   - fast: voreader.main compiled with remap_nat.v, where nat, positive, N and Z are
     primitive integers.
   build_voreader.sh prefixes the symbols of each compiled reader with its name
   (voreader_fast_, ...), so that they can be linked together. As
   certirocq_run_main.c, it prints the time taken. */

#include <stdio.h>
#include <string.h>
#include <time.h>
#include "certirocq_gc.h"
#include "voreader_ffi.h"

typedef value reader_body(struct thread_info *);
extern reader_body voreader_body, voreader_fast_body;

static const char *const mode_names[] = { "verified", "fast", NULL };
static reader_body *const bodies[] = { voreader_body, voreader_fast_body };

int main(void) {
  const char *m = voreader_take_mode(mode_names, "voreader");
  int mode = 0;
  while (strcmp(mode_names[mode], m) != 0) mode++;
  clock_t start = clock();
  bodies[mode](make_tinfo());
  double sec = (double) (clock() - start) / CLOCKS_PER_SEC;
  printf("Time taken %f seconds %f milliseconds\n", sec, 1000 * sec);
  return 0;
}
