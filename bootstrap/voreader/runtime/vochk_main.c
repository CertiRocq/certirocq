/* The main program of vochk (see vochk.v): it runs the input unit, which reads and
   translates the libraries of the command line, then the workers of the checker unit,
   in parallel threads, which check the environment: [-j N] runs N workers (1 by
   default).

   The binary holds the units of each mode of vochk, and [--mode M] chooses them:
   - verified (the default): vochk.v, compiled by build_vochk.sh;
   - fast: vochk.v compiled with vochk_fast.v, where nat, positive, N and Z are
     primitive integers and the small universe levels are unboxed.
   build_vochk.sh prefixes the symbols of each unit with its name (vochk_fast_checker_,
   ...), so that the units of the modes can be linked together.

   Each unit and each worker runs with its own heap (thread_info), on a thread with a
   stack of VOCHK_STACK_SIZE megabytes (4096 by default): the reader and the checker
   recurse deeply, more than the main thread's stack allows on some systems (it is
   capped at 64MB on macOS). The workers read the input and the closure of the checker
   in the heaps of the units, which are not collected anymore once they have run: the
   collector of a heap only moves the objects of that heap. As the values that C holds
   are not roots, the input and the closure are computed in different heaps. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>
#include "certirocq_gc.h"
#include "voreader_ffi.h"

typedef value unit_body(struct thread_info *);
extern unit_body vochk_input_body, vochk_checker_body;
extern unit_body vochk_fast_input_body, vochk_fast_checker_body;
extern value call(struct thread_info *, value, value);

static const char *const mode_names[] = { "verified", "fast", NULL };
static unit_body *const input_bodies[] =
  { vochk_input_body, vochk_fast_input_body };
static unit_body *const checker_bodies[] =
  { vochk_checker_body, vochk_fast_checker_body };
static int mode;

#define DEFAULT_STACK_SIZE_MB 4096

static size_t stack_size(void) {
  const char *s = getenv("VOCHK_STACK_SIZE");
  size_t mb = s != NULL ? strtoul(s, NULL, 10) : 0;
  return (mb > 0 ? mb : DEFAULT_STACK_SIZE_MB) * 1024 * 1024;
}

static pthread_t start(void *(*f)(void *), void *arg) {
  pthread_attr_t attr;
  pthread_t t;
  pthread_attr_init(&attr);
  if (pthread_attr_setstacksize(&attr, stack_size()) != 0
      || pthread_create(&t, &attr, f, arg) != 0) {
    fprintf(stderr, "vochk: cannot start a thread\n");
    exit(2);
  }
  pthread_attr_destroy(&attr);
  return t;
}

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec / 1e9;
}

static value input, checker;

static void *run_input(void *arg) {
  (void) arg;
  input = input_bodies[mode](make_tinfo());
  return NULL;
}

struct worker {
  long j, n;
  long res;
};

static void *run_worker(void *arg) {
  struct worker *w = arg;
  struct thread_info *tinfo = make_tinfo();
  value f = call(tinfo, checker, input);
  f = call(tinfo, f, Val_long(w->j));
  w->res = Long_val(call(tinfo, f, Val_long(w->n)));
  return NULL;
}

int main(int argc, char *argv[]) {
  long n = 1;
  for (int i = 1; i + 1 < argc; i++)
    if (strcmp(argv[i], "-j") == 0) n = strtol(argv[i + 1], NULL, 10);
  if (n < 1) n = 1;
  /* After the scan of argv: the arguments that vochk.v reads are those of argv, which
     voreader_take_mode removes [--mode M] from in place */
  const char *m = voreader_take_mode(mode_names, "vochk");
  while (strcmp(mode_names[mode], m) != 0) mode++;

  double t0 = now();
  checker = checker_bodies[mode](make_tinfo());
  pthread_join(start(run_input, NULL), NULL);
  double t1 = now();

  struct worker *ws = calloc(n, sizeof *ws);
  pthread_t *ts = calloc(n, sizeof *ts);
  for (long j = 0; j < n; j++) {
    ws[j].j = j;
    ws[j].n = n;
    ts[j] = start(run_worker, &ws[j]);
  }
  int failed = 0;
  for (long j = 0; j < n; j++) {
    pthread_join(ts[j], NULL);
    failed |= ws[j].res != 0;
  }
  double t2 = now();
  printf(failed ? "vochk: the environment is not well-formed\n"
                : "vochk: the environment is well-formed\n");
  fprintf(stderr, "vochk: read in %.2fs, checked in %.2fs with %ld workers\n",
          t1 - t0, t2 - t1, n);
  return failed;
}
