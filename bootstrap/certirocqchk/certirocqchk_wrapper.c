#include <stdio.h>
#include <stdlib.h>
#include "values.h"
#include "gc.h"
/* OCaml 5.2 defines Hd_val as a function, not a macro. */
#undef Hd_val
#include <caml/memory.h>
#include <caml/minor_gc.h>
#include <time.h>
#include <caml/callback.h>
#include <caml/threads.h>
#include <pthread.h>
#include "certirocq_raw.h"

extern value body(struct thread_info *);

extern value call(struct thread_info *, value, value);

/* Messages live in CertiRocq's heap. OCaml 4's Obj.tag reports an
   out-of-heap pointer rather than the tag of such a block. */
CAMLprim value certirocqchk_is_flat_string(value s) {
  return Val_bool(Is_block(s) && Tag_val(s) == String_tag);
}

/* The compiled checker recurses deeply, more than the main thread's stack allows on
   systems where it cannot be raised enough (it is capped at 64MB on macOS). We run it on
   a thread with a stack of CERTIROCQCHK_STACK_SIZE megabytes instead (4GB by default). */
#define DEFAULT_STACK_SIZE_MB 4096

struct checker_call {
  value flags, env_only, scope, prog, res; /* The result and [env_only] are booleans,
                                              which need no root, and so are [flags] and
                                              [scope] while the stub that holds them as
                                              parameters runs */
  int ran;
};

static value run_checker(value flags, value env_only, value scope, value prog);

static void *checker_thread(void *arg) {
  struct checker_call *c = arg;
  if (!caml_c_thread_register()) return NULL;
  caml_acquire_runtime_system();
  c->res = run_checker(c->flags, c->env_only, c->scope, c->prog);
  c->ran = 1;
  caml_release_runtime_system();
  caml_c_thread_unregister();
  return NULL;
}

static size_t checker_stack_size(void) {
  const char *s = getenv("CERTIROCQCHK_STACK_SIZE");
  size_t mb = s != NULL ? strtoul(s, NULL, 10) : 0;
  return (mb > 0 ? mb : DEFAULT_STACK_SIZE_MB) * 1024 * 1024;
}

// external certirocqchk_wrapper :
//   Config0.checker_flags -> bool -> Obj.t -> Ast0.Env.program -> bool = "certirocqchk_wrapper"
// [flags]: MetaRocq's config.checker_flags, a record of booleans, which the unverified
// pipeline represents as OCaml does, as [env_only]: whether only the environment of the
// program is checked, and [scope], MetaRocq's [option dirpath]: the library whose
// declarations are checked, or all of them.
CAMLprim value certirocqchk_wrapper(value flags, value env_only, value scope, value prog) {
  CAMLparam4 (flags, env_only, scope, prog);
  struct checker_call c;
  struct certirocq_raw *raw = certirocq_raw_val(prog);
  pthread_attr_t attr;
  pthread_t thread;
  int created;

  // The checker reads the input, which must not move while it runs
  caml_minor_collection();

  // Only now that it has been promoted can the argument be read without the root
  // A raw program is passed as it is: it is not an OCaml value, so it is never a root
  c.flags = flags;
  c.env_only = env_only;
  c.scope = scope;
  c.prog = raw != NULL ? raw->program : prog;
  c.res = Val_false;
  c.ran = 0;

  pthread_attr_init(&attr);
  created = pthread_attr_setstacksize(&attr, checker_stack_size()) == 0;
  caml_release_runtime_system();
  created = created && pthread_create(&thread, &attr, checker_thread, &c) == 0;
  if (created) pthread_join(thread, NULL);
  caml_acquire_runtime_system();
  pthread_attr_destroy(&attr);

  if (!c.ran) {
    printf("could not run the checker on a large stack, using the current one\n"); fflush(stdout);
    c.res = run_checker(flags, env_only, scope, c.prog);
  }

  CAMLreturn(c.res);
}

// [prog] is not a root: it can be a raw program, and the caller keeps it alive
static value run_checker(value flags, value env_only, value scope, value prog) {
  CAMLparam2 (flags, scope);
  CAMLlocal1 (res);
  value closure;
  struct thread_info* tinfo;
  clock_t start, end;
  double msec, sec;
  start = clock();

  // Run Coq program
  tinfo = make_tinfo();
  printf("about to call checker\n"); fflush(stdout);
  closure = body(tinfo);
  closure = call(tinfo, closure, flags);
  closure = call(tinfo, closure, env_only);
  closure = call(tinfo, closure, scope);
  res = call(tinfo, closure, prog);
  printf("checker returned a value\n"); fflush(stdout);
  end = clock();

  sec = (double)(end - start)/CLOCKS_PER_SEC;
  msec = 1000*sec;
  printf("Time taken %f seconds %f milliseconds\n", sec, msec); fflush(stdout);

  CAMLreturn(res);
}
