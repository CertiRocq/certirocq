#define _GNU_SOURCE /* for dl_iterate_phdr */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "gc_stack.h"
/* OCaml 5.2 defines Hd_val as a function, not a macro. */
#undef Hd_val
#include <caml/mlvalues.h>
#include <caml/memory.h>
#include <caml/alloc.h>
#include <caml/minor_gc.h>
#include <time.h>
#include <caml/callback.h>
#include <caml/threads.h>
#include <pthread.h>
#include "certirocq_raw.h"
#if defined(__APPLE__)
#include <dlfcn.h>
#include <mach-o/getsect.h>
#elif defined(__linux__)
#include <link.h>
#endif

extern value body(struct thread_info *);

extern value call(struct thread_info *, value, value);

/* Besides blocks of the CertiRocq heap, the result of the compiler can point to OCaml values of
   the input, which are kept as they are, and to code: MetaRocq implements erased proofs (boxes)
   as closures. The OCaml side never inspects erased proofs, so pointers to code become unit.
   When the program is a raw one (certirocq_raw.h), the result can also point to its blocks,
   which are copied too, and to the code of the plugin that made it. */
static struct heap *certirocq_heap;
static const struct certirocq_raw *raw_input;
static uintptr_t code_start, code_end;

static int in_certirocq_heap(value v) {
  size_t i;
  for (i = 0; i < MAX_SPACES; i++) {
    struct space *s = &certirocq_heap->spaces[i];
    if (s->start != NULL && (value *) v >= s->start && (value *) v < s->rem_limit)
      return 1;
  }
  return 0;
}

#if defined(__linux__)
static int find_code_segment(struct dl_phdr_info *info, size_t size, void *f) {
  int i;
  for (i = 0; i < info->dlpi_phnum; i++) {
    const ElfW(Phdr) *ph = &info->dlpi_phdr[i];
    uintptr_t start = info->dlpi_addr + ph->p_vaddr;
    if (ph->p_type == PT_LOAD && (ph->p_flags & PF_X) &&
        start <= (uintptr_t) f && (uintptr_t) f < start + ph->p_memsz) {
      code_start = start;
      code_end = start + ph->p_memsz;
      return 1;
    }
  }
  return 0;
}
#endif

/* Finds the code segment of the compiled compiler. */
static void find_code(void) {
#if defined(__APPLE__)
  Dl_info info;
  unsigned long size;
  if (dladdr((void *) body, &info)) {
    code_start = (uintptr_t) getsegmentdata((const struct mach_header_64 *) info.dli_fbase, "__TEXT", &size);
    code_end = code_start + size;
  }
#elif defined(__linux__)
  dl_iterate_phdr(find_code_segment, (void *) body);
#endif
}

value copy_value(value v) {
  CAMLparam0();
  CAMLlocal1 (result);

  if (Is_long(v)) {
    // printf ("Copying immediate int of value %i\n", Long_val(v));
    result = v;
  }
  else if (!in_certirocq_heap(v) && !certirocq_raw_in_heap(raw_input, v)) {
    result = (((uintptr_t) v >= code_start && (uintptr_t) v < code_end)
              || certirocq_raw_in_code(raw_input, v)) ? Val_unit : v;
  }
  else {
    mlsize_t size = Wosize_val(v);
    unsigned char tag = Tag_val(v);
    
    // printf ("Copying object of tag %i and size %i \n", tag, size);
    
    result = caml_alloc(size, tag);
    if (tag >= No_scan_tag)
      /* Its words are not values: the big numbers of the unverified-remap variant
         (runtime/remap_big.h), strings */
      memcpy((value *) result, (value *) v, size * sizeof(value));
    else {
      int i;
      for (i = 0; i < size; i++) {
        // printf ("Copying field %i of block of tag %i\n", i, tag);
        Store_field(result, i, copy_value (Field(v, i)));
      }
    }
  }
  
  CAMLreturn (result);
}

/* The compiled compiler recurses deeply, more than the main thread's stack allows on
   systems where it cannot be raised enough (it is capped at 64MB on macOS). We run it on
   a thread with a stack of CERTIROCQC_STACK_SIZE megabytes instead (4GB by default). */
#define DEFAULT_STACK_SIZE_MB 4096

/* The compiled compiler is a pair of functions (certirocqc in compiler/CertiRocqC.v): the
   pipeline to C, and the pipeline to WebAssembly */
enum pipeline { PIPELINE_C = 0, PIPELINE_WASM = 1 };

struct pipeline_call {
  value opts, prog, res;
  enum pipeline which;
  int ran;
};

static value run_pipeline(value opts, value prog, enum pipeline which);

static void *pipeline_thread(void *arg) {
  struct pipeline_call *c = arg;
  if (!caml_c_thread_register()) return NULL;
  caml_acquire_runtime_system();
  caml_modify_generational_global_root(&c->res, run_pipeline(c->opts, c->prog, c->which));
  c->ran = 1;
  caml_release_runtime_system();
  caml_c_thread_unregister();
  return NULL;
}

static size_t pipeline_stack_size(void) {
  const char *s = getenv("CERTIROCQC_STACK_SIZE");
  size_t mb = s != NULL ? strtoul(s, NULL, 10) : 0;
  return (mb > 0 ? mb : DEFAULT_STACK_SIZE_MB) * 1024 * 1024;
}

static value pipeline_wrapper(value opts, value prog, enum pipeline which) {
  CAMLparam2 (opts, prog);
  CAMLlocal1 (res);
  struct pipeline_call c;
  struct certirocq_raw *raw = certirocq_raw_val(prog);
  pthread_attr_t attr;
  pthread_t thread;
  int created;

  // The result can point to the input, which must not move while the result is copied
  caml_minor_collection();

  // Only now that they have been promoted can the arguments be read without the roots
  // A raw program is passed as it is: it is not an OCaml value, so it is never a root
  c.opts = opts;
  c.prog = raw != NULL ? raw->program : prog;
  raw_input = raw;
  c.res = Val_unit;
  c.which = which;
  c.ran = 0;

  caml_register_generational_global_root(&c.res);
  pthread_attr_init(&attr);
  created = pthread_attr_setstacksize(&attr, pipeline_stack_size()) == 0;
  caml_release_runtime_system();
  created = created && pthread_create(&thread, &attr, pipeline_thread, &c) == 0;
  if (created) pthread_join(thread, NULL);
  caml_acquire_runtime_system();
  pthread_attr_destroy(&attr);

  if (c.ran)
    res = c.res;
  else {
    printf("could not run the compiler on a large stack, using the current one\n");
    res = run_pipeline(opts, c.prog, which);
  }
  caml_remove_generational_global_root(&c.res);
  raw_input = NULL;

  CAMLreturn(res);
}

// external certirocq_pipeline : coq_Options -> Ast0.Env.program -> coq_Cprogram error * Bytestring.String.t
CAMLprim value certirocq_pipeline_wrapper(value opts, value prog) {
  return pipeline_wrapper(opts, prog, PIPELINE_C);
}

// external certirocq_wasm_pipeline : coq_Options -> Ast0.Env.program -> Bytestring.String.t error * Bytestring.String.t
CAMLprim value certirocq_wasm_pipeline_wrapper(value opts, value prog) {
  return pipeline_wrapper(opts, prog, PIPELINE_WASM);
}

// [prog] is not a root: it can be a raw program, and the caller keeps it alive
static value run_pipeline(value opts, value prog, enum pipeline which) {
  CAMLparam1 (opts);
  CAMLlocal1 (res);
  value closure;
  value restemp;
  struct thread_info* tinfo;
  clock_t start, end;
  double msec, sec;
  start = clock();

  // Run Coq program
  tinfo = make_tinfo();
  // printf("about to call compiler\n");
  // The pair of the two pipelines, of which [which] runs
  closure = Field(body(tinfo), which);
  closure = call(tinfo, closure, opts);
  closure = call(tinfo, closure, prog);
  // Placeholders for the two proofs that certirocqc takes: erasure removed their uses
  closure = call(tinfo, closure, Val_unit);
  restemp = call(tinfo, closure, Val_unit);
  // printf("compiler returned a value\n");
  end = clock();

  sec = (double)(end - start)/CLOCKS_PER_SEC;
  msec = 1000*sec;
  printf("Time taken %f seconds %f milliseconds\n", sec, msec);

  // printf("Copying value to OCaml heap\n");
  certirocq_heap = tinfo->heap;
  find_code();
  res = copy_value(restemp);
  free_heap(tinfo->heap);
  // printf("Value copied to OCaml heap\n");
  
  CAMLreturn(res);
}
