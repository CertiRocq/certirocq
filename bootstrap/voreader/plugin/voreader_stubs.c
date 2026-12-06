/* The stubs of the plugin of the reader (voreader_plugin.ml): they run [Quote.quote]
   (Quote.v), compiled to C by CertiRocq (voreader_quote.c).

   The program that it gives stays in the heap of the reader, as a raw program
   (certirocq_raw.h), which the compiled compiler and checker read as it is; the
   errors, and the programs that OCaml code reads, are copied to the OCaml heap.

   The plugin is loaded next to those of the compiled compiler or checker, whose C code
   defines the same symbols (body, call, the runtime): the dune rule compiles this code
   with hidden visibility, so that it only refers to its own definitions. */

#define _GNU_SOURCE /* for dl_iterate_phdr */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include "gc_stack.h"
/* OCaml 5.2 defines Hd_val as a function, not a macro. */
#undef Hd_val
#include <caml/mlvalues.h>
#include <caml/memory.h>
#include <caml/alloc.h>
#include <caml/custom.h>
#include <caml/fail.h>
#include <caml/minor_gc.h>
#include <caml/threads.h>
#include "certirocq_raw.h"
#if defined(__APPLE__)
#include <dlfcn.h>
#include <mach-o/getsect.h>
#elif defined(__linux__)
#include <link.h>
#endif

extern value body(struct thread_info *);
extern value call(struct thread_info *, value, value);

/* The code of the plugin, which holds the compiled reader: erased proofs (boxes)
   point to it */
static uintptr_t code_start, code_end;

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

static void find_code(void) {
  if (code_end != 0) return;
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

/* ** Raw programs */

static void raw_finalize(value v) {
  struct certirocq_raw *r = *((struct certirocq_raw **) Data_custom_val(v));
  free_heap(r->heap);
  free(r);
}

static struct custom_operations raw_ops = {
  CERTIROCQ_RAW_IDENTIFIER,
  raw_finalize,
  custom_compare_default,
  custom_hash_default,
  custom_serialize_default,
  custom_deserialize_default,
  custom_compare_ext_default,
  custom_fixed_length_default
};

/* The size of a heap, which tells the OCaml collector how much the custom block
   holds */
static mlsize_t heap_bytes(struct heap *h) {
  mlsize_t n = 0;
  size_t i;
  for (i = 0; i < MAX_SPACES; i++)
    if (h->spaces[i].start != NULL)
      n += (h->spaces[i].limit - h->spaces[i].start) * sizeof(value);
  return n;
}

static value alloc_raw(struct certirocq_raw *r) {
  value v = caml_alloc_custom_mem(&raw_ops, sizeof(struct certirocq_raw *), heap_bytes(r->heap));
  *((struct certirocq_raw **) Data_custom_val(v)) = r;
  return v;
}

/* ** Copies to the OCaml heap */

/* The copy of [v] in the OCaml heap, which keeps the sharing of the blocks of the heap
   of [r]: while it goes on, a block that has been copied has the tag COPIED (the
   reader does not use it, it is OCaml's Abstract_tag) and its copy in its first field;
   the log keeps their headers and first fields, which [restore] puts back. Erased
   proofs (pointers to code) become unit. The copies are allocated in the major heap,
   without running the collector, which does not move them: they can be kept in C
   variables while the copy goes on. */
#define COPIED Abstract_tag

struct log_entry { value *block; header_t header; value field0; };
struct copy_log { struct log_entry *entries; size_t len, cap; };

static void log_block(struct copy_log *log, value v) {
  if (log->len == log->cap) {
    log->cap = log->cap ? 2 * log->cap : 4096;
    log->entries = realloc(log->entries, log->cap * sizeof(struct log_entry));
    if (log->entries == NULL) { perror("voreader: realloc"); exit(2); }
  }
  log->entries[log->len].block = (value *) v;
  log->entries[log->len].header = ((header_t *) v)[-1];
  log->entries[log->len].field0 = Field(v, 0);
  log->len++;
}

static void restore(struct copy_log *log) {
  size_t i;
  for (i = 0; i < log->len; i++) {
    ((header_t *) log->entries[i].block)[-1] = log->entries[i].header;
    log->entries[i].block[0] = log->entries[i].field0;
  }
  free(log->entries);
  log->entries = NULL;
  log->len = log->cap = 0;
}

static value copy(const struct certirocq_raw *r, struct copy_log *log, value v) {
  mlsize_t size, i;
  tag_t tag;
  value c, *fields;
  int ours;

  if (Is_long(v)) return v;
  if (certirocq_raw_in_code(r, v)) return Val_unit;
  ours = certirocq_raw_in_heap(r, v);
  tag = Tag_val(v);
  if (ours && tag == COPIED) return Field(v, 0);
  size = Wosize_val(v);
  if (size == 0) return Atom(tag);
  if (tag >= No_scan_tag) {
    c = caml_alloc_shr(size, tag);
    memcpy((void *) c, (void *) v, size * sizeof(value));
  } else {
    fields = malloc(size * sizeof(value));
    if (fields == NULL) { perror("voreader: malloc"); exit(2); }
    for (i = 0; i < size; i++) fields[i] = copy(r, log, Field(v, i));
    c = caml_alloc_shr(size, tag);
    for (i = 0; i < size; i++) caml_initialize(&Field(c, i), fields[i]);
    free(fields);
  }
  if (ours) {
    log_block(log, v);
    ((header_t *) v)[-1] = ((header_t) size << 10) | COPIED;
    *((value *) v) = c;
  }
  return c;
}

static value copy_restore(const struct certirocq_raw *r, value v) {
  struct copy_log log = { NULL, 0, 0 };
  value c = copy(r, &log, v);
  restore(&log);
  return c;
}

/* ** Running on a large stack */

/* The reader recurses as deep as the terms go, and so does the copy: as the compiled
   compiler, they run on a thread with a stack of VOREADER_STACK_SIZE megabytes (4GB by
   default) */
#define DEFAULT_STACK_SIZE_MB 4096

struct large_call {
  value (*f)(void *);
  void *arg;
  value res; /* A generational global root */
  int ran;
};

static void *large_thread(void *p) {
  struct large_call *c = p;
  if (!caml_c_thread_register()) return NULL;
  caml_acquire_runtime_system();
  caml_modify_generational_global_root(&c->res, c->f(c->arg));
  c->ran = 1;
  caml_release_runtime_system();
  caml_c_thread_unregister();
  return NULL;
}

static size_t large_stack_size(void) {
  const char *s = getenv("VOREADER_STACK_SIZE");
  size_t mb = s != NULL ? strtoul(s, NULL, 10) : 0;
  return (mb > 0 ? mb : DEFAULT_STACK_SIZE_MB) * 1024 * 1024;
}

/* [f arg], on a large stack: the OCaml values that [arg] points to must not move,
   which the caller ensures by promoting them to the major heap */
static value on_large_stack(value (*f)(void *), void *arg) {
  CAMLparam0();
  CAMLlocal1(res);
  struct large_call c = { f, arg, Val_unit, 0 };
  pthread_attr_t attr;
  pthread_t thread;
  int created;

  caml_register_generational_global_root(&c.res);
  pthread_attr_init(&attr);
  created = pthread_attr_setstacksize(&attr, large_stack_size()) == 0;
  caml_release_runtime_system();
  created = created && pthread_create(&thread, &attr, large_thread, &c) == 0;
  if (created) pthread_join(thread, NULL);
  caml_acquire_runtime_system();
  pthread_attr_destroy(&attr);

  if (c.ran)
    res = c.res;
  else {
    fprintf(stderr, "voreader: could not run on a large stack, using the current one\n");
    res = f(arg);
  }
  caml_remove_generational_global_root(&c.res);
  CAMLreturn(res);
}

/* ** The stubs */

struct quote_args {
  value prims, lp, dp, ref;
  struct certirocq_raw *raw; /* The program, if the reader gives one */
};

/* Runs the reader: on success, [a->raw] is the program, in the heap of the reader,
   which is kept; otherwise the error is copied, and the heap freed */
static value run_quote(void *p) {
  struct quote_args *a = p;
  struct thread_info *tinfo = make_tinfo();
  struct certirocq_raw r;
  value f = body(tinfo), res;
  f = call(tinfo, f, a->prims);
  f = call(tinfo, f, a->lp);
  f = call(tinfo, f, a->dp);
  res = call(tinfo, f, a->ref);
  find_code();
  r.program = Field(res, 0);
  r.heap = tinfo->heap;
  r.code_start = code_start;
  r.code_end = code_end;
  if (Tag_val(res) == 0) {
    a->raw = malloc(sizeof(struct certirocq_raw));
    if (a->raw == NULL) { perror("voreader: malloc"); exit(2); }
    *a->raw = r;
    return Val_unit;
  }
  res = copy_restore(&r, r.program);
  free_heap(tinfo->heap);
  return res;
}

/* external quote : Pipeline_utils.primitives -> (string list * string) list ->
     string list -> reference -> result
   ([Quote.quote]; result: Program of a raw program, or Error of error) */
__attribute__((visibility("default")))
CAMLprim value voreader_quote_stub(value prims, value lp, value dp, value ref) {
  CAMLparam4(prims, lp, dp, ref);
  CAMLlocal2(err, res);
  struct quote_args a;

  /* The reader reads its arguments, which must not move while it runs */
  caml_minor_collection();
  a.prims = prims;
  a.lp = lp;
  a.dp = dp;
  a.ref = ref;
  a.raw = NULL;
  err = on_large_stack(run_quote, &a);
  if (a.raw != NULL) {
    err = alloc_raw(a.raw);
    res = caml_alloc_small(1, 0);
  } else
    res = caml_alloc_small(1, 1);
  Field(res, 0) = err;
  CAMLreturn(res);
}

static value run_copy(void *p) {
  struct certirocq_raw *r = p;
  return copy_restore(r, r->program);
}

/* external to_ml : raw -> Obj.t: the copy of a raw program in the OCaml heap, which
   leaves the raw program as it is */
__attribute__((visibility("default")))
CAMLprim value voreader_raw_to_ml(value raw) {
  CAMLparam1(raw);
  struct certirocq_raw *r = certirocq_raw_val(raw);
  if (r == NULL) caml_invalid_argument("voreader_raw_to_ml: not a raw program");
  CAMLreturn(on_large_stack(run_copy, r));
}
