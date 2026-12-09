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
#include <unistd.h>
#include <sys/mman.h>
#include "gc_stack.h"
/* Without it, OCaml 4.14's <caml/compatibility.h> defines alloc as caml_alloc, which
   renames the field alloc of struct thread_info. */
#define CAML_NAME_SPACE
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
  value bypass, prims, lp, dp, ref;
  struct certirocq_raw *raw; /* The program, if the reader gives one */
};

/* ** Keeping only the program */

/* The generation being compacted */
static value *from_start, *from_next;

/* [*p], forwarded to [*next] if it is a block of the generation being compacted: a
   copied block has the header 0 and its copy in its first field, as in gc_stack.c */
static void compact_forward(value **next, value *p) {
  value v = *p, *c;
  header_t hd;
  mlsize_t i, sz;
  if (Is_long(v) || (value *) v < from_start || (value *) v >= from_next) return;
  hd = ((header_t *) v)[-1];
  if (hd == 0) { *p = Field(v, 0); return; }
  sz = Wosize_hd(hd);
  c = *next + 1;
  *next = c + sz;
  ((header_t *) c)[-1] = hd;
  for (i = 0; i < sz; i++) c[i] = Field(v, i);
  ((header_t *) v)[-1] = 0;
  Field(v, 0) = (value) c;
  *p = (value) c;
}

/* Gives the pages of a generation back to the system before it is freed: the
   allocator of macOS keeps the large blocks that are freed, with their pages resident,
   for later allocations (glibc unmaps them). Fresh pages are mapped over those that
   lie inside the block, which leaves the mapping as the allocator made it. */
static void release(value *start, value *end) {
  uintptr_t pg = (uintptr_t) sysconf(_SC_PAGESIZE);
  uintptr_t a = ((uintptr_t) start + pg - 1) & ~(pg - 1), b = (uintptr_t) end & ~(pg - 1);
  if (a < b)
    mmap((void *) a, b - a, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
}

/* The heap of the reader, once it has run, holds its garbage as well as the program:
   its generations only grow, and the older ones keep what the collections that
   happened to promote into them left there. As the heap is kept as long as the
   program, [compact] copies what [*root] reaches to a heap of a single space, sized
   by what the generations use (the end that the copy does not reach is never
   touched), and frees the heap of the run.

   The reader does not mutate its blocks (no remembered set): a block only points to
   blocks of its generation or of older ones. So the generations are copied one at a
   time, the youngest first, and each one is freed once copied, rather than the copy
   coexisting with the whole heap: the copy of a generation forwards the pointers to
   it from the root and from all that has been copied so far (Cheney's scan, which
   also goes through the blocks that it copies); the pointers to older generations are
   left to the copies of those. Blocks outside the heap (the code, for erased proofs;
   the values of OCaml that the reader got) stay where they are. */
static struct heap *compact(struct thread_info *tinfo, value *root) {
  struct heap *h = tinfo->heap, *c;
  value *to, *scan, *next;
  uintnat words = 0;
  int i;
  h->spaces[0].next = tinfo->alloc;
  for (i = 0; i < MAX_SPACES; i++)
    if (h->spaces[i].start != NULL) words += h->spaces[i].next - h->spaces[i].start;
  c = malloc(sizeof(struct heap));
  to = malloc((words + 1) * sizeof(value));
  if (c == NULL || to == NULL) { perror("voreader: malloc"); exit(2); }
  next = to;
  for (i = 0; i < MAX_SPACES; i++) {
    if (h->spaces[i].start == NULL) continue;
    from_start = h->spaces[i].start;
    from_next = h->spaces[i].next;
    compact_forward(&next, root);
    for (scan = to; scan < next; ) {
      header_t hd = *((header_t *) scan);
      mlsize_t j, sz = Wosize_hd(hd);
      if (Tag_hd(hd) < No_scan_tag)
        for (j = 1; j <= sz; j++) compact_forward(&next, scan + j);
      scan += 1 + sz;
    }
    release(h->spaces[i].start, h->spaces[i].rem_limit);
    free(h->spaces[i].start);
    h->spaces[i].start = NULL;
  }
  free(h);
  c->spaces[0].start = to;
  c->spaces[0].next = next;
  c->spaces[0].limit = next;
  c->spaces[0].rem_limit = next;
  for (i = 1; i < MAX_SPACES; i++)
    c->spaces[i].start = c->spaces[i].next = c->spaces[i].limit = c->spaces[i].rem_limit = NULL;
  tinfo->heap = c;
  return c;
}

/* Runs the reader: on success, [a->raw] is the program, in a compacted copy of the
   heap of the reader, which is kept; otherwise the error is copied, and the heap freed */
static value run_quote(void *p) {
  struct quote_args *a = p;
  struct thread_info *tinfo = make_tinfo();
  struct certirocq_raw r;
  value f = body(tinfo), res;
  f = call(tinfo, f, a->bypass);
  f = call(tinfo, f, a->prims);
  f = call(tinfo, f, a->lp);
  f = call(tinfo, f, a->dp);
  res = call(tinfo, f, a->ref);
  find_code();
  if (Tag_val(res) == 0 && getenv("VOREADER_NO_COMPACT") == NULL)
    compact(tinfo, &res);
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

/* external quote : bool -> Pipeline_utils.primitives -> (string list * string) list ->
     string list -> reference -> result
   ([Quote.quote]; result: Program of a raw program, or Error of error) */
__attribute__((visibility("default")))
CAMLprim value voreader_quote_stub(value bypass, value prims, value lp, value dp, value ref) {
  CAMLparam5(bypass, prims, lp, dp, ref);
  CAMLlocal2(err, res);
  struct quote_args a;

  /* The reader reads its arguments, which must not move while it runs */
  caml_minor_collection();
  /* An OCaml bool is a CertiRocq one: false and true are 1 and 3 (mk_bool) */
  a.bypass = bypass;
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
