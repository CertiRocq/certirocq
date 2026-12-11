/* The primitives of the .vo reader (see voreader.v).

   The values they return (lists of primitive strings) are allocated with malloc,
   outside the heap of the garbage collector, which leaves them in place: they are
   never freed, and never moved, so that they are not invalidated by the collections
   that later allocations trigger. */

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "voreader_ffi.h"
#include "prim_string.h"

/* The size of the chunks of a file: below the maximal length of primitive strings,
   and small enough that a copy of a chunk fits in the nursery of the garbage collector
   (2^16 words) */
#define CHUNK_SIZE (1 << 18)

/* The empty list, and a cons cell (tag 0, two fields) */
#define Nil Val_long(0)

static value cons(value hd, value tl) {
  value *p = malloc(3 * sizeof(value));
  if (p == NULL) { perror("voreader: malloc"); exit(2); }
  p[0] = (2 << 10) | 0;
  p[1] = hd;
  p[2] = tl;
  return (value) (p + 1);
}

/* A primitive string of the [len] bytes at [data], with the layout of OCaml strings */
static value mk_string(const char *data, size_t len) {
  size_t words = len / 8 + 1;
  value *p = malloc((words + 1) * sizeof(value));
  if (p == NULL) { perror("voreader: malloc"); exit(2); }
  p[0] = String_tag | (words << 10);
  char *s = (char *) (p + 1);
  memcpy(s, data, len);
  size_t j = len;
  for (; (j + 1) / 8 < words; j++) s[j] = 0;
  s[j] = (char) (j - len);
  return (value) (p + 1);
}

static char *c_string(value s) {
  size_t len = prim_strlen(s);
  char *r = malloc(len + 1);
  if (r == NULL) { perror("voreader: malloc"); exit(2); }
  memcpy(r, (char *) s, len);
  r[len] = 0;
  return r;
}

value voreader_read_file(struct thread_info *tinfo, value path) {
  (void) tinfo;
  char *name = c_string(path);
  FILE *f = fopen(name, "rb");
  free(name);
  if (f == NULL) return Nil;
  char *buf = malloc(CHUNK_SIZE);
  if (buf == NULL) { perror("voreader: malloc"); exit(2); }
  /* The chunks, in reverse order, then reversed */
  value rev = Nil;
  size_t n;
  while ((n = fread(buf, 1, CHUNK_SIZE, f)) > 0)
    rev = cons(mk_string(buf, n), rev);
  free(buf);
  fclose(f);
  value l = Nil;
  while (rev != Nil) {
    value *cell = (value *) rev;
    l = cons(cell[0], l);
    rev = cell[1];
  }
  return l;
}

/* The list of the message of [errno] */
static value error_list(void) {
  const char *msg = strerror(errno);
  return cons(mk_string(msg, strlen(msg)), Nil);
}

value voreader_write_file(value path, value chunks) {
  char *name = c_string(path);
  FILE *f = fopen(name, "wb");
  if (f == NULL) { value e = error_list(); free(name); return e; }
  for (value l = chunks; l != Nil; l = ((value *) l)[1]) {
    value s = ((value *) l)[0];
    size_t len = prim_strlen(s);
    if (fwrite((char *) s, 1, len, f) != len) {
      value e = error_list();
      fclose(f); free(name);
      return e;
    }
  }
  if (fclose(f) != 0) { value e = error_list(); free(name); return e; }
  free(name);
  return Nil;
}

static int saved_argc = 0;
static char **saved_argv = NULL;

/* The arguments of main, which the runtime does not keep: initializers receive them,
   on Linux (glibc) and macOS */
__attribute__((constructor))
static void voreader_save_args(int argc, char **argv, char **envp) {
  (void) envp;
  saved_argc = argc;
  saved_argv = argv;
}

const char *voreader_take_mode(const char *const *modes, const char *prog) {
  const char *mode = modes[0];
  int j = 0;
  for (int i = 0; i < saved_argc; i++)
    if (i > 0 && strcmp(saved_argv[i], "--mode") == 0 && i + 1 < saved_argc)
      mode = saved_argv[++i];
    else
      saved_argv[j++] = saved_argv[i];
  saved_argc = j;
  for (int k = 0; modes[k] != NULL; k++)
    if (strcmp(mode, modes[k]) == 0) return mode;
  fprintf(stderr, "%s: unknown mode %s, expected one of:", prog, mode);
  for (int k = 0; modes[k] != NULL; k++) fprintf(stderr, " %s", modes[k]);
  fprintf(stderr, "\n");
  exit(2);
}

value voreader_argv(struct thread_info *tinfo, value unit) {
  (void) tinfo; (void) unit;
  value l = Nil;
  for (int i = saved_argc - 1; i >= 0; i--)
    l = cons(mk_string(saved_argv[i], strlen(saved_argv[i])), l);
  return l;
}

value voreader_print(value s) {
  fwrite((char *) s, 1, prim_strlen(s), stdout);
  fputc('\n', stdout);
  fflush(stdout);
  return Val_long(0);
}
