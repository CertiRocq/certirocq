/* The functions of rocq_readback.h, which call back the plugin (Certirocq_remap, in
   plugins/common): it registers the callbacks below for the readback of each value.
   This file is compiled with OCaml's headers, not with values.h: a [constr] is an OCaml
   integer, and the values that the readback functions are given are passed to OCaml as
   they are, as CertiRocq Eval does with the value of the program. */

/* Only the caml_ names: without it, OCaml 4's compatibility.h defines callback, alloc,
   ... as macros */
#define CAML_NAME_SPACE
#include <stdlib.h>
#include <stdint.h>
#include <caml/mlvalues.h>
#include <caml/memory.h>
#include <caml/alloc.h>
#include <caml/callback.h>
#include <caml/fail.h>

typedef value constr;

static const value *named_callback(const value **cache, const char *name) {
  if (*cache == NULL) {
    *cache = caml_named_value(name);
    if (*cache == NULL) caml_failwith("CertiRocq readback: the plugin is not loaded");
  }
  return *cache;
}

#define CALLBACK(name) \
  static const value *cache = NULL; \
  const value *f = named_callback(&cache, name)

constr rocq_global(const char *name) {
  CAMLparam0();
  CAMLlocal1(s);
  CALLBACK("certirocq_readback_global");
  s = caml_copy_string(name);
  CAMLreturnT(constr, caml_callback(*f, s));
}

constr rocq_constructor(constr ind, size_t k) {
  CALLBACK("certirocq_readback_constructor");
  return caml_callback2(*f, ind, Val_long(k));
}

constr rocq_app1(constr g, constr a) {
  CALLBACK("certirocq_readback_app");
  return caml_callback2(*f, g, a);
}

constr rocq_app(constr g, size_t n, const constr *args) {
  /* The plugin flattens the nested applications */
  for (size_t i = 0; i < n; i++) g = rocq_app1(g, args[i]);
  return g;
}

constr rocq_int63(int64_t n) {
  CALLBACK("certirocq_readback_int63");
  /* The 63 bits of [n], as OCaml's integers hold them */
  return caml_callback(*f, Val_long((intnat) n));
}

constr rocq_float64(double d) {
  CAMLparam0();
  CAMLlocal1(v);
  CALLBACK("certirocq_readback_float64");
  v = caml_copy_double(d);
  CAMLreturnT(constr, caml_callback(*f, v));
}

constr rocq_string(const char *s, size_t len) {
  CAMLparam0();
  CAMLlocal1(v);
  CALLBACK("certirocq_readback_string");
  v = caml_alloc_initialized_string(len, s);
  CAMLreturnT(constr, caml_callback(*f, v));
}

constr rocq_readback_value(value v, constr ty) {
  CALLBACK("certirocq_readback_value");
  return caml_callback2(*f, v, ty);
}

void rocq_readback_error(const char *msg) {
  CALLBACK("certirocq_readback_error");
  caml_callback(*f, caml_copy_string(msg));
  /* The callback raises an exception */
  abort();
}
