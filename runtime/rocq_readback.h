/* The readback of the values of the inductive types remapped to constants by
   CertiRocq Extract Inductive To Constants, for CertiRocq Eval.

   A type remapped as [I => [ T [ constructors | eliminator | "f" ] ]] has its values
   read back by the C function

     constr f(value v);

   which builds the Rocq term of the value [v] with the functions below. Readback
   functions are trusted: CertiRocq Eval only checks that the term has the type of the
   value. They run in the process of Rocq, once the program has run: the functions below
   call back the plugin (rocq_readback.c), and are only available there, not in the
   programs compiled to executables.

   A [constr] is a term built by the plugin, kept in a table during one readback: it is
   the index of the term in the table, as an OCaml integer, so that a readback function
   holds no pointer to the OCaml heap and need not register roots. It is valid until the
   readback of the value returns. The functions below fail, by an error of Rocq, on
   invalid arguments. */

#ifndef ROCQ_READBACK_H
#define ROCQ_READBACK_H

#include <stddef.h>
#include <stdint.h>
#include "values.h"

typedef value constr;

/* The global reference (inductive type, constructor or constant) of qualified name
   [name], such as "Corelib.Numbers.BinNums.positive": it must not be universe
   polymorphic */
extern constr rocq_global(const char *name);

/* The constructor [k] of the inductive type [ind], counted from 0 */
extern constr rocq_constructor(constr ind, size_t k);

/* The application of [f] to [a], and to the [n] arguments [args] */
extern constr rocq_app1(constr f, constr a);
extern constr rocq_app(constr f, size_t n, const constr *args);

/* The primitive integer [n] (its 63 bits), the primitive float [d], and the primitive
   string of the [len] bytes [s] */
extern constr rocq_int63(int64_t n);
extern constr rocq_float64(double d);
extern constr rocq_string(const char *s, size_t len);

/* The term of the value [v] of type [ty] (a closed type), read back by CertiRocq Eval:
   for the values of other types that a value holds */
extern constr rocq_readback_value(value v, constr ty);

/* Fails with the message [msg] */
extern void rocq_readback_error(const char *msg) __attribute__((noreturn));

#endif
