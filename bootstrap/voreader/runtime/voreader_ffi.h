#ifndef VOREADER_FFI_H
#define VOREADER_FFI_H

#include "values.h"
#include "gc_stack.h"

/* The primitives of the .vo reader (see voreader.v) */

/* [read_file path]: the contents of the file, as a list of primitive strings (the
   empty list if it cannot be read) */
extern value voreader_read_file(struct thread_info *tinfo, value path);

/* [argv tt]: the arguments of the program, as a list of primitive strings */
extern value voreader_argv(struct thread_info *tinfo, value unit);

/* For the main programs that compile several modes of a program into one binary
   (voreader_main.c, vochk_main.c): removes [--mode M] from the arguments that
   [voreader_argv] returns, and returns M, which must be one of the NULL-terminated
   array [modes] (the first one if there is no [--mode]); otherwise prints an error
   and exits with code 2. */
extern const char *voreader_take_mode(const char *const *modes, const char *prog);

/* [write_file path chunks]: writes the primitive strings [chunks], one after the other,
   to the file [path], which it creates or truncates: the empty list if it succeeds,
   otherwise the list of the message of the error */
extern value voreader_write_file(value path, value chunks);

/* [print s]: prints the primitive string [s] and a newline on the standard output */
extern value voreader_print(value s);

#endif
