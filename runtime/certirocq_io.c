/* Out-of-line certirocq_is_ptr, an external function of the CompileIO executables. */

#include "values.h"

_Bool certirocq_is_ptr(value x)
/* Tells whether x is a pointer.  If it is not, it is an integer. */
{
  return (((intnat) x) & 1) == 0;
}
