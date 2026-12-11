/* The readback of the values of num (remap.v): the term Succ (... (Succ Zero)) of the
   primitive integer n that represents it */
#include "num_readback.h"

constr num_readback(value v) {
  constr num = rocq_global("num");
  constr succ = rocq_constructor(num, 1);
  constr t = rocq_constructor(num, 0);
  for (intnat n = Long_val(v); n > 0; n--) t = rocq_app1(succ, t);
  return t;
}
