/* The readback of the numbers of remap_big.h, for CertiRocq Eval (RemapBig.v): the terms
   of nat, positive, N and Z of the integers that represent them (rocq_readback.h) */

#ifndef REMAP_BIG_READBACK_H
#define REMAP_BIG_READBACK_H

#include "rocq_readback.h"

extern constr rb_readback_nat(value v);
extern constr rb_readback_positive(value v);
extern constr rb_readback_N(value v);
extern constr rb_readback_Z(value v);

#endif
