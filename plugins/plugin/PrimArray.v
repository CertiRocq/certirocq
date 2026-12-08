(** Primitive arrays, implemented by runtime/prim_array.c: persistent arrays, as in Rocq's kernel.

    Array literals [[| v_0; ...; v_{n-1} | d |]] need no primitive: the code
    generated for them builds the block [d; v_0; ...; v_{n-1}], as the
    constructor [array_ctor_tag] (see theories/LambdaANF/term.v). They are
    only accepted when primitives are registered, which requiring this file
    does. Each operation takes the erased type of the elements first. *)

From CertiRocq.Plugin Require Import Loader PrimInt63.
From Corelib Require Import PrimInt63 PrimArray.

CertiRocq Register [
  Corelib.Array.PrimArray.array => "erased",
  Corelib.Array.PrimArray.make => "prim_array_make" with tinfo,
  Corelib.Array.PrimArray.get => "prim_array_get" with tinfo,
  Corelib.Array.PrimArray.default => "prim_array_default" with tinfo,
  Corelib.Array.PrimArray.set => "prim_array_set" with tinfo,
  Corelib.Array.PrimArray.length => "prim_array_length" with tinfo,
  Corelib.Array.PrimArray.copy => "prim_array_copy" with tinfo,
  Corelib.Array.PrimArray.max_length => "prim_array_max_length"
]
Include [ Library "prim_array.h" ].
