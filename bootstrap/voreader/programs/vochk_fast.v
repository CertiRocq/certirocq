(* The registrations of the fast, unsafe, mode of vochk (vochk --mode fast), whose
   units are those of vochk.v compiled where this library is imported (see
   build_vochk.sh), with nat, positive, N and Z represented by primitive integers
   (remap_nat.v, remap_int.v, which it exports).

   The small universe levels of MetaRocq's loop checking, [Small i], are also
   represented by the integer [i] (an unboxed constructor, int-or-ptr), and [Large z] by
   a block. The registration holds where this library is imported, not in the verified
   mode; CompileIO ignores it. *)

From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
From MetaRocq.Common.LoopChecking Require IntLevels.
Require Export remap_nat.

CertiRocq Unbox Constructors [ MetaRocq.Common.LoopChecking.IntLevels.Small ].
