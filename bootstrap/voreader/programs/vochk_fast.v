(* The units of vochk in its fast, unsafe, mode (vochk --mode fast): the same
   as those of vochk.v, compiled with nat, positive, N and Z represented by primitive
   integers (remap_nat.v, remap_int.v). Each unit refers first to the constants that the
   remapping introduces, so that they come first in its environment. The remapping is
   exported: CertiRocq applies the registrations of the libraries that are imported
   where it compiles (not those that are only required).

   The small universe levels of MetaRocq's loop checking, [Small i], are also
   represented by the integer [i] (an unboxed constructor, int-or-ptr), and [Large z] by
   a block. The registration holds in the files that require this one (the units of
   this mode), not in those of the verified mode; CompileIO ignores it. *)

From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
Require Export remap_nat.
Require Import vochk.

CertiRocq Unbox Constructors [ MetaRocq.Common.LoopChecking.IntLevels.Small ].

Definition input := let _ := remap_nat.constants in vochk.input.
Definition checker := let _ := remap_nat.constants in vochk.checker.
