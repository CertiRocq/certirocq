(* The .vo reader, as a program: it prints the lines of the report of its arguments
   (Reports.v of MetaRocq/vo-checker), [voreader FILE.vo [-h | -v]], [voreader -t FILE.vo ...],
   [voreader -d FILE.vo] or [voreader -w FILE.vo [-o OUT]], to compare with Rocq (see run.sh of MetaRocq/vo-checker,
   with VOREADER=build/voreader).

   The C primitives are in voreader_ffi.{h,c}, next to this file. *)

From Stdlib Require Import List PrimString.
From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
From MetaRocq.VoChecker Require Libraries Reports.

(* Well-founded recursions (Fix) are loops once Fix and Fix_F are inlined: the functional
   is then known, and its recursive calls are direct ones (Translate.string_hash) *)
CertiRocq Extract Inline [ Corelib.Init.Wf.Fix, Corelib.Init.Wf.Fix_F ].

Axiom read_file : PrimString.string -> list PrimString.string.
Axiom write_file : PrimString.string -> list PrimString.string -> list PrimString.string.
Axiom argv : unit -> list PrimString.string.
Axiom print : PrimString.string -> unit.

CertiRocq Register [
  read_file => "voreader_read_file" with tinfo,
  write_file => "voreader_write_file",
  argv => "voreader_argv" with tinfo,
  print => "voreader_print" ]
Include [ Absolute "runtime/voreader_ffi.h" ].

(* The library and the table of opaque proofs of a .vo file *)
Definition read_library := Reports.read_library read_file.

Fixpoint print_lines (l : list string) : unit :=
  match l with nil => tt | cons s l => match print s with tt => print_lines l end end.

Definition main : unit := print_lines (Reports.run read_file write_file (tl (argv tt))).
