(* certirocqchk on .vo files: [vochk [-j N] [--mode M] [--assume] [FLAGS] A.vo ... Z.vo] reads the libraries
   of the files, in this order (dependencies first), translates them to a MetaRocq global
   environment (Library.v of MetaRocq/vo-checker), and checks it with MetaRocq's safe checker,
   as certirocqchk (bootstrap/certirocqchk) does on the programs quoted by MetaRocq.

   With --assume, only the declarations of the last library are checked: those of the
   others (its dependencies) are assumed to be well-formed, as they are when they have
   been checked already (as rocqchk's -norec).

   The FLAGS set the checker's flags (config.checker_flags), whose default are Rocq's
   (config.default_checker_flags):
   - --eta: the eta rules for functions and primitive records ([with_eta], as MetaRocq
     UnsafeCheck). They are not verified, but Rocq's libraries need them
     (Corelib.Init.Logic.ex_rect already);
   - --no-check-univs: the universe constraints are not checked ([check_univs]);
   - --no-prop-sub-type: Prop is not a subtype of Type ([prop_sub_type]);
   - --indices-matter: the sorts of the indices count in those of the inductive types
     ([indices_matter]).

   The reading of the options and of the libraries, and the check, are those of vochk
   in MetaRocq/vo-checker (Check.v), extracted to OCaml there: here they are compiled by
   CertiRocq, with the primitives of voreader.v. The program is made of two units,
   compiled separately to C (by the certirocq command, see build_vochk.sh) and linked
   with vochk_main.c, which runs them:
   - [input] reads and translates the libraries of the command line;
   - [checker input j n] checks the environment of [input], as the worker [j] of [n]:
     the workers run in parallel, each checking one declaration out of [n].
   The checker does not depend on the reader: it is compiled once.

   --mode M chooses the units, among those of each mode that build_vochk.sh links
   together (see vochk_main.c): verified (the default, these) and fast (vochk_fast.v),
   which represents nat and the binary numbers by primitive integers and unboxes the
   small universe levels, which is not verified. *)

From Stdlib Require Import List PrimString Uint63.
From MetaRocq.Common Require config.
From MetaRocq.VoChecker Require Check.
Require voreader.

(** The environment of the libraries of the command line, in PCUIC (as the checker
    checks it), the number of its most recent declarations to check, and the flags of
    the checker *)
Definition input : option (Check.pcuic_env * int * config.checker_flags) :=
  let '(lines, inp) := Check.input voreader.read_file (tl (voreader.argv tt)) in
  match voreader.print_lines lines with tt => inp end.

(** The worker [j] of [n]: 0 if the declarations it checks are well-formed, 1
    otherwise (or if there is no input) *)
Definition checker (inp : option (Check.pcuic_env * int * config.checker_flags)) (j n : int) : int :=
  match inp with
  | None => 1
  | Some _ =>
    match Check.check inp j n with
    | None => 0
    | Some msg => match voreader.print msg with tt => 1 end
    end
  end.
