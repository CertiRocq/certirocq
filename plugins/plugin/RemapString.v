(* MetaRocq's bytestrings (MetaRocq.Utils.bytestring, String.t: lists of bytes) remapped
   to Rocq's primitive strings (PrimString.string), flat arrays of bytes laid out as OCaml
   strings (runtime/prim_string.c): requiring this library makes CertiRocq compile them
   so, with --allow-unverified-remappings, instead of as lists of constructors. The
   bootstrapped compiler and checker of the unverified-remap variant are compiled with it
   (bootstrap/*/remap). It exports RemapBig.v, which remaps the numbers: the C function
   for String.length returns a nat as RemapBig represents it.

   - A bytestring is the primitive string of its bytes: the byte b is the character
     [char_of_byte b] (its number, which is also how CertiRocq represents the constructor
     b of Byte.byte: the unboxed integer of its index).
   - EmptyString becomes the empty string, [String b s] the string [b] followed by [s]
     (it copies [s]), and a [match] on a string its eliminator [bs_elim], which tests
     whether the string is empty and otherwise gives its first byte and the rest (a
     copy): [CertiRocq Extract Inductive To Constants], applied by the erasure pipeline
     when it is given --allow-unverified-remappings, which is not verified. The plugin
     checks that these constants have the types of the constructors and of an
     eliminator of String.t, where PrimString.string stands for String.t.
   - CertiRocq Eval reads the strings back as bytestrings, by the C function
     [bs_readback] (runtime/remap_string_readback.c), which is trusted.
   - The closed strings of the program become string literals ([lits_string],
     ERemapLiteralSpec.v), of the codes of their bytes (RemapStringSpec.v proves that
     [bs_String] and [bs_Empty] build them, [to_pstring_of_list]).
   - The usual operations (comparisons, append, length, concat, and the printing of
     trees of strings) are implemented in C (runtime/prim_bytes.h, runtime/remap_string.h)
     by [CertiRocq Register Remapped], so that they do not take strings apart byte by
     byte, when the strings are remapped (without --allow-unverified-remappings, their
     Rocq definitions are compiled, or PrimBytes's comparisons if it is imported).

   RemapStringSpec.v proves that the constructors and the eliminator below implement
   those of String.t, and that the comparisons, append and length of String.t are those
   of PrimString, through the relation [repr] between a bytestring and the primitive
   string of its bytes, from the axioms of PrimString (PrimStringAxioms), for the strings
   shorter than PrimString.max_length (16 MB). What is trusted:
   - the remapping itself, in the erasure pipeline (MetaRocq's ERemapInductives, whose
     correctness is axiomatized);
   - PrimString's C implementation (prim_string.c), as for any program that uses it;
   - the C functions of runtime/remap_string.h and prim_bytes.h, which must agree with
     the Rocq definitions that they implement (their PrimString counterparts are proven
     in RemapStringSpec.v); they are tested, but not verified;
   - [bs_flat], the identity, which the C code implements by turning a list of bytes into
     a primitive string: the inputs of the compiled code, which come from OCaml, may
     still represent some bytestrings as lists, and every primitive below accepts both;
   - [char_of_byte] and [byte_of_char], implemented in C by the identity: a byte is
     represented by its number, as is a character of a primitive string.

   As for RemapBig.v, the eliminator is polymorphic in the type of its result, which the
   erasure pipeline erases. *)

From CertiRocq.Plugin Require Import Loader PrimInt63 PrimString.
(* Exported: the remappings take effect when the library that makes them is imported *)
From CertiRocq.Plugin Require Export RemapBig.
From Corelib Require Import PrimInt63 PrimString.
From Corelib Require Numbers.Cyclic.Int63.Uint63Axioms.
From Stdlib Require Import ZArith.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require bytestring.
From MetaRocq.Common Require Levels.
From CertiRocq.Compiler Require Import ERemapLiteralSpec.

Local Open Scope uint63_scope.

(* The identity on strings, implemented in C by a function that turns a list of bytes
   into a primitive string (remap_string.h): the constants below apply it to the strings
   that they are given before PrimString's operations *)
Definition bs_flat (s : PrimString.string) : PrimString.string := s.

(* The character of a byte, its number, and the byte of a character (of a string: below
   256, the byte of its 8 low bits); both are the identity on their representations, in
   C. They are defined by the bits of the byte, rather than by its number (Byte.to_N):
   the remapping of the numbers (RemapBig) would otherwise apply to their code, which
   comes before the constants of that remapping in the compiled programs. *)
Definition char_of_byte (b : Byte.byte) : int :=
  let '(b0, (b1, (b2, (b3, (b4, (b5, (b6, b7))))))) := Byte.to_bits b in
  let bit (x : bool) (k : int) := if x then PrimInt63.lsl 1 k else 0 in
  PrimInt63.lor (PrimInt63.lor (PrimInt63.lor (bit b0 0) (bit b1 1))
                               (PrimInt63.lor (bit b2 2) (bit b3 3)))
                (PrimInt63.lor (PrimInt63.lor (bit b4 4) (bit b5 5))
                               (PrimInt63.lor (bit b6 6) (bit b7 7))).
Definition byte_of_char (c : int) : Byte.byte :=
  let bit (k : int) := PrimInt63.eqb (PrimInt63.land (PrimInt63.lsr c k) 1) 1 in
  Byte.of_bits (bit 0, (bit 1, (bit 2, (bit 3, (bit 4, (bit 5, (bit 6, bit 7))))))).

Lemma byte_of_char_of_byte b : byte_of_char (char_of_byte b) = b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma char_of_byte_to_N b : char_of_byte b = Uint63Axioms.of_Z (Z.of_N (Byte.to_N b)).
Proof. destruct b; vm_compute; reflexivity. Qed.

Definition bs_Empty : PrimString.string := PrimString.make 0 0.
Definition bs_String (b : Byte.byte) (s : PrimString.string) : PrimString.string :=
  PrimString.cat (PrimString.make 1 (char_of_byte b)) (bs_flat s).
(* The erasure pipeline inlines the constructors and eliminators, then β-reduces them:
   the eliminator binds the scrutinee and the values that it computes with [let]s, so
   that the inlined code computes them once (see RemapBig.v) *)
Definition bs_elim {P : Type} (s : PrimString.string) (fE : unit -> P)
  (fS : Byte.byte -> PrimString.string -> P) : P :=
  let s := bs_flat s in
  let n := PrimString.length s in
  if PrimInt63.eqb n 0 then fE tt
  else
    let b := byte_of_char (PrimString.get s 0) in
    let t := PrimString.sub s 1 (PrimInt63.sub n 1) in
    fS b t.

(* The literals: the primitive strings of the bytes *)
Definition lits_string : type_literals :=
  {| lit_cstrs := LitStringNil :: LitStringCons :: nil; lit_repr := ReprString |}.

CertiRocq Extract Inductive To Constants [
  MetaRocq.Utils.bytestring.String.t =>
    [ PrimString.string [ bs_Empty bs_String | bs_elim | "bs_readback" | lits_string ] ] ]
  Include [ Library "remap_string_readback.h" ].

CertiRocq Register Remapped [
  bs_flat => "bs_flat" with tinfo,
  char_of_byte => "bs_byte_id",
  byte_of_char => "bs_byte_id",
  (* The comparisons of prim_bytes.h (which PrimBytes.v also registers): they accept
     both representations *)
  MetaRocq.Utils.bytestring.String.compare => "prim_bs_compare",
  MetaRocq.Utils.bytestring.StringOT.compare => "prim_bs_compare",
  MetaRocq.Utils.bytestring.String.eqb => "prim_bs_eqb",
  MetaRocq.Utils.bytestring.String.append => "bs_append" with tinfo,
  MetaRocq.Utils.bytestring.String.length => "bs_length",
  MetaRocq.Utils.bytestring.String.concat => "bs_concat" with tinfo,
  MetaRocq.Utils.bytestring.Tree.to_string => "bs_tree_to_string" with tinfo,
  (* The conversions between primitive strings and bytestrings, which are identities *)
  MetaRocq.Common.Levels.PStringOT.of_string => "bs_flat" with tinfo,
  MetaRocq.Common.Levels.PStringOT.to_string => "bs_flat" with tinfo
] Include [ Library "remap_string.h" ].
