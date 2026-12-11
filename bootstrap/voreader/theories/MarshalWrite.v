(** * The writer of marshalled values

    The inverse of the parser of Marshal.v: [write h root n] is the marshalling of the
    value [root] of the heap [h], whose objects are numbered from [0] to [n - 1], as
    OCaml's [Marshal] writes it (see runtime/extern.c of OCaml): each object is written
    at its first occurrence, in preorder, and later occurrences are back-references to
    it, relative to the current number; each token has its shortest encoding. The
    output is a list of chunks, as the input of the parser: the strings of the heap are
    written as they are, without copying them.

    The objects of the heap must be numbered in the order of their first occurrence, as
    the parser numbers them: the writer fails otherwise.

    Correctness (MarshalWriteCorrect.v): the writer writes a marshalling of the value
    ([encodes]) whenever there is one, no longer than it; so what the parser reads, the
    writer writes back, and the parser reads it back. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal VoFile.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** Tokens *)

(** The [k] bytes of the [k * 8] low bits of [v], big-endian, before [acc] *)
Fixpoint be_bytes_acc (k : nat) (v : int) (acc : list char63) : list char63 :=
  match k with
  | O => acc
  | S k => be_bytes_acc k (v >> 8) ((v land 255) :: acc)
  end.

Definition be_bytes (k : nat) (v : int) : list char63 := be_bytes_acc k v [].

(** The 8 bytes of a word, big-endian *)
Definition word_bytes (w : word64) : list char63 :=
  be_bytes 4 (of_Z (hi32 w)) ++ be_bytes 4 (of_Z (lo32 w)).

(** An OCaml [int]: [PREFIX_SMALL_INT] from 0 to 63, then [CODE_INT8], [CODE_INT16],
    [CODE_INT32] for the values that fit in 8, 16, 32 bits (signed), [CODE_INT64]. On 64
    bits, the 63 bits of [i] are sign-extended: the first byte has the sign bit too. *)
Definition int_bytes (i : int) : list char63 :=
  if i <? 64 then [64 + i]
  else if (i + 128) <? 256 then [0; i land 255]
  else if (i + 32768) <? 65536 then 1 :: be_bytes 2 i
  else if (i + 2147483648) <? 4294967296 then 2 :: be_bytes 4 i
  else 3 :: ((i >> 56) + (if i <? 4611686018427387904 then 0 else 128)) :: be_bytes 7 i.

(** A back-reference, [CODE_SHARED8], [CODE_SHARED16], [CODE_SHARED32],
    [CODE_SHARED64] *)
Definition shared_bytes (o : int) : list char63 :=
  if o <? 256 then [4; o]
  else if o <? 65536 then 5 :: be_bytes 2 o
  else if o <? 4294967296 then 6 :: be_bytes 4 o
  else 20 :: be_bytes 8 o.

(** The header of a block: [PREFIX_SMALL_BLOCK] for a tag below 16 and a size below 8,
    else the header word, [CODE_BLOCK32] when it fits in 32 bits, [CODE_BLOCK64]. The
    color of the header word (bits 8 and 9) is the one that OCaml 5 writes,
    [NOT_MARKABLE] (3). *)
Definition block_bytes (tag size : int) : list char63 :=
  if andb (tag <? 16) (size <? 8) then [128 + tag + size * 16]
  else if size <? 4194304 then 8 :: be_bytes 4 (size * 1024 + 768 + tag)
  else 19 :: be_bytes 8 (size * 1024 + 768 + tag).

(** The header of a string of length [len]: [PREFIX_SMALL_STRING], [CODE_STRING8],
    [CODE_STRING32], [CODE_STRING64] *)
Definition string_header (len : int) : list char63 :=
  if len <? 32 then [32 + len]
  else if len <? 256 then [9; len]
  else if len <? 4294967296 then 10 :: be_bytes 4 len
  else 21 :: be_bytes 8 len.

(** A double, [CODE_DOUBLE_LITTLE] (OCaml writes the bytes in the order of the machine,
    little-endian on the machines that Rocq runs on) *)
Definition double_bytes (w : word64) : list char63 := 12 :: rev (word_bytes w).

(** An [Int64.t], [CODE_CUSTOM_FIXED] with the identifier "_j" *)
Definition int64_bytes (w : word64) : list char63 := [25; 95; 106; 0] ++ word_bytes w.

(** The encoding of a token *)
Definition token_bytes (t : stoken) : list char63 :=
  match t with
  | TInt i => int_bytes i
  | TShared o => shared_bytes o
  | TBlock tag size => block_bytes tag size
  | TString s => string_header (of_Z (Z.of_nat (List.length s))) ++ s
  | TDouble w => double_bytes w
  | TInt64 w => int64_bytes w
  end.

(** ** Heap graphs *)

(** The output: chunks in reverse order. [emit bs acc] adds the bytes [bs], a few
    ones, as a chunk. *)
Definition emit (bs : list char63) (acc : list string) : list string := of_list bs :: acc.

Definition len_int {A} (l : list A) : int := fold_left (fun n _ => n + 1) l 0.

(** [wdata fuel h n d acc]: writes the data [d] after [acc] (reversed), when the objects
    numbered before [n] have been written; returns the number of the next object and
    the output. The pointers to the objects before [n] are back-references, the pointer
    to [n] is written as the object [n] of [h], with its fields. [fuel] bounds the depth
    of the objects. *)
Fixpoint wdata (fuel : nat) (h : heap) (n : int) (d : data) (acc : list string) :
  option (int * list string) :=
  match d with
  | DInt i => Some (n, emit (int_bytes i) acc)
  | DAtom tag => Some (n, emit (block_bytes tag 0) acc)
  | DPtr p =>
    if p <? n then Some (n, emit (shared_bytes (n - p)) acc)
    else if negb (p =? n) then None
    else
      match fuel with
      | O => None
      | S fuel =>
        match get h n with
        | None => None
        | Some (OString ss) =>
          Some (n + 1, rev_append ss (emit (string_header (chunks_length ss)) acc))
        | Some (ODouble w) => Some (n + 1, emit (double_bytes w) acc)
        | Some (OInt64 w) => Some (n + 1, emit (int64_bytes w) acc)
        | Some (OBlock tag fs) =>
          (fix wfields (n : int) (fs : list data) (acc : list string) :=
             match fs with
             | [] => Some (n, acc)
             | d :: fs =>
               match wdata fuel h n d acc with
               | None => None
               | Some (n, acc) => wfields n fs acc
               end
             end) (n + 1) fs (emit (block_bytes tag (len_int fs)) acc)
        end
      end
  end.

(** The fields of a block, as [wdata] writes them *)
Fixpoint wfields (fuel : nat) (h : heap) (n : int) (fs : list data) (acc : list string) :
  option (int * list string) :=
  match fs with
  | [] => Some (n, acc)
  | d :: fs =>
    match wdata fuel h n d acc with
    | None => None
    | Some (n, acc) => wfields fuel h n fs acc
    end
  end.

(** The object [n], written at its first occurrence *)
Lemma wdata_new fuel h n acc :
  wdata (S fuel) h n (DPtr n) acc =
  match get h n with
  | None => None
  | Some (OString ss) => Some (n + 1, rev_append ss (emit (string_header (chunks_length ss)) acc))
  | Some (ODouble w) => Some (n + 1, emit (double_bytes w) acc)
  | Some (OInt64 w) => Some (n + 1, emit (int64_bytes w) acc)
  | Some (OBlock tag fs) => wfields fuel h (n + 1) fs (emit (block_bytes tag (len_int fs)) acc)
  end.
Proof.
  cbn [wdata].
  assert (L : (n <? n) = false) by (apply not_true_iff_false; rewrite ltb_spec; lia).
  rewrite L, eqb_refl. cbn [negb].
  destruct (get h n) as [[tag fs| | |]|]; try reflexivity.
  generalize (n + 1) (emit (block_bytes tag (len_int fs)) acc). clear.
  induction fs as [|d fs IH]; intros n acc; [reflexivity|].
  cbn [wfields]. destruct (wdata fuel h n d acc) as [[n' acc']|]; auto.
Qed.

(** ** The header *)

(** The sizes of the objects, in words of 32 and 64 bits, with their headers, that OCaml
    allocates when it reads them: the reader of Rocq does not need them, but OCaml's
    [Marshal] does. *)
Definition obj_sizes (o : option hobj) : int * int :=
  match o with
  | None => (0, 0)
  | Some (OBlock _ fs) => let s := len_int fs + 1 in (s, s)
  | Some (OString ss) =>
    let l := chunks_length ss in (1 + (l + 4) / 4, 1 + (l + 8) / 8)
  | Some (ODouble _) => (3, 2)
  | Some (OInt64 _) => (4, 3)
  end.

Definition sizes (h : heap) (n : int) : int * int :=
  fold_int n (fun s i => let (a, b) := obj_sizes (get h i) in (fst s + a, snd s + b)) (0, 0).

(** The header of a marshalled value: the small one when the length of the data and the
    number of objects fit in 32 bits (the sizes are then truncated to 32 bits: they do
    not fit only for heaps of more than 16 GB), the big one otherwise *)
Definition header_bytes (len nobj s32 s64 : int) : list char63 :=
  if andb (len <? 4294967296) (nobj <? 4294967296) then
    be_bytes 4 2224400062 ++ be_bytes 4 len ++ be_bytes 4 nobj ++ be_bytes 4 s32 ++
    be_bytes 4 s64
  else
    be_bytes 4 2224400063 ++ [0; 0; 0; 0] ++ be_bytes 8 len ++ be_bytes 8 nobj ++
    be_bytes 8 s64.

(** The marshalling of the value [root] of the heap [h], whose objects are [0 .. n - 1] *)
Definition write (h : heap) (root : data) (n : int) : option (list string) :=
  match wdata (S (to_nat n)) h 0 root [] with
  | None => None
  | Some (n', acc) =>
    if negb (n' =? n) then None
    else
      let body := rev' acc in   (* linear, unlike [rev] *)
      let (s32, s64) := sizes h n in
      Some (of_list (header_bytes (chunks_length body) n s32 s64) :: body)
  end.
