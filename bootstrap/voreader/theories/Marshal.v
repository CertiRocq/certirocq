(** * The marshalling format of OCaml

    The values of a .vo file are marshalled by OCaml's [Marshal] (see
    runtime/caml/intext.h and runtime/intern.c of OCaml, and checker/analyze.ml of
    Rocq). A marshalled value is a header followed by a preorder serialization of the
    graph of its blocks: each block is numbered in the order of its first occurrence, and
    later occurrences are back-references to it, relative to the current number.

    This file gives:
    - the specification of the format: the encoding of the tokens ([token_enc]) and of
      heap graphs ([enc_data], [encodes]);
    - the parser ([parse]): a loop over the tokens with an explicit stack of the blocks
      being filled (as [Analyze.parse]), so that deep values do not need deep recursion.

    Only what OCaml writes for the values of a .vo file on a 64-bit machine is accepted:
    no code pointers, nor float arrays, nor custom blocks other than [Int64.t]. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Run IntMap Cursor.
Import ListNotations.

(** ** 64-bit words *)

(** A 64-bit word (the bits of a double, or an [Int64.t]), by its halves of 32 bits:
    a single number would not fit in the integers of the fast readers, below 2^62. *)
Record word64 := W64 { hi32 : Z; lo32 : Z }.

(** The word of 8 bytes, big-endian *)
Definition word64_of_bytes (bs : list char63) : word64 :=
  let be bs := fold_left (fun acc b => (acc * 256 + to_Z b)%Z) bs 0%Z in
  W64 (be (firstn 4 bs)) (be (skipn 4 bs)).

(** ** Heap graphs *)

(** A field of a block, or the root: an immediate integer, a pointer to the [p]-th
    object of the heap, or a block of size 0 (an atom, never shared). *)
Inductive data : Type :=
| DInt (i : int)
| DPtr (p : int)
| DAtom (tag : int).

(** The objects of the heap, whose strings are of type [S]: lists of bytes in the
    specification ([obj]), lists of chunks in the parser ([hobj]), which does not
    concatenate them: strings may be longer than primitive strings, and than what
    CertiRocq's runtime can allocate at once. *)
Inductive obj_ (S : Type) : Type :=
| OBlock (tag : int) (fields : list data)
| OString (s : S)
| ODouble (bits : word64)   (** the bits of an IEEE 754 double *)
| OInt64 (v : word64).      (** a boxed [Int64.t] *)
Arguments OBlock {S}. Arguments OString {S}. Arguments ODouble {S}. Arguments OInt64 {S}.

Definition obj := obj_ (list char63).
Definition hobj := obj_ (list string).

Definition abs_obj (o : hobj) : obj :=
  match o with
  | OBlock tag fs => OBlock tag fs
  | OString ss => OString (chunks_view ss)
  | ODouble z => ODouble z
  | OInt64 z => OInt64 z
  end.

Definition heap := tree hobj.

(** The objects of a heap, as in the specification *)
Definition aget (h : heap) (k : int) : option obj := option_map abs_obj (get h k).

(** ** Tokens *)

(** The tokens, whose strings are of type [S], as the objects *)
Inductive token_ (S : Type) : Type :=
| TInt (i : int)
| TShared (ofs : int)
| TBlock (tag : int) (size : int)
| TString (s : S)
| TDouble (bits : word64)
| TInt64 (v : word64).
Arguments TInt {S}. Arguments TShared {S}. Arguments TBlock {S}. Arguments TString {S}.
Arguments TDouble {S}. Arguments TInt64 {S}.

Definition stoken := token_ (list char63).
Definition token := token_ (list string).

Definition abs_token (t : token) : stoken :=
  match t with
  | TInt i => TInt i
  | TShared o => TShared o
  | TBlock tag size => TBlock tag size
  | TString ss => TString (chunks_view ss)
  | TDouble z => TDouble z
  | TInt64 z => TInt64 z
  end.

(** *** Specification *)

Section TokenSpec.
  Local Open Scope Z_scope.

  (** Unsigned big-endian *)
  Definition be (bs : list char63) : Z := fold_left (fun acc b => acc * 256 + to_Z b) bs 0.

  (** Two's complement on [k] bits *)
  Definition sext (k : Z) (v : Z) : Z := if v <? 2 ^ (k - 1) then v else v - 2 ^ k.

  (** The value of a primitive integer as an OCaml [int] (two's complement on 63 bits) *)
  Definition sval (i : int) : Z := sext 63 (to_Z i).

  Definition byte (b : Z) (c : char63) : Prop := to_Z c = b.

  (** The encoding of each token, following [intern_rec] of OCaml's runtime/intern.c.
      Several encodings of a token are possible (OCaml always writes the shortest). *)
  Inductive token_enc : stoken -> list char63 -> Prop :=
  (* PREFIX_SMALL_INT *)
  | enc_small_int i b : 64 <= to_Z b < 128 -> sval i = to_Z b - 64 ->
      token_enc (TInt i) [b]
  (* CODE_INT8, CODE_INT16, CODE_INT32, CODE_INT64 *)
  | enc_int8 i b bs : byte 0 b -> List.length bs = 1%nat -> sval i = sext 8 (be bs) ->
      token_enc (TInt i) (b :: bs)
  | enc_int16 i b bs : byte 1 b -> List.length bs = 2%nat -> sval i = sext 16 (be bs) ->
      token_enc (TInt i) (b :: bs)
  | enc_int32 i b bs : byte 2 b -> List.length bs = 4%nat -> sval i = sext 32 (be bs) ->
      token_enc (TInt i) (b :: bs)
  | enc_int64 i b bs : byte 3 b -> List.length bs = 8%nat -> sval i = sext 64 (be bs) ->
      token_enc (TInt i) (b :: bs)
  (* CODE_SHARED8, CODE_SHARED16, CODE_SHARED32, CODE_SHARED64 *)
  | enc_shared8 o b bs : byte 4 b -> List.length bs = 1%nat -> to_Z o = be bs ->
      token_enc (TShared o) (b :: bs)
  | enc_shared16 o b bs : byte 5 b -> List.length bs = 2%nat -> to_Z o = be bs ->
      token_enc (TShared o) (b :: bs)
  | enc_shared32 o b bs : byte 6 b -> List.length bs = 4%nat -> to_Z o = be bs ->
      token_enc (TShared o) (b :: bs)
  | enc_shared64 o b bs : byte 20 b -> List.length bs = 8%nat -> to_Z o = be bs ->
      token_enc (TShared o) (b :: bs)
  (* PREFIX_SMALL_BLOCK: tag on 4 bits, size on 3 bits *)
  | enc_small_block t n b : 128 <= to_Z b < 256 ->
      to_Z t = to_Z b mod 16 -> to_Z n = (to_Z b / 16) mod 8 ->
      token_enc (TBlock t n) [b]
  (* CODE_BLOCK32, CODE_BLOCK64: a header word, whose bits 8 and 9 (the color) are
     ignored. The header words on 64 bits are below 2^63, as the sizes fit in 53 bits:
     OCaml allows 54, but no block of 2^53 words can be allocated. *)
  | enc_block32 t n b bs : byte 8 b -> List.length bs = 4%nat ->
      to_Z t = be bs mod 256 -> to_Z n = be bs / 1024 ->
      token_enc (TBlock t n) (b :: bs)
  | enc_block64 t n b bs : byte 19 b -> List.length bs = 8%nat -> be bs < 2 ^ 63 ->
      to_Z t = be bs mod 256 -> to_Z n = be bs / 1024 ->
      token_enc (TBlock t n) (b :: bs)
  (* PREFIX_SMALL_STRING, CODE_STRING8, CODE_STRING32, CODE_STRING64: the lengths on 64
     bits are below 2^63 (OCaml's strings are shorter than 2^57 bytes) *)
  | enc_small_string s b : 32 <= to_Z b < 64 ->
      Z.of_nat (List.length s) = to_Z b - 32 ->
      token_enc (TString s) (b :: s)
  | enc_string8 s b bs : byte 9 b -> List.length bs = 1%nat ->
      Z.of_nat (List.length s) = be bs ->
      token_enc (TString s) (b :: bs ++ s)
  | enc_string32 s b bs : byte 10 b -> List.length bs = 4%nat ->
      Z.of_nat (List.length s) = be bs ->
      token_enc (TString s) (b :: bs ++ s)
  | enc_string64 s b bs : byte 21 b -> List.length bs = 8%nat -> be bs < 2 ^ 63 ->
      Z.of_nat (List.length s) = be bs ->
      token_enc (TString s) (b :: bs ++ s)
  (* CODE_DOUBLE_BIG, CODE_DOUBLE_LITTLE *)
  | enc_double_big b bs : byte 11 b -> List.length bs = 8%nat ->
      token_enc (TDouble (word64_of_bytes bs)) (b :: bs)
  | enc_double_little b bs : byte 12 b -> List.length bs = 8%nat ->
      token_enc (TDouble (word64_of_bytes (rev bs))) (b :: bs)
  (* CODE_CUSTOM, CODE_CUSTOM_FIXED: the identifier "_j" of [Int64.t], then the 8
     bytes of the integer *)
  | enc_custom_int64 b i0 i1 i2 bs : (byte 18 b \/ byte 25 b) ->
      byte 95 i0 -> byte 106 i1 -> byte 0 i2 -> List.length bs = 8%nat ->
      token_enc (TInt64 (word64_of_bytes bs)) (b :: i0 :: i1 :: i2 :: bs).

End TokenSpec.

(** *** Reading tokens *)

Section ReadToken.
  Local Open Scope uint63_scope.

  (** [k] bytes, big-endian, added to [acc] shifted by [k] bytes (modulo [2^63]) *)
  Fixpoint read_be (k : nat) (acc : int) (c : cursor) : option (int * cursor) :=
    match k with
    | O => Some (acc, c)
    | S k =>
      match next c with
      | None => None
      | Some (b, c) => read_be k (acc * 256 + b) c
      end
    end.

  (** [k] bytes, as a list *)
  Fixpoint read_bytes (k : nat) (c : cursor) : option (list char63 * cursor) :=
    match k with
    | O => Some ([], c)
    | S k =>
      match next c with
      | None => None
      | Some (b, c) =>
        match read_bytes k c with
        | None => None
        | Some (bs, c) => Some (b :: bs, c)
        end
      end
    end.

  (** The first byte of 8, and the 7 others: an unsigned integer below [2^63] *)
  Definition read_u64 (c : cursor) : option (int * cursor) :=
    match next c with
    | None => None
    | Some (hi, c) =>
      if hi <? 128 then read_be 7 hi c else None
    end.

  (** A signed integer on 8 bytes, which fits in 63 bits *)
  Definition read_s64 (c : cursor) : option (int * cursor) :=
    match next c with
    | None => None
    | Some (hi, c) =>
      if orb (hi <? 64) (192 <=? hi) then read_be 7 hi c else None
    end.

  Definition sext8 (v : int) : int := if v <? 128 then v else v - 256.
  Definition sext16 (v : int) : int := if v <? 32768 then v else v - 65536.
  Definition sext32 (v : int) : int := if v <? 2147483648 then v else v - 4294967296.

  Definition read_string (len : int) (c : cursor) : option (token * cursor) :=
    match take_chunks len c with
    | None => None
    | Some (ss, c) => Some (TString ss, c)
    end.

  Definition with_int (f : int -> token) (r : option (int * cursor)) : option (token * cursor) :=
    match r with
    | None => None
    | Some (v, c) => Some (f v, c)
    end.

  Definition block_of_header (w : int) : token := TBlock (w land 255) (w >> 10).

  Definition read_code (code : int) (c : cursor) : option (token * cursor) :=
    if code =? 4 then with_int TShared (read_be 1 0 c)
    else if code =? 0 then with_int (fun v => TInt (sext8 v)) (read_be 1 0 c)
    else if code =? 1 then with_int (fun v => TInt (sext16 v)) (read_be 2 0 c)
    else if code =? 2 then with_int (fun v => TInt (sext32 v)) (read_be 4 0 c)
    else if code =? 3 then with_int TInt (read_s64 c)
    else if code =? 5 then with_int TShared (read_be 2 0 c)
    else if code =? 6 then with_int TShared (read_be 4 0 c)
    else if code =? 20 then with_int TShared (read_u64 c)
    else if code =? 8 then with_int block_of_header (read_be 4 0 c)
    else if code =? 19 then with_int block_of_header (read_u64 c)
    else if code =? 9 then
      match read_be 1 0 c with None => None | Some (len, c) => read_string len c end
    else if code =? 10 then
      match read_be 4 0 c with None => None | Some (len, c) => read_string len c end
    else if code =? 21 then
      match read_u64 c with None => None | Some (len, c) => read_string len c end
    else if code =? 11 then
      match read_bytes 8 c with None => None | Some (bs, c) => Some (TDouble (word64_of_bytes bs), c) end
    else if code =? 12 then
      match read_bytes 8 c with None => None | Some (bs, c) => Some (TDouble (word64_of_bytes (rev bs)), c) end
    else if orb (code =? 18) (code =? 25) then
      match read_bytes 3 c with
      | Some ([i0; i1; i2], c) =>
        if andb (i0 =? 95) (andb (i1 =? 106) (i2 =? 0)) then
          match read_bytes 8 c with None => None | Some (bs, c) => Some (TInt64 (word64_of_bytes bs), c) end
        else None
      | _ => None
      end
    else None.

  Definition read_token (c : cursor) : option (token * cursor) :=
    match next c with
    | None => None
    | Some (b, c) =>
      if 128 <=? b then Some (TBlock (b land 15) ((b >> 4) land 7), c)
      else if 64 <=? b then Some (TInt (b - 64), c)
      else if 32 <=? b then read_string (b - 32) c
      else read_code b c
    end.

End ReadToken.

(** *** Tokens consume input *)

(** [c'] is a suffix of [c] *)
Definition suffix (c c' : cursor) : Prop := exists bs, view c = bs ++ view c'.

Lemma suffix_refl c : suffix c c.
Proof. exists []. reflexivity. Qed.

Lemma suffix_trans c1 c2 c3 : suffix c1 c2 -> suffix c2 c3 -> suffix c1 c3.
Proof. intros [bs1 E1] [bs2 E2]. exists (bs1 ++ bs2). rewrite E1, E2, app_assoc. reflexivity. Qed.

Lemma suffix_length c c' : suffix c c' -> (List.length (view c') <= List.length (view c))%nat.
Proof. intros [bs E]. rewrite E, length_app. lia. Qed.

Lemma next_suffix c b c' : next c = Some (b, c') -> suffix c c'.
Proof. intros H. pose proof (next_spec c) as S. rewrite H in S. exists [b]. exact S. Qed.

Lemma read_be_suffix k acc c v c' : read_be k acc c = Some (v, c') -> suffix c c'.
Proof.
  revert acc c. induction k as [|k IH]; intros acc c H; simpl in H.
  - injection H as <- <-. apply suffix_refl.
  - destruct (next c) as [[b c1]|] eqn:E; [|discriminate].
    eapply suffix_trans; [eapply next_suffix, E|]. eapply IH, H.
Qed.

Lemma read_bytes_suffix k c bs c' : read_bytes k c = Some (bs, c') -> suffix c c'.
Proof.
  revert bs c. induction k as [|k IH]; intros bs c H; simpl in H.
  - injection H as <- <-. apply suffix_refl.
  - destruct (next c) as [[b c1]|] eqn:E; [|discriminate].
    destruct (read_bytes k c1) as [[bs1 c2]|] eqn:E2; [|discriminate].
    injection H as <- <-. eapply suffix_trans; [eapply next_suffix, E|]. eapply IH, E2.
Qed.

Lemma read_u64_suffix c v c' : read_u64 c = Some (v, c') -> suffix c c'.
Proof.
  unfold read_u64. destruct (next c) as [[b c1]|] eqn:E; [|discriminate].
  destruct (_ <? _)%uint63; [|discriminate]. intros H.
  eapply suffix_trans; [eapply next_suffix, E|]. eapply read_be_suffix, H.
Qed.

Lemma read_s64_suffix c v c' : read_s64 c = Some (v, c') -> suffix c c'.
Proof.
  unfold read_s64. destruct (next c) as [[b c1]|] eqn:E; [|discriminate].
  destruct (orb _ _); [|discriminate]. intros H.
  eapply suffix_trans; [eapply next_suffix, E|]. eapply read_be_suffix, H.
Qed.

Lemma take_chunks_suffix n c l c' : take_chunks n c = Some (l, c') -> suffix c c'.
Proof.
  intros H. pose proof (take_chunks_spec n c) as S. rewrite H in S. destruct S as (S1 & S2 & _).
  exists (firstn (to_nat n) (view c)). rewrite S2, firstn_skipn. reflexivity.
Qed.

Lemma read_string_suffix n c t c' : read_string n c = Some (t, c') -> suffix c c'.
Proof.
  unfold read_string. destruct (take_chunks n c) as [[l c1]|] eqn:E; [|discriminate].
  intros H; injection H as <- <-. eapply take_chunks_suffix, E.
Qed.

Lemma with_int_suffix f r c t c' :
  (forall v c1, r = Some (v, c1) -> suffix c c1) ->
  with_int f r = Some (t, c') -> suffix c c'.
Proof.
  intros Hr. unfold with_int. destruct r as [[v c1]|]; [|discriminate].
  intros H; injection H as <- <-. eapply Hr. reflexivity.
Qed.

Lemma read_code_suffix code c t c' : read_code code c = Some (t, c') -> suffix c c'.
Proof.
  unfold read_code.
  repeat match goal with
  | |- (if ?b then _ else _) = _ -> _ => destruct b
  end;
  try discriminate;
  try (apply with_int_suffix; intros ? ?;
       first [apply read_be_suffix|apply read_u64_suffix|apply read_s64_suffix]).
  all: repeat match goal with
  | |- match read_be ?k ?a ?c with _ => _ end = _ -> _ =>
    destruct (read_be k a c) as [[? ?]|] eqn:?; [|discriminate]
  | |- match read_u64 ?c with _ => _ end = _ -> _ =>
    destruct (read_u64 c) as [[? ?]|] eqn:?; [|discriminate]
  | |- match read_bytes ?k ?c with _ => _ end = _ -> _ =>
    destruct (read_bytes k c) as [[? ?]|] eqn:?; [|discriminate]
  | |- (if ?b then _ else _) = _ -> _ => destruct b; [|discriminate]
  | |- match ?l with [] => _ | _ :: _ => _ end = _ -> _ => destruct l; [discriminate|]
  end.
  all: intros H.
  all: try (eapply suffix_trans; [eapply read_be_suffix; eassumption|eapply read_string_suffix, H]).
  all: try (eapply suffix_trans; [eapply read_u64_suffix; eassumption|eapply read_string_suffix, H]).
  all: try (injection H as <- <-; eapply read_bytes_suffix; eassumption).
  all: try discriminate.
  all: try (injection H as <- <-;
            eapply suffix_trans; [eapply read_bytes_suffix; eassumption|];
            eapply read_bytes_suffix; eassumption).
Qed.

(** Reading a token consumes at least a byte. *)
Lemma read_token_length c t c' :
  read_token c = Some (t, c') -> (List.length (view c') < List.length (view c))%nat.
Proof.
  unfold read_token. destruct (next c) as [[b c1]|] eqn:E; [|discriminate].
  pose proof (next_length _ _ _ E) as L. intros H.
  enough (S : suffix c1 c') by (apply suffix_length in S; lia).
  repeat match type of H with (if ?b then _ else _) = _ => destruct b end.
  - injection H as <- <-. apply suffix_refl.
  - injection H as <- <-. apply suffix_refl.
  - eapply read_string_suffix, H.
  - eapply read_code_suffix, H.
Qed.

(** ** The encoding of heap graphs *)

Section GraphSpec.

  Variable M : int -> option obj.

  (** [enc_data n d bs n']: [bs] encodes [d] when the objects numbered before [n]
      have been seen, and [n'] are seen after. *)
  Inductive enc_data : int -> data -> list char63 -> int -> Prop :=
  | enc_d_int n i bs : token_enc (TInt i) bs -> enc_data n (DInt i) bs n
  | enc_d_atom n tag bs : token_enc (TBlock tag 0) bs -> enc_data n (DAtom tag) bs n
  | enc_d_shared n o bs : token_enc (TShared o) bs -> (0 < to_Z o <= to_Z n)%Z ->
      enc_data n (DPtr (n - o)) bs n
  | enc_d_string n s bs : token_enc (TString s) bs -> M n = Some (OString s) ->
      (to_Z n + 1 < wB)%Z -> enc_data n (DPtr n) bs (n + 1)
  | enc_d_double n z bs : token_enc (TDouble z) bs -> M n = Some (ODouble z) ->
      (to_Z n + 1 < wB)%Z -> enc_data n (DPtr n) bs (n + 1)
  | enc_d_int64 n z bs : token_enc (TInt64 z) bs -> M n = Some (OInt64 z) ->
      (to_Z n + 1 < wB)%Z -> enc_data n (DPtr n) bs (n + 1)
  | enc_d_block n tag size fs hbs fbs n' :
      token_enc (TBlock tag size) hbs -> to_Z size <> 0%Z ->
      M n = Some (OBlock tag fs) -> List.length fs = to_nat size ->
      (to_Z n + 1 < wB)%Z -> enc_fields (n + 1) fs fbs n' ->
      enc_data n (DPtr n) (hbs ++ fbs) n'
  with enc_fields : int -> list data -> list char63 -> int -> Prop :=
  | enc_f_nil n : enc_fields n [] [] n
  | enc_f_cons n d ds bs bss n1 n2 :
      enc_data n d bs n1 -> enc_fields n1 ds bss n2 -> enc_fields n (d :: ds) (bs ++ bss) n2.

End GraphSpec.

(** The headers: OCaml writes the small one (four 32-bit fields: the length of the data,
    the number of objects, their sizes in words on 32 and on 64 bits) when the length
    and the number of objects fit in 32 bits, the big one (three 64-bit fields) otherwise. *)
Definition magic_small : Z := 0x8495A6BE.
Definition magic_big : Z := 0x8495A6BF.

Definition header_enc (len nobj : Z) (bs : list char63) : Prop :=
  (exists m l o s32 s64, bs = m ++ l ++ o ++ s32 ++ s64 /\
     List.length m = 4%nat /\ be m = magic_small /\
     List.length l = 4%nat /\ be l = len /\ List.length o = 4%nat /\ be o = nobj /\
     List.length s32 = 4%nat /\ List.length s64 = 4%nat) \/
  (exists m r l o s64, bs = m ++ r ++ l ++ o ++ s64 /\
     List.length m = 4%nat /\ be m = magic_big /\ List.length r = 4%nat /\
     List.length l = 8%nat /\ be l = len /\ List.length o = 8%nat /\ be o = nobj /\
     List.length s64 = 8%nat).

(** [bs] is the marshalling of the value [root] in the heap [M]: a header, and the
    encoding of [root], which numbers all the objects of [M]. *)
Definition encodes (M : int -> option obj) (root : data) (bs : list char63) : Prop :=
  exists hbs body nobj,
    bs = hbs ++ body /\
    header_enc (Z.of_nat (List.length body)) (to_Z nobj) hbs /\
    enc_data M 0 root body nobj /\
    (forall k, M k <> None <-> (to_Z k < to_Z nobj)%Z).

(** ** The parser *)

Section Parser.
  Local Open Scope uint63_scope.

  (** A block being filled: its number, its tag, the fields read so far (in reverse
      order) and the number of fields left to read. *)
  Record frame := mkFrame { f_idx : int; f_tag : int; f_acc : list data; f_left : int }.

  (** The state of the parser: the input, the number of the next object, the blocks
      being filled (innermost first), the heap so far, and the root once read. *)
  Record state := mkState {
    st_cur : cursor;
    st_next : int;
    st_stack : list frame;
    st_heap : heap;
    st_root : option data }.

  Definition result := option (data * heap * int * cursor).

  (** The data of a token, the next object number, the heap with the object of the
      token, and the block it opens. *)
  Definition token_data (t : token) (n : int) (h : heap) :
    option (data * int * heap * option frame) :=
    let alloc o := if n + 1 =? 0 then None else Some (DPtr n, n + 1, set h n o, None) in
    match t with
    | TInt i => Some (DInt i, n, h, None)
    | TShared o => if andb (0 <? o) (o <=? n) then Some (DPtr (n - o), n, h, None) else None
    | TBlock tag size =>
      if size =? 0 then Some (DAtom tag, n, h, None)
      else if n + 1 =? 0 then None
      else Some (DPtr n, n + 1, h, Some (mkFrame n tag [] size))
    | TString s => alloc (OString s)
    | TDouble z => alloc (ODouble z)
    | TInt64 z => alloc (OInt64 z)
    end.

  (** Pops the complete blocks, storing them in the heap. *)
  Fixpoint close (c : cursor) (n : int) (h : heap) (f : frame) (below : list frame)
    (root : option data) : state + result :=
    if f_left f =? 0 then
      (* rev', tail-recursive and linear, rather than rev *)
      let h := set h (f_idx f) (OBlock (f_tag f) (rev' (f_acc f))) in
      match below with
      | [] =>
        match root with
        | Some d => inr (Some (d, h, n, c))
        | None => inr None
        end
      | g :: below => close c n h g below root
      end
    else inl (mkState c n (f :: below) h root).

  Definition step (s : state) : state + result :=
    match read_token (st_cur s) with
    | None => inr None
    | Some (t, c) =>
      match token_data t (st_next s) (st_heap s) with
      | None => inr None
      | Some (d, n, h, child) =>
        match st_stack s with
        | [] =>
          match st_root s with
          | Some _ => inr None
          | None =>
            match child with
            | Some ch => inl (mkState c n [ch] h (Some d))
            | None => inr (Some (d, h, n, c))
            end
          end
        | top :: below =>
          if f_left top =? 0 then inr None
          else
            let top := mkFrame (f_idx top) (f_tag top) (d :: f_acc top) (f_left top - 1) in
            match child with
            | Some ch => inl (mkState c n (ch :: top :: below) h (st_root s))
            | None => close c n h top below (st_root s)
            end
        end
      end
    end.

  Definition measure (s : state) : nat := List.length (view (st_cur s)).

  Lemma close_cursor c n h f below root s :
    close c n h f below root = inl s -> st_cur s = c.
  Proof.
    revert h f. induction below as [|g below IH]; intros h f; simpl.
    - destruct (f_left f =? 0); [destruct root; discriminate|].
      intros H; injection H as <-. reflexivity.
    - destruct (f_left f =? 0); [apply IH|].
      intros H; injection H as <-. reflexivity.
  Qed.

  Lemma step_decreases s s' : step s = inl s' -> (measure s' < measure s)%nat.
  Proof.
    unfold step, measure. destruct (read_token (st_cur s)) as [[t c]|] eqn:E; [|discriminate].
    apply read_token_length in E.
    destruct (token_data _ _ _) as [[[[d n] h] child]|]; [|discriminate].
    destruct (st_stack s) as [|top below].
    - destruct (st_root s); [discriminate|]. destruct child; [|discriminate].
      intros H; injection H as <-. exact E.
    - destruct (f_left top =? 0); [discriminate|]. destruct child.
      + intros H; injection H as <-. exact E.
      + intros H. apply close_cursor in H. rewrite H. exact E.
  Qed.

  Definition init (c : cursor) : state := mkState c 0 [] Leaf None.

  (** The data of a marshalled value, from the start of its body *)
  Definition parse_body (c : cursor) : result := run step measure step_decreases (init c).

  (** The header: the length of the data and the number of objects *)
  Definition parse_header (c : cursor) : option (int * int * cursor) :=
    match read_be 4 0 c with
    | None => None
    | Some (m, c) =>
      if m =? 0x8495A6BE then
        match read_be 4 0 c with None => None | Some (len, c) =>
        match read_be 4 0 c with None => None | Some (nobj, c) =>
        match read_bytes 8 c with None => None | Some (_, c) =>
          Some (len, nobj, c) end end end
      else if m =? 0x8495A6BF then
        match read_bytes 4 c with None => None | Some (_, c) =>
        match read_u64 c with None => None | Some (len, c) =>
        match read_u64 c with None => None | Some (nobj, c) =>
        match read_bytes 8 c with None => None | Some (_, c) =>
          Some (len, nobj, c) end end end end
      else None
    end.

  Definition is_empty (c : cursor) : bool :=
    match next c with None => true | Some _ => false end.

  (** A marshalled value, which is the whole contents of [c]: its root, its heap and
      the number of objects of its heap *)
  Definition parse (c : cursor) : option (data * heap * int) :=
    match parse_header c with
    | None => None
    | Some (len, nobj, c) =>
      match split len c with
      | None => None
      | Some (body, after) =>
        if is_empty after then
          match parse_body body with
          | Some (root, h, n, rest) =>
            if andb (n =? nobj) (is_empty rest) then Some (root, h, n) else None
          | None => None
          end
        else None
      end
    end.

End Parser.
