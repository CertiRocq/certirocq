(** * Correctness of the writer of marshalled values

    The writer (MarshalWrite.v) writes a marshalling of a value, in the sense of
    [encodes] (Marshal.v), whenever the value has one, and it is no longer than it:
    [write_encodes]. With the soundness and the completeness of the parser, what the
    parser reads, the writer writes back, and the parser reads it back: [parse_write]. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From Stdlib Require PString.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal MarshalCorrect MarshalComplete
  VoFile MarshalWrite.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Bytes *)

Lemma be_bytes_acc_length k v acc :
  List.length (be_bytes_acc k v acc) = (k + List.length acc)%nat.
Proof.
  revert v acc. induction k as [|k IH]; intros v acc; [reflexivity|].
  cbn [be_bytes_acc]. rewrite IH. cbn [List.length]. lia.
Qed.

Lemma be_bytes_length k v : List.length (be_bytes k v) = k.
Proof. unfold be_bytes. rewrite be_bytes_acc_length. cbn. lia. Qed.

Lemma byte_land (v : int) : to_Z (v land 255)%uint63 = to_Z v mod 256.
Proof. apply (land_ones_spec v 8 255); reflexivity || lia. Qed.

Lemma be_bytes_acc_valid k v acc : valid_bytes acc -> valid_bytes (be_bytes_acc k v acc).
Proof.
  revert v acc. induction k as [|k IH]; intros v acc V; [exact V|].
  cbn [be_bytes_acc]. apply IH. constructor; [|exact V].
  rewrite byte_land. apply Z.mod_pos_bound. lia.
Qed.

Lemma be_bytes_valid k v : valid_bytes (be_bytes k v).
Proof. apply be_bytes_acc_valid. constructor. Qed.

Lemma be_bytes_acc_be k v acc :
  be (be_bytes_acc k v acc) =
  (to_Z v mod 256 ^ Z.of_nat k) * 256 ^ Z.of_nat (List.length acc) + be acc.
Proof.
  revert v acc. induction k as [|k IH]; intros v acc.
  - cbn [be_bytes_acc]. rewrite Z.pow_0_r, Z.mod_1_r. lia.
  - cbn [be_bytes_acc]. rewrite IH, be_cons, byte_land, lsr_spec.
    cbn [List.length]. change (to_Z 8) with 8. change (2 ^ 8) with 256.
    rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. rewrite Z.rem_mul_r by lia. ring.
Qed.

Lemma be_bytes_be k v : be (be_bytes k v) = to_Z v mod 256 ^ Z.of_nat k.
Proof. unfold be_bytes. rewrite be_bytes_acc_be. cbn. lia. Qed.

(** The bytes of [v], when it fits in them *)
Lemma be_bytes_small k v : to_Z v < 256 ^ Z.of_nat k -> be (be_bytes k v) = to_Z v.
Proof. intros H. rewrite be_bytes_be. apply Z.mod_small. pose proof (to_Z_bounded v). lia. Qed.

(** ** Chunks *)

Lemma valid_char63 b : 0 <= to_Z b < 256 -> char63_valid b.
Proof.
  intros H. unfold char63_valid. apply to_Z_inj. rewrite byte_land. apply Z.mod_small. exact H.
Qed.

Lemma to_list_of_list bs :
  valid_bytes bs -> Z.of_nat (List.length bs) <= 16777211 -> to_list (of_list bs) = bs.
Proof.
  intros V L. apply PString.to_of_list.
  - eapply Forall_impl; [|exact V]. intros b. apply valid_char63.
  - rewrite max_length_value. exact L.
Qed.

Lemma chunks_view_emit bs acc l :
  valid_bytes bs -> Z.of_nat (List.length bs) <= 16777211 ->
  chunks_view (rev (emit bs acc) ++ l) = chunks_view (rev acc) ++ bs ++ chunks_view l.
Proof.
  intros V L. unfold emit, chunks_view. cbn [rev]. rewrite <- app_assoc. cbn [app].
  rewrite !map_app, !concat_app. cbn [map concat]. rewrite to_list_of_list by assumption.
  reflexivity.
Qed.

(** ** Tokens *)

Lemma sext8 v : sext 8 v = if v <? 128 then v else v - 256.
Proof. reflexivity. Qed.
Lemma sext16 v : sext 16 v = if v <? 32768 then v else v - 65536.
Proof. reflexivity. Qed.
Lemma sext32 v : sext 32 v = if v <? 2147483648 then v else v - 4294967296.
Proof. reflexivity. Qed.
Lemma sext64 v : sext 64 v = if v <? 9223372036854775808 then v else v - 18446744073709551616.
Proof. reflexivity. Qed.

Lemma sval_def i :
  sval i = if to_Z i <? 4611686018427387904 then to_Z i else to_Z i - 9223372036854775808.
Proof. reflexivity. Qed.

Lemma to_Z_bound i : 0 <= to_Z i < 9223372036854775808.
Proof. pose proof (to_Z_bounded i). rewrite Cursor.wB_value in H. exact H. Qed.

(** The tests of [int_bytes] on the value of the integer *)
Lemma small_int_test (i : int) : (i <? 64)%uint63 = true <-> 0 <= sval i < 64.
Proof.
  rewrite ltb_spec, sval_def. change (to_Z 64) with 64. pose proof (to_Z_bound i).
  destruct (Z.ltb_spec (to_Z i) 4611686018427387904); lia.
Qed.

Lemma fits_test (i c d : int) :
  to_Z d = 2 * to_Z c -> 0 < to_Z c <= 2305843009213693952 ->
  ((i + c) <? d)%uint63 = true <-> - to_Z c <= sval i < to_Z c.
Proof.
  intros Hd Hc. rewrite ltb_spec, add_spec, Cursor.wB_value, sval_def, Hd.
  pose proof (to_Z_bound i).
  destruct (Z.ltb_spec (to_Z i) 4611686018427387904); lia.
Qed.

Lemma int_enc_range i bs : token_enc (TInt i) bs -> valid_bytes bs ->
  (List.length bs = 1%nat /\ 0 <= sval i < 64) \/
  (List.length bs = 2%nat /\ -128 <= sval i < 128) \/
  (List.length bs = 3%nat /\ -32768 <= sval i < 32768) \/
  (List.length bs = 5%nat /\ -2147483648 <= sval i < 2147483648) \/
  List.length bs = 9%nat.
Proof.
  intros E V. inversion E as [i' b B S| i' b bs' B L S| i' b bs' B L S| i' b bs' B L S| i' b bs' B L S
    | | | | | | | | | | | | | | ]; subst; cbn [List.length].
  - left. lia.
  - right; left. split; [rewrite L; reflexivity|]. inversion V; subst.
    pose proof (be_bound bs' H2) as Bb. rewrite L in Bb. rewrite S, sext8.
    destruct (Z.ltb_spec (be bs') 128); cbn in Bb; lia.
  - right; right; left. split; [rewrite L; reflexivity|]. inversion V; subst.
    pose proof (be_bound bs' H2) as Bb. rewrite L in Bb. rewrite S, sext16.
    destruct (Z.ltb_spec (be bs') 32768); cbn in Bb; lia.
  - right; right; right; left. split; [rewrite L; reflexivity|]. inversion V; subst.
    pose proof (be_bound bs' H2) as Bb. rewrite L in Bb. rewrite S, sext32.
    destruct (Z.ltb_spec (be bs') 2147483648); cbn in Bb; lia.
  - right; right; right; right. rewrite L. reflexivity.
Qed.

Lemma be_single b : be [b] = to_Z b.
Proof. rewrite be_cons, be_nil. cbn. lia. Qed.

Lemma valid_single b : 0 <= to_Z b < 256 -> valid_bytes [b].
Proof. intros H. constructor; [exact H|constructor]. Qed.

Lemma valid_cons b bs : 0 <= to_Z b < 256 -> valid_bytes bs -> valid_bytes (b :: bs).
Proof. intros H V. constructor; assumption. Qed.

(** The value of a small sum of primitive integers *)
Lemma add_small (a b : int) : to_Z a + to_Z b < 9223372036854775808 ->
  to_Z (a + b)%uint63 = to_Z a + to_Z b.
Proof.
  intros H. rewrite add_spec, Cursor.wB_value. pose proof (to_Z_bound a); pose proof (to_Z_bound b).
  apply Z.mod_small. lia.
Qed.

Lemma int_bytes_enc i :
  token_enc (TInt i) (int_bytes i) /\ valid_bytes (int_bytes i).
Proof.
  pose proof (to_Z_bound i) as Bi. unfold int_bytes.
  destruct (i <? 64)%uint63 eqn:E1.
  { apply small_int_test in E1. rewrite sval_def in E1.
    assert (Hb : to_Z (64 + i)%uint63 = 64 + to_Z i).
    { rewrite add_small; change (to_Z 64) with 64; destruct (Z.ltb_spec (to_Z i) 4611686018427387904); lia. }
    split.
    - apply enc_small_int; rewrite ?Hb, ?sval_def; destruct (Z.ltb_spec (to_Z i) 4611686018427387904); lia.
    - apply valid_single. rewrite Hb. destruct (Z.ltb_spec (to_Z i) 4611686018427387904); lia. }
  destruct ((i + 128) <? 256)%uint63 eqn:E2.
  { apply fits_test in E2; [|reflexivity|cbn; lia]. change (to_Z 128) with 128 in E2.
    split.
    - apply enc_int8; [reflexivity|reflexivity|]. rewrite be_single, byte_land, sext8, !sval_def in *.
      destruct (Z.ltb_spec (to_Z i) 4611686018427387904); destruct (Z.ltb_spec (to_Z i mod 256) 128); lia.
    - apply valid_cons; [cbn; lia|]. apply valid_single. rewrite byte_land. lia. }
  destruct ((i + 32768) <? 65536)%uint63 eqn:E3.
  { apply fits_test in E3; [|reflexivity|cbn; lia]. change (to_Z 32768) with 32768 in E3.
    split.
    - apply enc_int16; [reflexivity|apply be_bytes_length|].
      rewrite be_bytes_be, sext16, !sval_def in *. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. change (256 ^ 2) with 65536.
      destruct (Z.ltb_spec (to_Z i) 4611686018427387904); destruct (Z.ltb_spec (to_Z i mod 65536) 32768); lia.
    - apply valid_cons; [cbn; lia|]. apply be_bytes_valid. }
  destruct ((i + 2147483648) <? 4294967296)%uint63 eqn:E4.
  { apply fits_test in E4; [|reflexivity|cbn; lia]. change (to_Z 2147483648) with 2147483648 in E4.
    split.
    - apply enc_int32; [reflexivity|apply be_bytes_length|].
      rewrite be_bytes_be, sext32, !sval_def in *. change (256 ^ Z.of_nat 4) with 4294967296.
      destruct (Z.ltb_spec (to_Z i) 4611686018427387904); destruct (Z.ltb_spec (to_Z i mod 4294967296) 2147483648); lia.
    - apply valid_cons; [cbn; lia|]. apply be_bytes_valid. }
  set (hb := ((i >> 56) + (if i <? 4611686018427387904 then 0 else 128))%uint63).
  assert (Hhb : to_Z hb = to_Z i / 72057594037927936 +
                          (if to_Z i <? 4611686018427387904 then 0 else 128)).
  { assert (Hs : to_Z (i >> 56)%uint63 = to_Z i / 72057594037927936) by (rewrite lsr_spec; reflexivity).
    unfold hb. destruct (ltbP i 4611686018427387904) as [L|L];
      change (to_Z 4611686018427387904) with 4611686018427387904 in L;
      destruct (Z.ltb_spec (to_Z i) 4611686018427387904); try lia;
      rewrite add_small; rewrite ?Hs; cbn; lia. }
  split.
  - apply enc_int64; [reflexivity|cbn [List.length]; rewrite be_bytes_length; reflexivity|].
    rewrite be_cons, be_bytes_length, be_bytes_be, Hhb, sext64, sval_def.
    change (256 ^ Z.of_nat 7) with 72057594037927936.
    destruct (Z.ltb_spec (to_Z i) 4611686018427387904);
      match goal with |- context [if ?c then _ else _] => destruct c eqn:? end; rewrite ?Z.ltb_lt, ?Z.ltb_ge in *; lia.
  - apply valid_cons; [cbn; lia|]. apply valid_cons; [|apply be_bytes_valid].
    rewrite Hhb. destruct (Z.ltb_spec (to_Z i) 4611686018427387904); lia.
Qed.

Lemma small_int_false (i : int) : (i <? 64)%uint63 = false -> ~ (0 <= sval i < 64).
Proof. intros E F. apply small_int_test in F. congruence. Qed.

Lemma fits_false (i c d : int) :
  to_Z d = 2 * to_Z c -> 0 < to_Z c <= 2305843009213693952 ->
  ((i + c) <? d)%uint63 = false -> ~ (- to_Z c <= sval i < to_Z c).
Proof. intros Hd Hc E F. apply (fits_test i c d Hd Hc) in F. congruence. Qed.

(** [int_bytes] is the shortest encoding *)
Lemma int_bytes_shortest i bs : token_enc (TInt i) bs -> valid_bytes bs ->
  (List.length (int_bytes i) <= List.length bs)%nat.
Proof.
  intros E V. pose proof (int_enc_range i bs E V) as R. pose proof (to_Z_bound i).
  unfold int_bytes.
  destruct (i <? 64)%uint63 eqn:E1.
  { cbn [List.length]. destruct R as [[L ?]|[[L ?]|[[L ?]|[[L ?]|L]]]]; lia. }
  apply small_int_false in E1.
  destruct ((i + 128) <? 256)%uint63 eqn:E2.
  { cbn [List.length]. destruct R as [[L ?]|[[L ?]|[[L ?]|[[L ?]|L]]]]; lia. }
  apply fits_false in E2; [|reflexivity|cbn; lia]. change (to_Z 128) with 128 in E2.
  destruct ((i + 32768) <? 65536)%uint63 eqn:E3.
  { cbn [List.length]. rewrite be_bytes_length. destruct R as [[L ?]|[[L ?]|[[L ?]|[[L ?]|L]]]]; lia. }
  apply fits_false in E3; [|reflexivity|cbn; lia]. change (to_Z 32768) with 32768 in E3.
  destruct ((i + 2147483648) <? 4294967296)%uint63 eqn:E4.
  { cbn [List.length]. rewrite be_bytes_length. destruct R as [[L ?]|[[L ?]|[[L ?]|[[L ?]|L]]]]; lia. }
  apply fits_false in E4; [|reflexivity|cbn; lia]. change (to_Z 2147483648) with 2147483648 in E4.
  cbn [List.length]. rewrite be_bytes_length. destruct R as [[L ?]|[[L ?]|[[L ?]|[[L ?]|L]]]]; lia.
Qed.

Lemma valid_tail b bs : valid_bytes (b :: bs) -> valid_bytes bs.
Proof. apply Forall_inv_tail. Qed.

(** The powers of 256 with a literal exponent, computed *)
Ltac pows := repeat match goal with
  | |- context [256 ^ Z.of_nat ?k] =>
    let v := eval vm_compute in (256 ^ Z.of_nat k) in
    match v with Zpos _ => change (256 ^ Z.of_nat k) with v end
  | H : context [256 ^ Z.of_nat ?k] |- _ =>
    let v := eval vm_compute in (256 ^ Z.of_nat k) in
    match v with Zpos _ => change (256 ^ Z.of_nat k) with v in H end
  end.

Lemma shared_bytes_enc o bs : token_enc (TShared o) bs -> valid_bytes bs ->
  token_enc (TShared o) (shared_bytes o) /\ valid_bytes (shared_bytes o) /\
  (List.length (shared_bytes o) <= List.length bs)%nat.
Proof.
  intros E V. pose proof (to_Z_bound o) as Bo.
  assert (R : (List.length bs = 2%nat /\ to_Z o < 256) \/ (List.length bs = 3%nat /\ to_Z o < 65536) \/
              (List.length bs = 5%nat /\ to_Z o < 4294967296) \/ List.length bs = 9%nat).
  { inversion E as [ | | | | |o' b bs' B L S|o' b bs' B L S|o' b bs' B L S|o' b bs' B L S
      | | | | | | | | | | ]; subst; apply valid_tail in V;
      pose proof (be_bound bs' V) as Bb; rewrite L in Bb; cbn [List.length]; rewrite L;
      pows; lia. }
  unfold shared_bytes.
  destruct (ltbP o 256) as [L1|L1]; change (to_Z 256) with 256 in L1.
  { split; [|split].
    - apply enc_shared8; [reflexivity|reflexivity|]. rewrite be_single. reflexivity.
    - apply valid_cons; [pows; cbn; lia|]. apply valid_single; lia.
    - cbn [List.length]. destruct R as [[L _]|[[L _]|[[L _]|L]]]; lia. }
  destruct (ltbP o 65536) as [L2|L2]; change (to_Z 65536) with 65536 in L2.
  { split; [|split].
    - apply enc_shared16; [reflexivity|apply be_bytes_length|].
      rewrite be_bytes_small; [reflexivity|pows; lia].
    - apply valid_cons; [pows; cbn; lia|apply be_bytes_valid].
    - cbn [List.length]. rewrite be_bytes_length. destruct R as [[L ?]|[[L _]|[[L _]|L]]]; lia. }
  destruct (ltbP o 4294967296) as [L3|L3]; change (to_Z 4294967296) with 4294967296 in L3.
  { split; [|split].
    - apply enc_shared32; [reflexivity|apply be_bytes_length|].
      rewrite be_bytes_small; [reflexivity|pows; lia].
    - apply valid_cons; [pows; cbn; lia|apply be_bytes_valid].
    - cbn [List.length]. rewrite be_bytes_length. destruct R as [[L ?]|[[L ?]|[[L _]|L]]]; lia. }
  split; [|split].
  - apply enc_shared64; [reflexivity|apply be_bytes_length|].
    rewrite be_bytes_small; [reflexivity|pows; lia].
  - apply valid_cons; [pows; cbn; lia|apply be_bytes_valid].
  - cbn [List.length]. rewrite be_bytes_length. destruct R as [[L ?]|[[L ?]|[[L ?]|L]]]; lia.
Qed.

Lemma mul_small (a b : int) : to_Z a * to_Z b < 9223372036854775808 ->
  to_Z (a * b)%uint63 = to_Z a * to_Z b.
Proof.
  intros H. rewrite mul_spec, Cursor.wB_value. pose proof (to_Z_bound a); pose proof (to_Z_bound b).
  apply Z.mod_small. nia.
Qed.

Lemma block_bytes_enc t n bs : token_enc (TBlock t n) bs -> valid_bytes bs ->
  token_enc (TBlock t n) (block_bytes t n) /\ valid_bytes (block_bytes t n) /\
  (List.length (block_bytes t n) <= List.length bs)%nat.
Proof.
  intros E V. pose proof (to_Z_bound t) as Bt. pose proof (to_Z_bound n) as Bn.
  assert (R : to_Z t < 256 /\
              ((List.length bs = 1%nat /\ to_Z t < 16 /\ to_Z n < 8) \/
               (List.length bs = 5%nat /\ to_Z n < 4194304) \/
               (List.length bs = 9%nat /\ to_Z n * 1024 + 1023 < 9223372036854775808))).
  { inversion E as [ | | | | | | | | |t' n' b B T N|t' n' b bs' B L T N|t' n' b bs' B L H T N
      | | | | | | | ]; subst.
    - cbn [List.length]. lia.
    - apply valid_tail in V. pose proof (be_bound bs' V) as Bb. rewrite L in Bb.
      cbn [List.length]; rewrite L. cbn in Bb. lia.
    - cbn [List.length]; rewrite L. lia. }
  destruct R as [Rt R].
  unfold block_bytes.
  destruct (ltbP t 16) as [T1|T1]; destruct (ltbP n 8) as [N1|N1]; cbn [andb];
    change (to_Z 16) with 16 in T1; change (to_Z 8) with 8 in N1.
  { assert (Hb : to_Z (128 + t + n * 16)%uint63 = 128 + to_Z t + to_Z n * 16).
    { rewrite !add_spec, mul_spec, Cursor.wB_value. change (to_Z 128) with 128; change (to_Z 16) with 16.
      rewrite (Z.mod_small (to_Z n * 16)), (Z.mod_small (128 + to_Z t)), Z.mod_small; lia. }
    split; [|split].
    - apply enc_small_block; rewrite Hb; lia.
    - apply valid_single. lia.
    - cbn [List.length]. destruct R as [[L _]|[[L _]|[L _]]]; lia. }
  all: assert (Hm : to_Z (n * 1024)%uint63 = to_Z n * 1024) by
    (rewrite mul_small; change (to_Z 1024) with 1024; lia).
  all: assert (Hv : to_Z (n * 1024 + 768 + t)%uint63 = to_Z n * 1024 + 768 + to_Z t) by
    (rewrite add_small; rewrite ?add_small; rewrite ?Hm; change (to_Z 768) with 768; lia).
  all: destruct (ltbP n 4194304) as [N2|N2]; change (to_Z 4194304) with 4194304 in N2.
  all: try (split; [|split];
    [ apply enc_block32; [reflexivity|apply be_bytes_length|rewrite be_bytes_small by (rewrite Hv; pows; lia); rewrite Hv; lia
                                                       |rewrite be_bytes_small by (rewrite Hv; pows; lia); rewrite Hv; lia]
    | apply valid_cons; [pows; cbn; lia|apply be_bytes_valid]
    | cbn [List.length]; rewrite be_bytes_length; destruct R as [[L ?]|[[L _]|[L _]]]; lia ]).
  all: assert (Hl : to_Z n * 1024 + 1023 < 9223372036854775808) by
    (destruct R as [[L ?]|[[L ?]|[L ?]]]; lia).
  all: split; [|split];
    [ apply enc_block64; [reflexivity|apply be_bytes_length|rewrite be_bytes_small by (rewrite Hv; pows; lia); rewrite Hv; lia
                         |rewrite be_bytes_small by (rewrite Hv; pows; lia); rewrite Hv; lia|rewrite be_bytes_small by (rewrite Hv; pows; lia); rewrite Hv; lia]
    | apply valid_cons; [pows; cbn; lia|apply be_bytes_valid]
    | cbn [List.length]; rewrite be_bytes_length; destruct R as [[L ?]|[[L ?]|[L _]]]; lia ].
Qed.

Lemma string_header_length len : (List.length (string_header len) <= 9)%nat.
Proof.
  unfold string_header.
  destruct (len <? 32)%uint63; [cbn; lia|]. destruct (len <? 256)%uint63; [cbn; lia|].
  destruct (len <? 4294967296)%uint63; cbn [List.length]; rewrite be_bytes_length; lia.
Qed.

Lemma string_header_valid len : valid_bytes (string_header len).
Proof.
  pose proof (to_Z_bound len). unfold string_header.
  destruct (ltbP len 32) as [L1|L1]; change (to_Z 32) with 32 in L1.
  { apply valid_single. rewrite add_small; change (to_Z 32) with 32; lia. }
  destruct (ltbP len 256) as [L2|L2]; change (to_Z 256) with 256 in L2.
  { apply valid_cons; [cbn; lia|]. apply valid_single. lia. }
  destruct (len <? 4294967296)%uint63; (apply valid_cons; [cbn; lia|apply be_bytes_valid]).
Qed.

(** The header of a string of length [len], and its bytes *)
Lemma string_enc s len bs : token_enc (TString s) bs -> valid_bytes bs ->
  to_Z len = Z.of_nat (List.length s) ->
  token_enc (TString s) (string_header len ++ s) /\
  (List.length (string_header len ++ s) <= List.length bs)%nat.
Proof.
  intros E V Hl. pose proof (to_Z_bound len).
  assert (R : (List.length bs = S (List.length s) /\ Z.of_nat (List.length s) < 32) \/
              (List.length bs = (2 + List.length s)%nat /\ Z.of_nat (List.length s) < 256) \/
              (List.length bs = (5 + List.length s)%nat /\ Z.of_nat (List.length s) < 4294967296) \/
              List.length bs = (9 + List.length s)%nat).
  { inversion E as [ | | | | | | | | | | | |s' b B L|s' b bs' B L S|s' b bs' B L S|s' b bs' B L H8 S| | | ]; subst; cbn [List.length]; rewrite ?length_app.
    - left. split; [reflexivity|lia].
    - apply valid_tail, valid_bytes_app in V as [V _]. pose proof (be_bound bs' V) as Bb.
      rewrite L in Bb |- *. pows. lia.
    - apply valid_tail, valid_bytes_app in V as [V _]. pose proof (be_bound bs' V) as Bb.
      rewrite L in Bb |- *. pows. lia.
    - rewrite L. lia. }
  unfold string_header.
  destruct (ltbP len 32) as [L1|L1]; change (to_Z 32) with 32 in L1.
  { split.
    - cbn [app]. apply enc_small_string; rewrite add_small; change (to_Z 32) with 32; lia.
    - cbn [app List.length]. destruct R as [[L ?]|[[L ?]|[[L ?]|L]]]; lia. }
  destruct (ltbP len 256) as [L2|L2]; change (to_Z 256) with 256 in L2.
  { split.
    - rewrite <- app_comm_cons. apply enc_string8; [reflexivity|reflexivity|]. rewrite be_single. lia.
    - rewrite length_app. cbn [List.length]. destruct R as [[L ?]|[[L ?]|[[L ?]|L]]]; lia. }
  destruct (ltbP len 4294967296) as [L3|L3]; change (to_Z 4294967296) with 4294967296 in L3.
  { split.
    - rewrite <- app_comm_cons. apply enc_string32; [reflexivity|apply be_bytes_length|].
      rewrite be_bytes_small by (pows; lia). lia.
    - rewrite length_app. cbn [List.length]. rewrite be_bytes_length.
      destruct R as [[L ?]|[[L ?]|[[L ?]|L]]]; lia. }
  split.
  - rewrite <- app_comm_cons. apply enc_string64; [reflexivity|apply be_bytes_length| |];
      rewrite be_bytes_small by (pows; lia); lia.
  - rewrite length_app. cbn [List.length]. rewrite be_bytes_length.
    destruct R as [[L ?]|[[L ?]|[[L ?]|L]]]; lia.
Qed.

(** *** Words *)

Definition word_ok (w : word64) : Prop :=
  0 <= hi32 w < 4294967296 /\ 0 <= lo32 w < 4294967296.

Lemma word_bytes_length w : List.length (word_bytes w) = 8%nat.
Proof. unfold word_bytes. rewrite length_app, !be_bytes_length. reflexivity. Qed.

Lemma word_bytes_valid w : valid_bytes (word_bytes w).
Proof. apply valid_bytes_app. split; apply be_bytes_valid. Qed.

Lemma be_bytes_of_Z z : 0 <= z < 4294967296 -> be (be_bytes 4 (of_Z z)) = z.
Proof.
  intros Hz. rewrite be_bytes_small; rewrite of_Z_spec, Cursor.wB_value, Z.mod_small; pows; lia.
Qed.

Lemma word_bytes_inv w : word_ok w -> word64_of_bytes (word_bytes w) = w.
Proof.
  destruct w as [hi lo]. intros [Hh Hl]. cbn [hi32 lo32] in *.
  unfold word64_of_bytes, word_bytes. cbv beta zeta. cbn [hi32 lo32].
  rewrite firstn_app, skipn_app, be_bytes_length, Nat.sub_diag, firstn_O, skipn_O, app_nil_r.
  rewrite firstn_all2, skipn_all2 by (rewrite be_bytes_length; lia). cbn [app].
  change (fold_left (fun acc b => acc * 256 + to_Z b) ?l 0) with (be l).
  rewrite !be_bytes_of_Z by assumption. reflexivity.
Qed.

Lemma word_of_bytes_ok bs : valid_bytes bs -> List.length bs = 8%nat -> word_ok (word64_of_bytes bs).
Proof.
  intros V L. rewrite <- (firstn_skipn 4 bs) in V. apply valid_bytes_app in V as [V1 V2].
  unfold word64_of_bytes, word_ok. cbv beta zeta. cbn [hi32 lo32].
  change (fold_left (fun acc b => acc * 256 + to_Z b) ?l 0) with (be l).
  pose proof (be_bound _ V1) as B1; pose proof (be_bound _ V2) as B2.
  rewrite length_firstn, L in B1. rewrite length_skipn, L in B2. pows. lia.
Qed.

Lemma double_bytes_enc w bs : token_enc (TDouble w) bs -> valid_bytes bs ->
  token_enc (TDouble w) (double_bytes w) /\ valid_bytes (double_bytes w) /\
  (List.length (double_bytes w) <= List.length bs)%nat.
Proof.
  intros E V.
  assert (R : word_ok w /\ List.length bs = 9%nat).
  { inversion E as [ | | | | | | | | | | | | | | | |b bs' B L|b bs' B L| ]; subst; apply valid_tail in V; cbn [List.length]; rewrite L;
      (split; [|reflexivity]).
    - apply word_of_bytes_ok; assumption.
    - apply word_of_bytes_ok; [apply Forall_rev; exact V|rewrite length_rev; exact L]. }
  destruct R as [Ok L]. unfold double_bytes. split; [|split].
  - rewrite <- (word_bytes_inv w Ok) at 1. rewrite <- (rev_involutive (word_bytes w)) at 1.
    apply enc_double_little; [reflexivity|rewrite length_rev; apply word_bytes_length].
  - apply valid_cons; [cbn; lia|]. apply Forall_rev, word_bytes_valid.
  - cbn [List.length]. rewrite length_rev, word_bytes_length, L. lia.
Qed.

Lemma int64_bytes_enc w bs : token_enc (TInt64 w) bs -> valid_bytes bs ->
  token_enc (TInt64 w) (int64_bytes w) /\ valid_bytes (int64_bytes w) /\
  (List.length (int64_bytes w) <= List.length bs)%nat.
Proof.
  intros E V.
  assert (R : word_ok w /\ List.length bs = 12%nat).
  { inversion E as [ | | | | | | | | | | | | | | | | | |b i0 i1 i2 bs' B I0 I1 I2 L]; subst. do 4 apply valid_tail in V. cbn [List.length]. rewrite L.
    split; [apply word_of_bytes_ok; assumption|reflexivity]. }
  destruct R as [Ok L]. unfold int64_bytes. split; [|split].
  - cbn [app]. rewrite <- (word_bytes_inv w Ok) at 1.
    apply enc_custom_int64; [right; reflexivity|reflexivity|reflexivity|reflexivity|apply word_bytes_length].
  - apply valid_bytes_app. split; [|apply word_bytes_valid].
    repeat (apply valid_cons; [cbn; lia|]). constructor.
  - rewrite length_app, word_bytes_length, L. reflexivity.
Qed.

Lemma string_length_bound s bs : token_enc (TString s) bs -> valid_bytes bs ->
  Z.of_nat (List.length s) < wB.
Proof.
  intros E V. rewrite Cursor.wB_value. inversion E as [ | | | | | | | | | | | |s' b B L|s' b bs' B L S|s' b bs' B L S|s' b bs' B L H8 S| | | ]; subst.
  - lia.
  - apply valid_tail, valid_bytes_app in V as [V _]. pose proof (be_bound bs' V) as Bb.
    rewrite L in Bb. pows. lia.
  - apply valid_tail, valid_bytes_app in V as [V _]. pose proof (be_bound bs' V) as Bb.
    rewrite L in Bb. pows. lia.
  - change (2 ^ 63) with 9223372036854775808 in H8. lia.
Qed.

(** The tokens are short: each is a chunk *)
Ltac short := repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  cbn [List.length app]; rewrite ?length_app, ?length_rev, ?be_bytes_length, ?word_bytes_length;
  cbn [List.length]; lia.

Lemma int_bytes_short i : (List.length (int_bytes i) <= 9)%nat.
Proof. unfold int_bytes. short. Qed.
Lemma shared_bytes_short o : (List.length (shared_bytes o) <= 9)%nat.
Proof. unfold shared_bytes. short. Qed.
Lemma block_bytes_short t n : (List.length (block_bytes t n) <= 9)%nat.
Proof. unfold block_bytes. short. Qed.
Lemma double_bytes_short w : (List.length (double_bytes w) <= 9)%nat.
Proof. unfold double_bytes. short. Qed.
Lemma int64_bytes_short w : (List.length (int64_bytes w) <= 12)%nat.
Proof. unfold int64_bytes. short. Qed.

(** ** Chunks and lengths *)

Lemma chunks_view_single bs : valid_bytes bs -> (List.length bs <= 32)%nat ->
  chunks_view [of_list bs] = bs.
Proof.
  intros V L. rewrite chunks_view_cons, chunks_view_nil, app_nil_r.
  apply to_list_of_list; [exact V|lia].
Qed.

Lemma chunks_view_app l1 l2 : chunks_view (l1 ++ l2) = chunks_view l1 ++ chunks_view l2.
Proof. unfold chunks_view. rewrite map_app, concat_app. reflexivity. Qed.

Lemma chunks_length_spec ss :
  to_Z (chunks_length ss) = Z.of_nat (List.length (chunks_view ss)) mod wB.
Proof.
  unfold chunks_length.
  assert (G : forall a, to_Z (fold_left (fun n s => n + PrimString.length s)%uint63 ss a) =
                        (to_Z a + Z.of_nat (List.length (chunks_view ss))) mod wB).
  { induction ss as [|s ss IH]; intros a; cbn [fold_left].
    - rewrite chunks_view_nil. cbn [List.length Z.of_nat]. rewrite Z.add_0_r, Z.mod_small; [reflexivity|].
      apply to_Z_bounded.
    - rewrite IH, add_spec, Zplus_mod_idemp_l, chunks_view_cons, length_app, Nat2Z.inj_add,
        <- Cursor.length_nat, <- to_Z_nat. f_equal. lia. }
  rewrite G. reflexivity.
Qed.

Lemma len_int_spec {A} (l : list A) : to_Z (len_int l) = Z.of_nat (List.length l) mod wB.
Proof.
  unfold len_int.
  assert (G : forall a, to_Z (fold_left (fun n _ => n + 1)%uint63 l a) =
                        (to_Z a + Z.of_nat (List.length l)) mod wB).
  { induction l as [|x l IH]; intros a; cbn [fold_left].
    - cbn [List.length Z.of_nat]. rewrite Z.add_0_r, Z.mod_small; [reflexivity|]. apply to_Z_bounded.
    - rewrite IH, add_spec, Zplus_mod_idemp_l. cbn [List.length]. change (to_Z 1) with 1.
      f_equal. lia. }
  rewrite G. reflexivity.
Qed.

Lemma succ_spec (n : int) : to_Z n + 1 < wB -> to_Z (n + 1)%uint63 = to_Z n + 1.
Proof.
  intros H. rewrite Cursor.wB_value in H. rewrite add_small; change (to_Z 1) with 1; lia.
Qed.

(** ** Heap graphs *)

Scheme enc_data_min := Minimality for enc_data Sort Prop
  with enc_fields_min := Minimality for enc_fields Sort Prop.
Combined Scheme enc_min from enc_data_min, enc_fields_min.

(** The objects are numbered in increasing order *)
Lemma enc_mono M :
  (forall n d bs n', enc_data M n d bs n' -> to_Z n <= to_Z n') /\
  (forall n fs bs n', enc_fields M n fs bs n' -> to_Z n <= to_Z n').
Proof.
  apply enc_min; intros;
    repeat match goal with H : to_Z ?n + 1 < wB |- _ => rewrite (succ_spec n H) in *; clear H end;
    lia.
Qed.

Lemma aget_get h k o : aget h k = Some o -> exists o', get h k = Some o' /\ abs_obj o' = o.
Proof.
  unfold aget. destruct (get h k) as [o'|]; cbn; [|discriminate]. intros E; injection E as <-. eauto.
Qed.

Section Complete.

  Variable h : heap.

  (** [d], encoded by [bs], is written by [wdata], no longer *)
  Definition data_ok (n : int) (d : data) (bs : list char63) (n' : int) : Prop :=
    valid_bytes bs -> forall fuel acc, Z.of_nat fuel > to_Z n' - to_Z n ->
    exists out, wdata fuel h n d acc = Some (n', rev out ++ acc) /\
      enc_data (aget h) n d (chunks_view out) n' /\
      (List.length (chunks_view out) <= List.length bs)%nat.

  Definition fields_ok (n : int) (fs : list data) (bs : list char63) (n' : int) : Prop :=
    valid_bytes bs -> forall fuel acc, Z.of_nat fuel > to_Z n' - to_Z n ->
    exists out, wfields fuel h n fs acc = Some (n', rev out ++ acc) /\
      enc_fields (aget h) n fs (chunks_view out) n' /\
      (List.length (chunks_view out) <= List.length bs)%nat.

  Lemma wdata_complete :
    (forall n d bs n', enc_data (aget h) n d bs n' -> data_ok n d bs n') /\
    (forall n fs bs n', enc_fields (aget h) n fs bs n' -> fields_ok n fs bs n').
  Proof.
    apply enc_min; unfold data_ok, fields_ok.
    - (* int *)
      intros n i bs E V fuel acc F. destruct fuel as [|fuel]; [lia|].
      destruct (int_bytes_enc i) as [E' V'].
      exists [of_list (int_bytes i)].
      rewrite chunks_view_single; [|exact V'|pose proof (int_bytes_short i); lia].
      split; [reflexivity|]. split; [apply enc_d_int; exact E'|apply int_bytes_shortest; assumption].
    - (* atom *)
      intros n tag bs E V fuel acc F. destruct fuel as [|fuel]; [lia|].
      destruct (block_bytes_enc _ _ _ E V) as (E' & V' & L').
      exists [of_list (block_bytes tag 0)].
      rewrite chunks_view_single; [|exact V'|pose proof (block_bytes_short tag 0); lia].
      split; [reflexivity|]. split; [apply enc_d_atom; exact E'|exact L'].
    - (* back-reference *)
      intros n o bs E Ho V fuel acc F. destruct fuel as [|fuel]; [lia|].
      assert (Hp : to_Z (n - o)%uint63 = to_Z n - to_Z o) by (apply sub_small; lia).
      assert (Lt : ((n - o) <? n)%uint63 = true) by (apply ltb_spec; lia).
      assert (Eo : (n - (n - o))%uint63 = o).
      { apply to_Z_inj. rewrite sub_small; rewrite ?Hp; lia. }
      destruct (shared_bytes_enc _ _ E V) as (E' & V' & L').
      exists [of_list (shared_bytes o)].
      rewrite chunks_view_single; [|exact V'|pose proof (shared_bytes_short o); lia].
      split; [cbn [wdata]; rewrite Lt, Eo; reflexivity|].
      split; [apply enc_d_shared; [exact E'|lia]|exact L'].
    - (* string *)
      intros n s bs E Hm Hn V fuel acc F. destruct fuel as [|fuel]; [lia|].
      destruct (aget_get _ _ _ Hm) as ([|ss| |] & G & Ho); cbn in Ho; try discriminate.
      injection Ho as <-.
      rewrite wdata_new, G.
      pose proof (string_length_bound _ _ E V) as Ls.
      assert (Hl : to_Z (chunks_length ss) = Z.of_nat (List.length (chunks_view ss))).
      { rewrite chunks_length_spec. apply Z.mod_small. lia. }
      destruct (string_enc _ _ _ E V Hl) as [E' L'].
      exists (of_list (string_header (chunks_length ss)) :: ss). split.
      + rewrite rev_append_rev. cbn [rev]. rewrite <- app_assoc. reflexivity.
      + rewrite chunks_view_cons, to_list_of_list;
          [|apply string_header_valid|pose proof (string_header_length (chunks_length ss)); lia].
        split; [|exact L'].
        eapply enc_d_string; [exact E'|unfold aget; rewrite G; reflexivity|exact Hn].
    - (* double *)
      intros n z bs E Hm Hn V fuel acc F. destruct fuel as [|fuel]; [lia|].
      destruct (aget_get _ _ _ Hm) as ([| |z'|] & G & Ho); cbn in Ho; try discriminate.
      injection Ho as <-.
      rewrite wdata_new, G.
      destruct (double_bytes_enc _ _ E V) as (E' & V' & L').
      exists [of_list (double_bytes z')].
      rewrite chunks_view_single; [|exact V'|pose proof (double_bytes_short z'); lia].
      split; [reflexivity|]. split; [|exact L'].
      eapply enc_d_double; [exact E'|unfold aget; rewrite G; reflexivity|exact Hn].
    - (* int64 *)
      intros n z bs E Hm Hn V fuel acc F. destruct fuel as [|fuel]; [lia|].
      destruct (aget_get _ _ _ Hm) as ([| | |z'] & G & Ho); cbn in Ho; try discriminate.
      injection Ho as <-.
      rewrite wdata_new, G.
      destruct (int64_bytes_enc _ _ E V) as (E' & V' & L').
      exists [of_list (int64_bytes z')].
      rewrite chunks_view_single; [|exact V'|pose proof (int64_bytes_short z'); lia].
      split; [reflexivity|]. split; [|exact L'].
      eapply enc_d_int64; [exact E'|unfold aget; rewrite G; reflexivity|exact Hn].
    - (* block *)
      intros n tag size fs hbs fbs n' E Hs Hm Lf Hn Ef IH V fuel acc F.
      pose proof (proj2 (enc_mono _) _ _ _ _ Ef) as Mo. rewrite succ_spec in Mo by exact Hn.
      destruct fuel as [|fuel]; [lia|].
      destruct (aget_get _ _ _ Hm) as ([tag' fs'| | |] & G & Ho); cbn in Ho; try discriminate.
      injection Ho as -> ->.
      rewrite wdata_new, G.
      apply valid_bytes_app in V as [Vh Vf].
      assert (Ls : len_int fs = size).
      { apply to_Z_inj. rewrite len_int_spec, Lf, <- to_Z_nat. apply Z.mod_small.
        apply to_Z_bounded. }
      rewrite Ls.
      destruct (block_bytes_enc _ _ _ E Vh) as (E' & V' & L').
      destruct (IH Vf fuel (emit (block_bytes tag size) acc)) as (out & W & Eo & Lo).
      { rewrite succ_spec by assumption. lia. }
      exists (of_list (block_bytes tag size) :: out). split.
      + rewrite W. cbn [rev]. rewrite <- app_assoc. reflexivity.
      + rewrite chunks_view_cons, to_list_of_list;
          [|exact V'|pose proof (block_bytes_short tag size); lia].
        split; [|rewrite !length_app; lia].
        eapply enc_d_block; [exact E'|exact Hs|unfold aget; rewrite G; reflexivity|exact Lf
                            |exact Hn|exact Eo].
    - (* no field *)
      intros n V fuel acc F. exists []. split; [reflexivity|]. split; [apply enc_f_nil|cbn; lia].
    - (* fields *)
      intros n d ds bs bss n1 n2 Ed IHd Ef IHf V fuel acc F.
      apply valid_bytes_app in V as [Vd Vf].
      pose proof (proj1 (enc_mono _) _ _ _ _ Ed). pose proof (proj2 (enc_mono _) _ _ _ _ Ef).
      destruct (IHd Vd fuel acc) as (o1 & W1 & E1 & L1); [lia|].
      destruct (IHf Vf fuel (rev o1 ++ acc)) as (o2 & W2 & E2 & L2); [lia|].
      exists (o1 ++ o2). split.
      + cbn [wfields]. rewrite W1, W2, rev_app_distr, <- app_assoc. reflexivity.
      + rewrite chunks_view_app. split; [econstructor; eassumption|rewrite !length_app; lia].
  Qed.

End Complete.

(** ** The header *)

Lemma header_bytes_enc len nobj s32 s64 lenb hbs :
  header_enc lenb (to_Z nobj) hbs -> valid_bytes hbs -> to_Z len <= lenb ->
  header_enc (to_Z len) (to_Z nobj) (header_bytes len nobj s32 s64) /\
  valid_bytes (header_bytes len nobj s32 s64) /\
  (List.length (header_bytes len nobj s32 s64) <= List.length hbs)%nat /\
  (List.length (header_bytes len nobj s32 s64) <= 32)%nat.
Proof.
  intros Hh V Hl. pose proof (to_Z_bound len); pose proof (to_Z_bound nobj).
  assert (R : (List.length hbs = 20%nat /\ lenb < 4294967296 /\ to_Z nobj < 4294967296) \/
              List.length hbs = 32%nat).
  { destruct Hh as [(m & l & o & a & b & -> & Lm & _ & Ll & Bl & Lo & Bo & La & Lb)
                   |(m & r & l & o & b & -> & Lm & _ & Lr & Ll & _ & Lo & _ & Lb)].
    - left. rewrite !valid_bytes_app in V. destruct V as (_ & Vl & Vo & _).
      pose proof (be_bound l Vl); pose proof (be_bound o Vo). rewrite Ll in *. rewrite Lo in *.
      rewrite !length_app. pows. lia.
    - right. rewrite !length_app. lia. }
  unfold header_bytes.
  destruct (ltbP len 4294967296) as [L1|L1]; destruct (ltbP nobj 4294967296) as [L2|L2]; cbn [andb];
    change (to_Z 4294967296) with 4294967296 in L1, L2.
  { split; [|split; [|split]].
    - left. exists (be_bytes 4 2224400062), (be_bytes 4 len), (be_bytes 4 nobj), (be_bytes 4 s32),
        (be_bytes 4 s64). rewrite !be_bytes_length.
      repeat split; try reflexivity; try (vm_compute; reflexivity); rewrite be_bytes_small; pows; lia.
    - repeat (apply valid_bytes_app; split); apply be_bytes_valid.
    - rewrite !length_app, !be_bytes_length. destruct R as [[L _]|L]; lia.
    - rewrite !length_app, !be_bytes_length. lia. }
  all: split; [|split; [|split]];
    [ right; exists (be_bytes 4 2224400063), [0%uint63; 0%uint63; 0%uint63; 0%uint63],
        (be_bytes 8 len), (be_bytes 8 nobj), (be_bytes 8 s64); rewrite !be_bytes_length;
      repeat split; try reflexivity; try (vm_compute; reflexivity); rewrite be_bytes_small; pows; lia
    | repeat (apply valid_bytes_app; split); try apply be_bytes_valid;
      repeat (apply valid_cons; [cbn; lia|]); constructor
    | rewrite !length_app, !be_bytes_length; cbn [List.length]; destruct R as [[L ?]|L]; lia
    | rewrite !length_app, !be_bytes_length; cbn [List.length]; lia ].
Qed.

(** ** The writer *)

Lemma domain_unique (P : int -> Prop) a b :
  (forall k, P k <-> to_Z k < to_Z a) -> (forall k, P k <-> to_Z k < to_Z b) -> a = b.
Proof.
  intros Ha Hb. apply to_Z_inj.
  destruct (Z.lt_trichotomy (to_Z a) (to_Z b)) as [L|[E|L]]; [|exact E|].
  - apply (proj2 (Hb a)), (proj1 (Ha a)) in L. lia.
  - apply (proj2 (Ha b)), (proj1 (Hb b)) in L. lia.
Qed.

(** The writer writes a marshalling of every value that has one, no longer than it *)
Theorem write_encodes h root n bs :
  encodes (aget h) root bs -> valid_bytes bs -> Z.of_nat (List.length bs) < wB ->
  (forall k, aget h k <> None <-> to_Z k < to_Z n) ->
  exists out, write h root n = Some out /\ encodes (aget h) root (chunks_view out) /\
    (List.length (chunks_view out) <= List.length bs)%nat.
Proof.
  intros (hbs & body & nobj & -> & Hh & Ed & Dm) V Lb Dn.
  apply valid_bytes_app in V as [Vh Vb].
  assert (nobj = n) as -> by (apply (domain_unique (fun k => aget h k <> None)); assumption).
  destruct (proj1 (wdata_complete h) _ _ _ _ Ed Vb (S (to_nat n)) []) as (out & W & Eo & Lo).
  { rewrite Nat2Z.inj_succ, <- to_Z_nat. change (to_Z 0) with 0. lia. }
  rewrite app_nil_r in W.
  unfold write. rewrite W, eqb_refl. cbn [negb]. unfold rev'. rewrite <- rev_alt, rev_involutive.
  destruct (sizes h n) as [s32 s64].
  rewrite length_app in Lb.
  assert (Hl : to_Z (chunks_length out) = Z.of_nat (List.length (chunks_view out))).
  { rewrite chunks_length_spec. apply Z.mod_small. lia. }
  destruct (header_bytes_enc (chunks_length out) n s32 s64 _ _ Hh Vh) as (He & Vh' & Lh & Lh32);
    [lia|].
  eexists; split; [reflexivity|].
  rewrite chunks_view_cons, to_list_of_list by first [exact Vh'|lia].
  split; [|rewrite !length_app; lia].
  exists (header_bytes (chunks_length out) n s32 s64), (chunks_view out), n.
  split; [reflexivity|]. split; [rewrite <- Hl; exact He|]. split; assumption.
Qed.

(** The round trip: the writer writes back what the parser reads, no longer, and the parser
    reads it back. *)
Theorem parse_write c root h n :
  parse c = Some (root, h, n) -> Z.of_nat (List.length (view c)) < wB ->
  exists out, write h root n = Some out /\
    (List.length (chunks_view out) <= List.length (view c))%nat /\
    exists h', parse (of_chunks out) = Some (root, h', n) /\ forall k, aget h' k = aget h k.
Proof.
  intros P L.
  destruct (write_encodes h root n (view c) (parse_sound _ _ _ _ P) (view_valid c) L
              (parse_domain _ _ _ _ P)) as (out & W & E & Lo).
  exists out. split; [exact W|split; [exact Lo|]].
  destruct (parse_complete (aget h) root (of_chunks out)) as (h' & n' & P' & Eh).
  { rewrite view_of_chunks. exact E. }
  { rewrite view_of_chunks. lia. }
  exists h'. split; [|exact Eh].
  replace n with n'; [exact P'|].
  apply (domain_unique (fun k => aget h k <> None)).
  - intros k. rewrite <- Eh. apply (parse_domain _ _ _ _ P').
  - apply (parse_domain _ _ _ _ P).
Qed.
