(** * Correctness of the parser of marshalled values *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Bytes *)

Definition valid_bytes (bs : list char63) : Prop := Forall (fun b => 0 <= to_Z b < 256) bs.

Lemma char63_bound c : char63_valid c -> 0 <= to_Z c < 256.
Proof.
  unfold char63_valid. intros H. rewrite <- H, land_spec'.
  change (to_Z 255) with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (to_Z c) (2 ^ 8)). lia.
Qed.

Lemma in_skipn' {A} n (l : list A) x : In x (skipn n l) -> In x l.
Proof. intros H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact H. Qed.

Lemma view_valid c : valid_bytes (view c).
Proof.
  unfold valid_bytes, view, chunks_view. rewrite Forall_forall. intros x Hx.
  apply in_app_or in Hx as [Hx|Hx].
  - apply in_skipn' in Hx. pose proof (to_list_char63_valid (cur c)) as V.
    rewrite Forall_forall in V. apply char63_bound, V, Hx.
  - apply in_concat in Hx as (l & Hl & Hx). apply in_map_iff in Hl as (s & <- & _).
    pose proof (to_list_char63_valid s) as V.
    rewrite Forall_forall in V. apply char63_bound, V, Hx.
Qed.

Lemma valid_bytes_app bs1 bs2 :
  valid_bytes (bs1 ++ bs2) <-> valid_bytes bs1 /\ valid_bytes bs2.
Proof. apply Forall_app. Qed.

(** ** Big-endian numbers *)

Definition be_from (a : Z) (bs : list char63) : Z :=
  fold_left (fun acc b => acc * 256 + to_Z b) bs a.

Lemma be_from_cons a b bs : be_from a (b :: bs) = be_from (a * 256 + to_Z b) bs.
Proof. reflexivity. Qed.

Lemma be_eq bs : be bs = be_from 0 bs.
Proof. reflexivity. Qed.

Lemma be_from_spec a bs : be_from a bs = a * 256 ^ Z.of_nat (List.length bs) + be bs.
Proof.
  rewrite be_eq. revert a. induction bs as [|b bs IH]; intros a.
  - simpl. lia.
  - rewrite !be_from_cons, IH, (IH (0 * 256 + to_Z b)). cbn [List.length].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma be_nil : be [] = 0.
Proof. reflexivity. Qed.

Lemma be_cons b bs : be (b :: bs) = to_Z b * 256 ^ Z.of_nat (List.length bs) + be bs.
Proof. rewrite be_eq, be_from_cons, be_from_spec. ring. Qed.

Lemma be_app bs1 bs2 :
  be (bs1 ++ bs2) = be bs1 * 256 ^ Z.of_nat (List.length bs2) + be bs2.
Proof.
  rewrite (be_eq (bs1 ++ bs2)). unfold be_from. rewrite fold_left_app.
  change (fold_left _ bs2 _) with (be_from (be bs1) bs2). apply be_from_spec.
Qed.

Lemma be_bound bs : valid_bytes bs -> 0 <= be bs < 256 ^ Z.of_nat (List.length bs).
Proof.
  induction bs as [|b bs IH]; intros V.
  - rewrite be_nil. simpl. lia.
  - inversion V as [|? ? Hb Vs]; subst. specialize (IH Vs). rewrite be_cons.
    simpl List.length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. nia.
Qed.

(** ** Reading bytes *)

Lemma next_some c b c' : next c = Some (b, c') -> view c = b :: view c'.
Proof. intros H. pose proof (next_spec c) as S. rewrite H in S. exact S. Qed.

Lemma wB_value : wB = 2 ^ 63.
Proof. reflexivity. Qed.

Lemma to_Z_shift_add a b :
  to_Z (a * 256 + b)%uint63 = (to_Z a * 256 + to_Z b) mod wB.
Proof.
  rewrite add_spec, mul_spec. change (to_Z 256) with 256.
  rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma mod_mul_add X P Y m : m <> 0 -> (X mod m * P + Y) mod m = (X * P + Y) mod m.
Proof.
  intros Hm. rewrite (Z.add_mod (X mod m * P)), (Z.add_mod (X * P)), (Z.mul_mod (X mod m)),
    (Z.mul_mod X), Z.mod_mod by exact Hm. reflexivity.
Qed.

Lemma read_be_sound k acc c v c' :
  read_be k acc c = Some (v, c') ->
  exists bs, view c = bs ++ view c' /\ List.length bs = k /\
    to_Z v = (to_Z acc * 256 ^ Z.of_nat k + be bs) mod wB.
Proof.
  revert acc c. induction k as [|k IH]; intros acc c H; simpl in H.
  - injection H as <- <-. exists []. split; [reflexivity|split; [reflexivity|]].
    pose proof (to_Z_bounded acc). rewrite be_nil, Z.mod_small; simpl; lia.
  - destruct (next c) as [[b c1]|] eqn:E; [|discriminate].
    apply next_some in E. destruct (IH _ _ H) as (bs & V & L & Hv).
    exists (b :: bs). rewrite E, V. split; [reflexivity|split; [simpl; lia|]].
    rewrite Hv, to_Z_shift_add, be_cons, L.
    rewrite mod_mul_add by (rewrite wB_value; lia). f_equal.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

(** Up to 7 bytes from 0: no overflow *)
Lemma read_be0_sound k c v c' :
  (k <= 7)%nat -> read_be k 0 c = Some (v, c') ->
  exists bs, view c = bs ++ view c' /\ List.length bs = k /\ to_Z v = be bs.
Proof.
  intros Hk H. destruct (read_be_sound _ _ _ _ _ H) as (bs & V & L & Hv).
  exists bs. split; [exact V|split; [exact L|]].
  rewrite Hv. change (to_Z 0) with 0. rewrite Z.mul_0_l, Z.add_0_l.
  assert (Vb : valid_bytes bs).
  { pose proof (view_valid c) as W. rewrite V in W. apply valid_bytes_app in W. apply W. }
  pose proof (be_bound bs Vb). rewrite L in H0.
  assert (256 ^ Z.of_nat k <= 256 ^ 7) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.mod_small; [reflexivity|]. rewrite wB_value. lia.
Qed.

Lemma read_bytes_sound k c bs c' :
  read_bytes k c = Some (bs, c') -> view c = bs ++ view c' /\ List.length bs = k.
Proof.
  revert bs c. induction k as [|k IH]; intros bs c H; simpl in H.
  - injection H as <- <-. split; reflexivity.
  - destruct (next c) as [[b c1]|] eqn:E; [|discriminate].
    destruct (read_bytes k c1) as [[bs1 c2]|] eqn:E2; [|discriminate].
    injection H as <- <-. apply next_some in E. destruct (IH _ _ E2) as [V L].
    rewrite E, V. split; [reflexivity|simpl; lia].
Qed.

(** The first byte of an 8-byte integer *)
Lemma read_hi_sound c hi c1 v c' :
  next c = Some (hi, c1) -> read_be 7 hi c1 = Some (v, c') ->
  exists lo, view c = hi :: lo ++ view c' /\ List.length lo = 7%nat /\
    0 <= to_Z hi < 256 /\
    to_Z v = (to_Z hi * 2 ^ 56 + be lo) mod wB /\ be (hi :: lo) = to_Z hi * 2 ^ 56 + be lo.
Proof.
  intros E H. apply next_some in E. destruct (read_be_sound _ _ _ _ _ H) as (lo & V & L & Hv).
  exists lo. rewrite E, V. split; [reflexivity|split; [exact L|]].
  pose proof (view_valid c) as W. rewrite E in W. inversion W; subst.
  split; [assumption|]. rewrite be_cons, L. split; [exact Hv|reflexivity].
Qed.

Lemma read_u64_sound c v c' :
  read_u64 c = Some (v, c') ->
  exists bs, view c = bs ++ view c' /\ List.length bs = 8%nat /\ to_Z v = be bs.
Proof.
  unfold read_u64. destruct (next c) as [[hi c1]|] eqn:E; [|discriminate].
  destruct (ltbP hi 128) as [Hhi|]; [|discriminate]. intros H.
  destruct (read_hi_sound _ _ _ _ _ E H) as (lo & V & L & B & Hv & Be).
  exists (hi :: lo). split; [exact V|split; [simpl; lia|]]. rewrite Be, Hv.
  change (to_Z 128) with 128 in Hhi.
  assert (Vlo : valid_bytes lo).
  { pose proof (view_valid c) as W. rewrite V in W. inversion W; subst.
    apply valid_bytes_app in H3. apply H3. }
  pose proof (be_bound lo Vlo). rewrite L in H0. change (256 ^ Z.of_nat 7) with (2 ^ 56) in H0.
  rewrite Z.mod_small; [reflexivity|]. rewrite wB_value. lia.
Qed.

Lemma read_s64_sound c v c' :
  read_s64 c = Some (v, c') ->
  exists bs, view c = bs ++ view c' /\ List.length bs = 8%nat /\ sval v = sext 64 (be bs).
Proof.
  unfold read_s64. destruct (next c) as [[hi c1]|] eqn:E; [|discriminate].
  destruct (orb _ _) eqn:Ehi; [|discriminate]. intros H.
  destruct (read_hi_sound _ _ _ _ _ E H) as (lo & V & L & B & Hv & Be).
  exists (hi :: lo). split; [exact V|split; [simpl; lia|]]. rewrite Be.
  assert (Vlo : valid_bytes lo).
  { pose proof (view_valid c) as W. rewrite V in W. inversion W; subst.
    apply valid_bytes_app in H3. apply H3. }
  pose proof (be_bound lo Vlo) as Blo. rewrite L in Blo.
  change (256 ^ Z.of_nat 7) with (2 ^ 56) in Blo.
  unfold sval, sext. rewrite Hv, wB_value.
  apply orb_true_iff in Ehi as [Ehi|Ehi].
  - apply Uint63.ltb_spec in Ehi. change (to_Z 64) with 64 in Ehi.
    rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec (to_Z hi * 2 ^ 56 + be lo) (2 ^ (63 - 1))); [|lia].
    destruct (Z.ltb_spec (to_Z hi * 2 ^ 56 + be lo) (2 ^ (64 - 1))); lia.
  - apply Uint63.leb_spec in Ehi. change (to_Z 192) with 192 in Ehi.
    assert (M : (to_Z hi * 2 ^ 56 + be lo) mod 2 ^ 63 = to_Z hi * 2 ^ 56 + be lo - 2 ^ 63).
    { rewrite Z.mod_eq by lia.
      replace ((to_Z hi * 2 ^ 56 + be lo) / 2 ^ 63) with 1; [lia|].
      apply Z.div_unique_pos with (r := to_Z hi * 2 ^ 56 + be lo - 2 ^ 63); lia. }
    rewrite M.
    destruct (Z.ltb_spec (to_Z hi * 2 ^ 56 + be lo - 2 ^ 63) (2 ^ (63 - 1))); [lia|].
    destruct (Z.ltb_spec (to_Z hi * 2 ^ 56 + be lo) (2 ^ (64 - 1))); lia.
Qed.

Lemma read_string_sound len c t c' :
  read_string len c = Some (t, c') ->
  exists ss, t = TString ss /\ view c = chunks_view ss ++ view c' /\
    Z.of_nat (List.length (chunks_view ss)) = to_Z len.
Proof.
  unfold read_string. pose proof (take_chunks_spec len c) as S.
  destruct (take_chunks len c) as [[ss c1]|]; [|discriminate]. intros H; injection H as <- <-.
  destruct S as (S1 & S2 & S3). exists ss. split; [reflexivity|]. rewrite S1, S2.
  split; [symmetry; apply firstn_skipn|]. rewrite length_firstn.
  pose proof (to_Z_bounded len). lia.
Qed.

(** ** Integer conversions *)

Lemma sval_small v : 0 <= to_Z v < 2 ^ 62 -> sval v = to_Z v.
Proof.
  intros H. unfold sval, sext. destruct (Z.ltb_spec (to_Z v) (2 ^ (63 - 1))); lia.
Qed.

(** Sign extension from [k] bits *)
Lemma sext_int (v h K : int) k :
  (1 <= k <= 62)%Z -> to_Z K = 2 ^ k -> to_Z h = 2 ^ (k - 1) -> 0 <= to_Z v < 2 ^ k ->
  sval (if (v <? h)%uint63 then v else (v - K)%uint63) = sext k (to_Z v).
Proof.
  intros Hk HK Hh Hv. assert (2 ^ k <= 2 ^ 62) by (apply Z.pow_le_mono_r; lia).
  assert (0 < 2 ^ (k - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ k = 2 * 2 ^ (k - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold sext. destruct (ltbP v h) as [L|L]; rewrite Hh in L.
  - rewrite sval_small by lia. destruct (Z.ltb_spec (to_Z v) (2 ^ (k - 1))); lia.
  - unfold sval, sext. rewrite Uint63.sub_spec, HK, wB_value.
    assert (M : (to_Z v - 2 ^ k) mod 2 ^ 63 = to_Z v - 2 ^ k + 2 ^ 63).
    { rewrite Z.mod_eq by lia.
      replace ((to_Z v - 2 ^ k) / 2 ^ 63) with (-1); [lia|].
      apply Z.div_unique_pos with (r := to_Z v - 2 ^ k + 2 ^ 63); lia. }
    rewrite M.
    destruct (Z.ltb_spec (to_Z v - 2 ^ k + 2 ^ 63) (2 ^ (63 - 1))); [lia|].
    destruct (Z.ltb_spec (to_Z v) (2 ^ (k - 1))); lia.
Qed.

Lemma land_ones_spec x k (m : int) : to_Z m = Z.ones k -> 0 <= k ->
  to_Z (x land m)%uint63 = to_Z x mod 2 ^ k.
Proof. intros Hm Hk. rewrite land_spec', Hm, Z.land_ones by exact Hk. reflexivity. Qed.

Lemma eqb_Z_true (a b : int) : (a =? b)%uint63 = true -> to_Z a = to_Z b.
Proof. intros H. destruct (eqbP a b); [assumption|discriminate]. Qed.

Lemma valid_of_view c bs c' : view c = bs ++ view c' -> valid_bytes bs.
Proof.
  intros V. pose proof (view_valid c) as W. rewrite V in W. apply valid_bytes_app in W. apply W.
Qed.

Ltac byte_bound bs :=
  match goal with
  | V : view ?c = bs ++ _ |- _ =>
    let Vb := fresh "Vb" in let Bb := fresh "Bb" in
    pose proof (valid_of_view _ _ _ V) as Vb; pose proof (be_bound bs Vb) as Bb
  end.

(** ** Tokens *)

Lemma read_code_sound code c t c' :
  read_code code c = Some (t, c') ->
  exists bs, view c = bs ++ view c' /\ token_enc (abs_token t) (code :: bs).
Proof.
  unfold read_code.
  repeat match goal with
  | |- (if (code =? ?n)%uint63 then _ else _) = _ -> _ =>
    let E := fresh "E" in destruct (code =? n)%uint63 eqn:E;
    [apply eqb_Z_true in E; let z := eval vm_compute in (to_Z n) in change (to_Z n) with z in E|]
  | |- (if orb (code =? ?n)%uint63 (code =? ?m)%uint63 then _ else _) = _ -> _ =>
    let E := fresh "E" in destruct (orb (code =? n)%uint63 (code =? m)%uint63) eqn:E;
    [apply orb_true_iff in E; destruct E as [E|E]; apply eqb_Z_true in E;
     first [let z := eval vm_compute in (to_Z n) in change (to_Z n) with z in E
           |let z := eval vm_compute in (to_Z m) in change (to_Z m) with z in E]|]
  end; try discriminate.
  all: unfold with_int.
  (* the integers and the headers of blocks *)
  all: try (match goal with
            |- context [read_be ?k ?a ?c] =>
              destruct (read_be k a c) as [[v c1]|] eqn:R; [|discriminate];
              intros H; injection H as <- <-;
              assert (Hk : (k <= 7)%nat) by lia;
              destruct (read_be0_sound _ _ _ _ Hk R) as (bs & V & L & Hv);
              exists bs; split; [exact V|]; byte_bound bs; rewrite L in Bb;
              let p := eval vm_compute in (256 ^ Z.of_nat k) in
              change (256 ^ Z.of_nat k) with p in Bb
            end).
  (* CUSTOM, CUSTOM_FIXED: the identifier, then the integer *)
  all: try solve [
    destruct (read_bytes 3 c) as [[l c1]|] eqn:R; [|discriminate];
    destruct (read_bytes_sound _ _ _ _ R) as [V L];
    destruct l as [|i0 [|i1 [|i2 [|]]]]; try discriminate;
    destruct (i0 =? 95)%uint63 eqn:I0; [|discriminate];
    destruct (i1 =? 106)%uint63 eqn:I1; [|discriminate];
    destruct (i2 =? 0)%uint63 eqn:I2; [|discriminate]; cbn [andb];
    destruct (read_bytes 8 c1) as [[bs c2]|] eqn:R'; [|discriminate];
    intros H; injection H as <- <-;
    destruct (read_bytes_sound _ _ _ _ R') as [V' L'];
    exists ([i0; i1; i2] ++ bs); (split; [rewrite V, V'; reflexivity|]);
    apply eqb_Z_true in I0, I1, I2; apply enc_custom_int64;
    first [left; assumption | right; assumption | assumption] ].
  - (* SHARED8 *) apply enc_shared8; assumption.
  - (* INT8 *) apply enc_int8; [assumption|exact L|]. rewrite <- Hv.
    apply sext_int; try reflexivity; lia.
  - (* INT16 *) apply enc_int16; [assumption|exact L|]. rewrite <- Hv.
    apply sext_int; try reflexivity; lia.
  - (* INT32 *) apply enc_int32; [assumption|exact L|]. rewrite <- Hv.
    apply sext_int; try reflexivity; lia.
  - (* INT64 *)
    destruct (read_s64 c) as [[v c1]|] eqn:R; [|discriminate]. intros H; injection H as <- <-.
    destruct (read_s64_sound _ _ _ R) as (bs & V & L & Hv).
    exists bs. split; [exact V|]. apply enc_int64; assumption.
  - (* SHARED16 *) apply enc_shared16; assumption.
  - (* SHARED32 *) apply enc_shared32; assumption.
  - (* SHARED64 *)
    destruct (read_u64 c) as [[v c1]|] eqn:R; [|discriminate]. intros H; injection H as <- <-.
    destruct (read_u64_sound _ _ _ R) as (bs & V & L & Hv).
    exists bs. split; [exact V|]. apply enc_shared64; assumption.
  - (* BLOCK32 *) unfold block_of_header. apply enc_block32; [assumption|exact L| |].
    + rewrite (land_ones_spec _ 8) by (reflexivity || lia). rewrite Hv. reflexivity.
    + rewrite lsr_spec, Hv. reflexivity.
  - (* BLOCK64 *)
    destruct (read_u64 c) as [[v c1]|] eqn:R; [|discriminate]. intros H; injection H as <- <-.
    destruct (read_u64_sound _ _ _ R) as (bs & V & L & Hv).
    exists bs. split; [exact V|]. unfold block_of_header. apply enc_block64; [assumption|exact L| | |].
    + rewrite <- Hv. pose proof (to_Z_bounded v) as Bv. rewrite wB_value in Bv. lia.
    + rewrite (land_ones_spec _ 8) by (reflexivity || lia). rewrite Hv. reflexivity.
    + rewrite lsr_spec, Hv. reflexivity.
  - (* STRING8 *)
    destruct (read_be 1 0 c) as [[len c1]|] eqn:R; [|discriminate]. intros H.
    destruct (read_be0_sound 1 _ _ _ ltac:(lia) R) as (bs & V & L & Hv).
    destruct (read_string_sound _ _ _ _ H) as (s & -> & V' & Ls).
    exists (bs ++ chunks_view s). rewrite V, V', app_assoc. split; [reflexivity|].
    apply enc_string8; [assumption|exact L|]. rewrite Ls, Hv. reflexivity.
  - (* STRING32 *)
    destruct (read_be 4 0 c) as [[len c1]|] eqn:R; [|discriminate]. intros H.
    destruct (read_be0_sound 4 _ _ _ ltac:(lia) R) as (bs & V & L & Hv).
    destruct (read_string_sound _ _ _ _ H) as (s & -> & V' & Ls).
    exists (bs ++ chunks_view s). rewrite V, V', app_assoc. split; [reflexivity|].
    apply enc_string32; [assumption|exact L|]. rewrite Ls, Hv. reflexivity.
  - (* STRING64 *)
    destruct (read_u64 c) as [[len c1]|] eqn:R; [|discriminate]. intros H.
    destruct (read_u64_sound _ _ _ R) as (bs & V & L & Hv).
    destruct (read_string_sound _ _ _ _ H) as (s & -> & V' & Ls).
    exists (bs ++ chunks_view s). rewrite V, V', app_assoc. split; [reflexivity|].
    apply enc_string64; [assumption|exact L| |].
    + rewrite <- Hv. pose proof (to_Z_bounded len) as Bl. rewrite wB_value in Bl. lia.
    + rewrite Ls, Hv. reflexivity.
  - (* DOUBLE_BIG *)
    destruct (read_bytes 8 c) as [[bs c1]|] eqn:R; [|discriminate]. intros H; injection H as <- <-.
    destruct (read_bytes_sound _ _ _ _ R) as [V L].
    exists bs. split; [exact V|]. apply enc_double_big; assumption.
  - (* DOUBLE_LITTLE *)
    destruct (read_bytes 8 c) as [[bs c1]|] eqn:R; [|discriminate]. intros H; injection H as <- <-.
    destruct (read_bytes_sound _ _ _ _ R) as [V L].
    exists bs. split; [exact V|]. apply enc_double_little; assumption.
Qed.

Lemma read_token_sound c t c' :
  read_token c = Some (t, c') ->
  exists bs, view c = bs ++ view c' /\ token_enc (abs_token t) bs.
Proof.
  unfold read_token. destruct (next c) as [[b c1]|] eqn:N; [|discriminate].
  apply next_some in N.
  assert (Bb : 0 <= to_Z b < 256).
  { pose proof (view_valid c) as W. rewrite N in W. inversion W; assumption. }
  destruct (lebP 128 b) as [L1|L1]; change (to_Z 128) with 128 in L1.
  - intros H; injection H as <- <-. exists [b]. split; [exact N|].
    apply enc_small_block; [lia| |].
    + rewrite (land_ones_spec _ 4) by (reflexivity || lia). reflexivity.
    + rewrite (land_ones_spec _ 3) by (reflexivity || lia). rewrite lsr_spec. reflexivity.
  - destruct (lebP 64 b) as [L2|L2]; change (to_Z 64) with 64 in L2.
    + intros H; injection H as <- <-. exists [b]. split; [exact N|].
      apply enc_small_int; [lia|].
      rewrite sval_small; rewrite Uint63.sub_spec, wB_value, Z.mod_small; change (to_Z 64) with 64; lia.
    + destruct (lebP 32 b) as [L3|L3]; change (to_Z 32) with 32 in L3.
      * intros H. destruct (read_string_sound _ _ _ _ H) as (s & -> & V & Ls).
        exists (b :: chunks_view s). rewrite N, V. split; [reflexivity|].
        apply enc_small_string; [lia|].
        rewrite Ls, Uint63.sub_spec, wB_value, Z.mod_small; change (to_Z 32) with 32; lia.
      * intros H. destruct (read_code_sound _ _ _ _ H) as (bs & V & E).
        exists (b :: bs). rewrite N, V. split; [reflexivity|exact E].
Qed.

(** ** The parser of the body *)

(** [enc_stack M n stack bs n']: [bs] completes the blocks of [stack], innermost first,
    the objects numbered before [n] having been seen, and [n'] after. *)
Inductive enc_stack (M : int -> option obj) : int -> list frame -> list char63 -> int -> Prop :=
| es_nil n : enc_stack M n [] [] n
| es_cons n f below ds bs1 bs2 n1 n2 :
    M (f_idx f) = Some (OBlock (f_tag f) (rev (f_acc f) ++ ds)) ->
    List.length ds = to_nat (f_left f) ->
    enc_fields M n ds bs1 n1 -> enc_stack M n1 below bs2 n2 ->
    enc_stack M n (f :: below) (bs1 ++ bs2) n2.

(** [M'] extends [M] *)
Definition extends (M M' : int -> option obj) : Prop := forall k o, M k = Some o -> M' k = Some o.

(** The objects of [h] are those numbered before [n], but for the blocks [open] being
    filled. *)
Definition domain (h : heap) (n : int) (open : list int) : Prop :=
  forall k, get h k <> None <-> (to_Z k < to_Z n /\ ~ In k open).

Lemma extends_refl M : extends M M.
Proof. intros k o H. exact H. Qed.

Lemma extends_trans M1 M2 M3 : extends M1 M2 -> extends M2 M3 -> extends M1 M3.
Proof. intros H1 H2 k o H. apply H2, H1, H. Qed.

Lemma extends_set h k o : get h k = None -> extends (aget h) (aget (set h k o)).
Proof.
  intros N j o' H. unfold aget in *. rewrite gso; [exact H|]. intros ->. rewrite N in H.
  discriminate.
Qed.

Lemma domain_none h n open k : domain h n open -> ~ to_Z k < to_Z n -> get h k = None.
Proof. intros D L. destruct (get h k) eqn:G; [|reflexivity]. exfalso. apply L, D. congruence. Qed.

Lemma domain_open_none h n open k : domain h n open -> In k open -> get h k = None.
Proof. intros D I. destruct (get h k) eqn:G; [|reflexivity]. exfalso.
  assert (Q : get h k <> None) by congruence. apply D in Q. tauto. Qed.

Lemma succ_ok (n : int) : (n + 1 =? 0)%uint63 = false -> to_Z n + 1 < wB /\ to_Z (n + 1) = to_Z n + 1.
Proof.
  intros E. pose proof (to_Z_bounded n). rewrite eqb0_spec in E. apply Z.eqb_neq in E.
  rewrite add_spec in *. change (to_Z 1) with 1 in *.
  assert (to_Z n + 1 <> wB) by (intros Q; apply E; rewrite Q, Z.mod_same; [reflexivity|]; rewrite wB_value; lia).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma domain_alloc h n open o : domain h n open -> to_Z n + 1 < wB ->
  Forall (fun k => to_Z k < to_Z n) open -> domain (set h n o) (n + 1) open.
Proof.
  intros D B F k. pose proof (to_Z_bounded n).
  rewrite add_spec, Z.mod_small by (change (to_Z 1) with 1; lia). change (to_Z 1) with 1.
  rewrite gsspec. destruct (eqbP n k) as [E|E].
  - apply to_Z_inj in E. subst k. split; [|congruence]. intros _. split; [lia|]. intros I.
    rewrite Forall_forall in F. specialize (F _ I). lia.
  - rewrite (D k). split; intros [L N]; split; auto; lia.
Qed.

Lemma domain_open h n open : domain h n open -> to_Z n + 1 < wB ->
  domain h (n + 1) (n :: open).
Proof.
  intros D B k. pose proof (to_Z_bounded n).
  rewrite add_spec, Z.mod_small by (change (to_Z 1) with 1; lia). change (to_Z 1) with 1.
  rewrite (D k). cbn [In]. split.
  - intros [L N]. split; [lia|]. intros [E|E]; [subst; lia|auto].
  - intros [L N]. split; [|tauto].
    assert (Nk : n <> k) by tauto.
    assert (to_Z k <> to_Z n) by (intros Q; apply Nk; symmetry; apply to_Z_inj, Q). lia.
Qed.

Lemma domain_close h n i open o : domain h n (i :: open) -> ~ In i open -> to_Z i < to_Z n ->
  domain (set h i o) n open.
Proof.
  intros D N L k. rewrite gsspec. destruct (eqbP i k) as [E|E].
  - apply to_Z_inj in E. subst k. split; [|congruence]. intros _. auto.
  - rewrite (D k). cbn [In]. split; intros [L' N']; split; auto.
    intros [Q|Q]; [subst; auto|auto].
Qed.

Lemma enc_stack_open M n tag size tbs rest rem nf :
  token_enc (TBlock tag size) tbs -> to_Z size <> 0 -> to_Z n + 1 < wB ->
  enc_stack M (n + 1) (mkFrame n tag [] size :: rest) rem nf ->
  exists rem1 rem2 n1, rem = rem1 ++ rem2 /\ enc_data M n (DPtr n) (tbs ++ rem1) n1 /\
    enc_stack M n1 rest rem2 nf.
Proof.
  intros T S B H. inversion H as [|? ? ? ds bs1 bs2 n1 n2 Hm Hl Hf Hs]; subst.
  cbn [f_idx f_tag f_acc f_left rev app] in *.
  exists bs1, bs2, n1. split; [reflexivity|]. split; [|assumption].
  eapply enc_d_block; eassumption.
Qed.

Lemma enc_stack_push M n n' d dbs top below rem nf :
  enc_data M n d dbs n' -> to_Z (f_left top) <> 0 ->
  enc_stack M n' (mkFrame (f_idx top) (f_tag top) (d :: f_acc top) (f_left top - 1) :: below) rem nf ->
  enc_stack M n (top :: below) (dbs ++ rem) nf.
Proof.
  intros Ed L H. inversion H as [|? ? ? ds bs1 bs2 n1 n2 Hm Hl Hf Hs]; subst.
  cbn [f_idx f_tag f_acc f_left rev] in *.
  rewrite app_assoc. apply es_cons with (ds := d :: ds) (n1 := n1).
  - rewrite <- app_assoc in Hm. exact Hm.
  - cbn [List.length]. rewrite Hl. rewrite Uint63.sub_spec, Z.mod_small; change (to_Z 1) with 1;
    pose proof (to_Z_bounded (f_left top)); lia.
  - econstructor; eassumption.
  - assumption.
Qed.

Lemma enc_stack_close M n f below rem nf :
  to_Z (f_left f) = 0 -> M (f_idx f) = Some (OBlock (f_tag f) (rev (f_acc f))) ->
  enc_stack M n below rem nf -> enc_stack M n (f :: below) rem nf.
Proof.
  intros L Hm H. apply (es_cons M n f below [] [] rem n nf).
  - rewrite app_nil_r. exact Hm.
  - cbn [List.length]. rewrite L. reflexivity.
  - constructor.
  - exact H.
Qed.

Lemma not_in_lt (n : int) l :
  Forall (fun g => to_Z (f_idx g) < to_Z n) l -> ~ In n (map f_idx l).
Proof.
  intros F I. apply in_map_iff in I as (g & E & I). rewrite Forall_forall in F.
  specialize (F g I). rewrite E in F. lia.
Qed.

(** The tokens without blocks to fill *)
Lemma token_scalar t n h d n' h' tbs open :
  token_data t n h = Some (d, n', h', None) -> token_enc (abs_token t) tbs ->
  domain h n open -> Forall (fun k => to_Z k < to_Z n) open ->
  domain h' n' open /\ to_Z n <= to_Z n' /\ extends (aget h) (aget h') /\
  forall M, extends (aget h') M -> enc_data M n d tbs n'.
Proof.
  intros E T D F.
  assert (Alloc : forall o, (if (n + 1 =? 0)%uint63 then None else Some (DPtr n, (n + 1)%uint63, set h n o, @None frame)) =
                            Some (d, n', h', None) ->
            d = DPtr n /\ domain h' n' open /\ to_Z n <= to_Z n' /\ extends (aget h) (aget h') /\
            n' = (n + 1)%uint63 /\ to_Z n + 1 < wB /\ aget h' n = Some (abs_obj o)).
  { intros o A. destruct (n + 1 =? 0)%uint63 eqn:B; [discriminate|]. injection A as <- <- <-.
    apply succ_ok in B as [B1 B2]. split; [reflexivity|]. split; [now apply domain_alloc|].
    split; [lia|]. split; [apply extends_set; eapply domain_none; [exact D|lia]|].
    split; [reflexivity|]. split; [exact B1|unfold aget; rewrite gss; reflexivity]. }
  destruct t as [i|o|tag size|s|z|z]; cbn [token_data] in E.
  - injection E as <- <- <-. split; [exact D|]. split; [lia|]. split; [apply extends_refl|].
    intros M _. now constructor.
  - destruct (andb (0 <? o) (o <=? n))%uint63 eqn:A; [|discriminate]. injection E as <- <- <-.
    apply andb_prop in A as [A1 A2]. apply ltb_spec in A1. apply leb_spec in A2.
    change (to_Z 0) with 0 in A1.
    split; [exact D|]. split; [lia|]. split; [apply extends_refl|].
    intros M _. constructor; [exact T|lia].
  - destruct (size =? 0)%uint63 eqn:S0.
    + injection E as <- <- <-. apply eqb_Z_true in S0. change (to_Z 0) with 0 in S0.
      assert (size = 0%uint63) as -> by (apply to_Z_inj; exact S0).
      split; [exact D|]. split; [lia|]. split; [apply extends_refl|].
      intros M _. now constructor.
    + destruct (n + 1 =? 0)%uint63; discriminate.
  - destruct (Alloc _ E) as (-> & D' & L & X & -> & B & G). repeat (split; [assumption|]).
    intros M XM. eapply enc_d_string; [exact T|apply XM, G|exact B].
  - destruct (Alloc _ E) as (-> & D' & L & X & -> & B & G). repeat (split; [assumption|]).
    intros M XM. eapply enc_d_double; [exact T|apply XM, G|exact B].
  - destruct (Alloc _ E) as (-> & D' & L & X & -> & B & G). repeat (split; [assumption|]).
    intros M XM. eapply enc_d_int64; [exact T|apply XM, G|exact B].
Qed.

(** The headers of blocks with fields *)
Lemma token_block t n h d n' h' ch :
  token_data t n h = Some (d, n', h', Some ch) ->
  exists tag size, t = TBlock tag size /\ to_Z size <> 0 /\ d = DPtr n /\ n' = (n + 1)%uint63 /\
    to_Z n + 1 < wB /\ to_Z (n + 1) = to_Z n + 1 /\ h' = h /\ ch = mkFrame n tag [] size.
Proof.
  intros E. destruct t as [i|o|tag size|s|z|z]; cbn [token_data] in E;
    try (destruct (n + 1 =? 0)%uint63; discriminate).
  - destruct (andb _ _); discriminate.
  - destruct (size =? 0)%uint63 eqn:S0; [discriminate|].
    destruct (n + 1 =? 0)%uint63 eqn:B; [discriminate|]. injection E as <- <- <- <-.
    apply succ_ok in B as [B1 B2]. exists tag, size.
    rewrite eqb0_spec in S0. apply Z.eqb_neq in S0. auto 10.
Qed.

Lemma close_one h n f below :
  domain h n (map f_idx (f :: below)) -> Forall (fun g => to_Z (f_idx g) < to_Z n) (f :: below) ->
  NoDup (map f_idx (f :: below)) -> to_Z (f_left f) = 0 ->
  let h1 := set h (f_idx f) (OBlock (f_tag f) (rev' (f_acc f))) in
  extends (aget h) (aget h1) /\ domain h1 n (map f_idx below) /\
  Forall (fun g => to_Z (f_idx g) < to_Z n) below /\ NoDup (map f_idx below) /\
  forall M rem nf, extends (aget h1) M -> enc_stack M n below rem nf -> enc_stack M n (f :: below) rem nf.
Proof.
  intros D F ND L h1.
  inversion ND as [|? ? NI ND']; subst; inversion F as [|? ? Ff F']; subst.
  split; [apply extends_set; eapply domain_open_none; [exact D|left; reflexivity]|].
  split; [apply domain_close; assumption|].
  split; [assumption|]. split; [assumption|].
  intros M rem nf XM Es. apply enc_stack_close; [exact L| |exact Es].
  apply XM. unfold aget, h1. rewrite gss. cbn. unfold rev'. rewrite <- rev_alt. reflexivity.
Qed.

Lemma close_spec c n h f below root :
  domain h n (map f_idx (f :: below)) -> Forall (fun g => to_Z (f_idx g) < to_Z n) (f :: below) ->
  NoDup (map f_idx (f :: below)) ->
  match close c n h f below root with
  | inl s' =>
    st_cur s' = c /\ st_next s' = n /\ st_root s' = root /\ st_stack s' <> [] /\
    domain (st_heap s') n (map f_idx (st_stack s')) /\
    Forall (fun g => to_Z (f_idx g) < to_Z n) (st_stack s') /\ NoDup (map f_idx (st_stack s')) /\
    extends (aget h) (aget (st_heap s')) /\
    forall M rem nf, extends (aget (st_heap s')) M ->
      enc_stack M n (st_stack s') rem nf -> enc_stack M n (f :: below) rem nf
  | inr (Some (d, h', n', c')) =>
    root = Some d /\ n' = n /\ c' = c /\ domain h' n [] /\ extends (aget h) (aget h') /\
    forall M, extends (aget h') M -> enc_stack M n (f :: below) [] n
  | inr None => True
  end.
Proof.
  revert h f. induction below as [|g below IH]; intros h f D F ND; cbn [close].
  all: destruct (f_left f =? 0)%uint63 eqn:L.
  2, 4: cbn [st_cur st_next st_root st_stack st_heap];
    repeat (split; [first [reflexivity|discriminate|assumption|apply extends_refl]|]); auto.
  all: apply eqb_Z_true in L; change (to_Z 0) with 0 in L.
  all: destruct (close_one _ _ _ _ D F ND L) as (X1 & D1 & F' & ND' & Close).
  all: set (h1 := set h (f_idx f) (OBlock (f_tag f) (rev' (f_acc f)))) in *.
  - destruct root as [d|]; [|exact I]. split; [reflexivity|]. do 2 (split; [reflexivity|]).
    split; [exact D1|]. split; [exact X1|]. intros M XM. apply Close; [exact XM|constructor].
  - specialize (IH h1 g D1 F' ND').
    destruct (close c n h1 g below root) as [s'|[[[[d h'] n'] c']|]].
    + destruct IH as (? & ? & ? & ? & ? & ? & ? & X & Lift).
      repeat (split; [assumption|]). split; [eapply extends_trans; eassumption|].
      intros M rem nf XM Es. apply Close; [|eapply Lift; eassumption].
      eapply extends_trans; eassumption.
    + destruct IH as (? & ? & ? & ? & X & Lift).
      repeat (split; [assumption|]). split; [eapply extends_trans; eassumption|].
      intros M XM. apply Close; [|eapply Lift; eassumption]. eapply extends_trans; eassumption.
    + exact I.
Qed.

(** The invariant of the states of the parser *)
Definition inv (s : state) : Prop :=
  domain (st_heap s) (st_next s) (map f_idx (st_stack s)) /\
  Forall (fun f => to_Z (f_idx f) < to_Z (st_next s)) (st_stack s) /\
  NoDup (map f_idx (st_stack s)) /\
  (st_root s = None -> st_stack s = []).

(** What the run from a state produces: the final heap extends the heap of the state,
    and the rest of the input completes the blocks being filled, or is the encoding of
    the root. *)
Definition post (s : state) (r : result) : Prop :=
  forall root h n rest, r = Some (root, h, n, rest) ->
  extends (aget (st_heap s)) (aget h) /\ domain h n [] /\
  exists rem, view (st_cur s) = rem ++ view rest /\
    match st_root s with
    | Some d => root = d /\ enc_stack (aget h) (st_next s) (st_stack s) rem n
    | None => enc_data (aget h) (st_next s) root rem n
    end.

Lemma Forall_lt_mono (n n' : int) l : to_Z n <= to_Z n' ->
  Forall (fun g => to_Z (f_idx g) < to_Z n) l -> Forall (fun g => to_Z (f_idx g) < to_Z n') l.
Proof. intros L F. eapply Forall_impl; [|exact F]. intros a Ha; cbv beta in Ha; lia. Qed.

Lemma Forall_idx (n : int) l :
  Forall (fun g => to_Z (f_idx g) < to_Z n) l -> Forall (fun k => to_Z k < to_Z n) (map f_idx l).
Proof. intros F. apply Forall_map. exact F. Qed.

Lemma step_sound s : inv s ->
  match step s with
  | inr r => post s r
  | inl s' => inv s' /\ forall r, post s' r -> post s r
  end.
Proof.
  intros (D & F & ND & RN). unfold step.
  destruct (read_token (st_cur s)) as [[t c]|] eqn:RT; [|intros ? ? ? ? E; discriminate].
  destruct (read_token_sound _ _ _ RT) as (tbs & V & T).
  destruct (token_data t (st_next s) (st_heap s)) as [[[[d n'] h'] child]|] eqn:TD;
    [|intros ? ? ? ? E; discriminate].
  destruct s as [cur n stack h root]; cbn [st_cur st_next st_stack st_heap st_root] in *.
  destruct stack as [|top below].
  - destruct root as [r0|]; [intros ? ? ? ? E; discriminate|].
    destruct child as [ch|].
    + destruct (token_block _ _ _ _ _ _ _ TD)
        as (tag & size & -> & S0 & -> & -> & B & B' & -> & ->).
      split.
      * unfold inv; cbn [st_cur st_next st_stack st_heap st_root map]. split; [now apply domain_open|].
        split; [constructor; [cbn [f_idx]; lia|constructor]|].
        split; [constructor; [intros []|constructor]|]. discriminate.
      * intros r P root hf nf rest E. destruct (P _ _ _ _ E) as (X & Dm & rem & V' & -> & Es).
        cbn [st_cur st_next st_stack st_heap st_root] in *.
        destruct (enc_stack_open _ _ _ _ _ _ _ _ T S0 B Es) as (rem1 & rem2 & n1 & -> & Ed & Es2).
        inversion Es2; subst. split; [exact X|]. split; [exact Dm|].
        exists (tbs ++ rem1). rewrite V, V', !app_nil_r. split; [|exact Ed].
        rewrite app_assoc. reflexivity.
    + intros root hf nf rest E. injection E as <- <- <- <-.
      destruct (token_scalar _ _ _ _ _ _ tbs [] TD T D (Forall_nil _)) as (Dm & L & X & Ed).
      split; [exact X|]. split; [exact Dm|]. exists tbs. split; [exact V|].
      apply Ed, extends_refl.
  - destruct root as [r0|]; [|discriminate (RN eq_refl)].
    destruct (f_left top =? 0)%uint63 eqn:L0; [intros ? ? ? ? E; discriminate|].
    rewrite eqb0_spec in L0. apply Z.eqb_neq in L0.
    set (top' := mkFrame (f_idx top) (f_tag top) (d :: f_acc top) (f_left top - 1)).
    destruct child as [ch|].
    + destruct (token_block _ _ _ _ _ _ _ TD)
        as (tag & size & -> & S0 & -> & -> & B & B' & -> & ->).
      split.
      * unfold inv; cbn [st_cur st_next st_stack st_heap st_root map]. split.
        { cbn [f_idx]. apply domain_open; [exact D|exact B]. }
        split.
        { constructor; [cbn [f_idx]; lia|]. apply (Forall_lt_mono n); [lia|].
          inversion F; constructor; assumption. }
        split; [|discriminate].
        constructor; [|exact ND].
        assert (NI : ~ In n (map f_idx (top :: below))) by (apply not_in_lt; exact F). exact NI.
      * intros r P root hf nf rest E. destruct (P _ _ _ _ E) as (X & Dm & rem & V' & <- & Es).
        cbn [st_cur st_next st_stack st_heap st_root] in *.
        destruct (enc_stack_open _ _ _ _ _ _ _ _ T S0 B Es) as (rem1 & rem2 & n1 & -> & Ed & Es2).
        split; [exact X|]. split; [exact Dm|].
        exists ((tbs ++ rem1) ++ rem2). rewrite V, V', !app_assoc. split; [reflexivity|].
        split; [reflexivity|]. eapply enc_stack_push; [exact Ed|exact L0|exact Es2].
    + destruct (token_scalar _ _ _ _ _ _ tbs (map f_idx (top :: below)) TD T D (Forall_idx _ _ F))
        as (Dm & L & X & Ed).
      assert (F' : Forall (fun g => to_Z (f_idx g) < to_Z n') (top' :: below))
        by (apply (Forall_lt_mono n); [exact L|]; inversion F; constructor; assumption).
      pose proof (close_spec c n' h' top' below (Some r0) Dm F' ND) as CS.
      destruct (close c n' h' top' below (Some r0)) as [s'|[[[[d' h''] n''] c']|]].
      * destruct CS as (Ec & En & Er & Ns & D' & F'' & ND' & X' & Lift).
        split; [unfold inv; rewrite En; split; [exact D'|]; split; [exact F''|]; split; [exact ND'|congruence]|].
        intros r P root hf nf rest E. destruct (P _ _ _ _ E) as (Xf & Dm' & rem & V' & Rs).
        rewrite Er in Rs. destruct Rs as [<- Es]. rewrite En in Es.
        split; [eapply extends_trans; [exact X|]; eapply extends_trans; eassumption|].
        split; [exact Dm'|]. exists (tbs ++ rem). cbn [st_cur st_next st_stack st_heap st_root].
        rewrite V, <- Ec, V', app_assoc.
        split; [reflexivity|]. split; [reflexivity|].
        eapply enc_stack_push; [apply Ed; eapply extends_trans; eassumption|exact L0|].
        apply Lift; assumption.
      * destruct CS as (Er & -> & -> & D' & X' & Lift). injection Er as <-.
        intros root hf nf rest E. injection E as <- <- <- <-.
        split; [eapply extends_trans; eassumption|]. split; [exact D'|].
        exists (tbs ++ []). cbn [st_cur st_next st_stack st_heap st_root].
        split; [rewrite app_nil_r; exact V|]. split; [reflexivity|].
        eapply enc_stack_push; [apply Ed; exact X'|exact L0|]. apply Lift, extends_refl.
      * intros ? ? ? ? E; discriminate.
Qed.

Lemma run_sound s : inv s -> post s (run step measure step_decreases s).
Proof.
  revert s. apply (run_ind step measure step_decreases (fun s r => inv s -> post s r)).
  - intros s r E I. pose proof (step_sound s I) as H. rewrite E in H. exact H.
  - intros s s' E IH I. pose proof (step_sound s I) as H. rewrite E in H.
    destruct H as [I' P]. apply P, IH, I'.
Qed.

Lemma aget_some h k : aget h k <> None <-> get h k <> None.
Proof. unfold aget. destruct (get h k); cbn; split; congruence. Qed.

(** The parser of the body is sound: it reads the encoding of the root, which numbers all
    the objects of the heap. *)
Theorem parse_body_sound c root h n rest :
  parse_body c = Some (root, h, n, rest) ->
  exists bs, view c = bs ++ view rest /\ enc_data (aget h) 0 root bs n /\
    forall k, aget h k <> None <-> to_Z k < to_Z n.
Proof.
  intros E.
  assert (I : inv (init c)).
  { split; [|split; [constructor|split; [constructor|reflexivity]]].
    intros k. cbn [st_heap st_next st_stack map init]. rewrite gempty.
    pose proof (to_Z_bounded k). change (to_Z 0) with 0. split; [congruence|lia]. }
  destruct (run_sound _ I _ _ _ _ E) as (_ & Dm & bs & V & Ed).
  exists bs. split; [exact V|]. split; [exact Ed|].
  intros k. rewrite aget_some, (Dm k). cbn [In]. tauto.
Qed.

(** ** The header, and the whole value *)

Lemma parse_header_sound c len nobj c' :
  parse_header c = Some (len, nobj, c') ->
  exists hbs, view c = hbs ++ view c' /\ header_enc (to_Z len) (to_Z nobj) hbs.
Proof.
  unfold parse_header.
  destruct (read_be 4 0 c) as [[m c1]|] eqn:R1; [|discriminate].
  destruct (read_be0_sound 4 _ _ _ ltac:(lia) R1) as (bm & V1 & L1 & H1).
  destruct (m =? 0x8495A6BE)%uint63 eqn:E1.
  - apply eqb_Z_true in E1.
    destruct (read_be 4 0 c1) as [[l c2]|] eqn:R2; [|discriminate].
    destruct (read_be0_sound 4 _ _ _ ltac:(lia) R2) as (bl & V2 & L2 & H2).
    destruct (read_be 4 0 c2) as [[o c3]|] eqn:R3; [|discriminate].
    destruct (read_be0_sound 4 _ _ _ ltac:(lia) R3) as (bo & V3 & L3 & H3).
    destruct (read_bytes 8 c3) as [[bs c4]|] eqn:R4; [|discriminate].
    destruct (read_bytes_sound _ _ _ _ R4) as [V4 L4].
    intros E; injection E as <- <- <-.
    exists (bm ++ bl ++ bo ++ bs). rewrite V1, V2, V3, V4, !app_assoc. split; [reflexivity|].
    left. exists bm, bl, bo, (firstn 4 bs), (skipn 4 bs).
    rewrite firstn_skipn, !app_assoc. split; [reflexivity|].
    rewrite length_firstn, length_skipn, L4. cbn [Nat.min Nat.sub].
    repeat split; try assumption; try reflexivity; try (symmetry; assumption).
    rewrite <- H1, E1. reflexivity.
  - destruct (m =? 0x8495A6BF)%uint63 eqn:E2; [|discriminate]. apply eqb_Z_true in E2.
    destruct (read_bytes 4 c1) as [[br c2]|] eqn:R2; [|discriminate].
    destruct (read_bytes_sound _ _ _ _ R2) as [V2 L2].
    destruct (read_u64 c2) as [[l c3]|] eqn:R3; [|discriminate].
    destruct (read_u64_sound _ _ _ R3) as (bl & V3 & L3 & H3).
    destruct (read_u64 c3) as [[o c4]|] eqn:R4; [|discriminate].
    destruct (read_u64_sound _ _ _ R4) as (bo & V4 & L4 & H4).
    destruct (read_bytes 8 c4) as [[bs c5]|] eqn:R5; [|discriminate].
    destruct (read_bytes_sound _ _ _ _ R5) as [V5 L5].
    intros E; injection E as <- <- <-.
    exists (bm ++ br ++ bl ++ bo ++ bs). rewrite V1, V2, V3, V4, V5, !app_assoc.
    split; [reflexivity|].
    right. exists bm, br, bl, bo, bs. rewrite !app_assoc. split; [reflexivity|].
    repeat split; try assumption; try (symmetry; assumption).
    rewrite <- H1, E2. reflexivity.
Qed.

Lemma is_empty_spec c : is_empty c = true -> view c = [].
Proof.
  unfold is_empty. pose proof (next_spec c) as N.
  destruct (next c) as [[? ?]|]; [discriminate|]. intros _. exact N.
Qed.

(** The parser is sound: when it succeeds, the input is the marshalling of the value
    it returns. *)
Theorem parse_sound c root h n :
  parse c = Some (root, h, n) -> encodes (aget h) root (view c).
Proof.
  unfold parse.
  destruct (parse_header c) as [[[len nobj] c1]|] eqn:PH; [|discriminate].
  destruct (parse_header_sound _ _ _ _ PH) as (hbs & V & Hh).
  pose proof (split_spec len c1) as SP.
  destruct (split len c1) as [[body after]|]; [|discriminate].
  destruct SP as (Vb & Va & Lb).
  destruct (is_empty after) eqn:EA; [|discriminate].
  destruct (parse_body body) as [[[[root' h'] n'] rest]|] eqn:PB; [|discriminate].
  destruct (andb (n' =? nobj)%uint63 (is_empty rest)) eqn:A; [|discriminate].
  intros E; injection E as <- <- <-.
  apply andb_prop in A as [A1 A2]. apply eqb_Z_true, to_Z_inj in A1. subst nobj.
  destruct (parse_body_sound _ _ _ _ _ PB) as (bs & Vbody & Ed & Dom).
  rewrite (is_empty_spec _ A2), app_nil_r in Vbody. subst bs.
  apply is_empty_spec in EA. rewrite EA in Va.
  assert (Vc1 : view c1 = view body).
  { rewrite <- (firstn_skipn (to_nat len) (view c1)), <- Vb, <- Va. apply app_nil_r. }
  exists hbs, (view body), n'. split; [rewrite V, Vc1; reflexivity|].
  split; [|split; assumption].
  replace (Z.of_nat (List.length (view body))) with (to_Z len); [exact Hh|].
  rewrite Vb, length_firstn, Nat.min_l by exact Lb. rewrite Z2Nat.id; [reflexivity|].
  apply to_Z_bounded.
Qed.

(** The objects of the heap are numbered from [0] to [n - 1]. *)
Lemma parse_domain c root h n :
  parse c = Some (root, h, n) -> forall k, aget h k <> None <-> (to_Z k < to_Z n)%Z.
Proof.
  unfold parse.
  destruct (parse_header c) as [[[len nobj] c1]|]; [|discriminate].
  destruct (split len c1) as [[body after]|]; [|discriminate].
  destruct (is_empty after); [|discriminate].
  destruct (parse_body body) as [[[[root' h'] n'] rest]|] eqn:PB; [|discriminate].
  destruct (andb (n' =? nobj)%uint63 (is_empty rest)); [|discriminate].
  intros E; injection E as <- <- <-.
  destruct (parse_body_sound _ _ _ _ _ PB) as (bs & Vbody & Ed & Dom). exact Dom.
Qed.
