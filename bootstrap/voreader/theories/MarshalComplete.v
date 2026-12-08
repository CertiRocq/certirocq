(** * Completeness of the parser of marshalled values

    The parser accepts every marshalling of a value (see [encodes] in Marshal.v), and
    returns its root and its heap. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal MarshalCorrect.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Bytes *)

Lemma next_complete c b r : view c = b :: r -> exists c', next c = Some (b, c') /\ view c' = r.
Proof.
  intros V. pose proof (next_spec c) as N. destruct (next c) as [[b' c']|].
  - rewrite V in N. injection N as E1 E2. subst. exists c'. split; reflexivity.
  - rewrite V in N. discriminate.
Qed.

Lemma app_same_length {A} (a a' b b' : list A) :
  List.length a = List.length a' -> a ++ b = a' ++ b' -> a = a' /\ b = b'.
Proof.
  revert a'. induction a as [|x a IH]; intros [|x' a'] L E; try discriminate; auto.
  injection E as -> E. destruct (IH a') as [-> ->]; auto.
Qed.

Lemma read_be_complete k acc c bs r :
  List.length bs = k -> view c = bs ++ r ->
  exists v c', read_be k acc c = Some (v, c') /\ view c' = r /\
    to_Z v = (to_Z acc * 256 ^ Z.of_nat k + be bs) mod wB.
Proof.
  intros L V. destruct (read_be k acc c) as [[v c']|] eqn:R.
  - destruct (read_be_sound _ _ _ _ _ R) as (bs' & V' & L' & Hv).
    rewrite V in V'. apply app_same_length in V'; [|congruence]. destruct V' as [E1 E2]. subst bs' r.
    exists v, c'. auto.
  - exfalso. revert acc c bs r L V R. induction k as [|k IH]; intros acc c bs r L V R; [discriminate|].
    destruct bs as [|b bs]; [discriminate|]. cbn [read_be] in R.
    destruct (next_complete c b (bs ++ r) V) as (c1 & N & V1). rewrite N in R.
    eapply IH; [|exact V1|exact R]. cbn in L. lia.
Qed.

Lemma read_be0_complete k c bs r :
  (k <= 7)%nat -> List.length bs = k -> view c = bs ++ r ->
  exists v c', read_be k 0 c = Some (v, c') /\ view c' = r /\ to_Z v = be bs.
Proof.
  intros Hk L V. destruct (read_be_complete k 0 c bs r L V) as (v & c' & R & V' & _).
  destruct (read_be0_sound _ _ _ _ Hk R) as (bs' & V'' & L' & Hv).
  rewrite V, V' in V''. apply app_inv_tail in V''. subst bs'. eauto.
Qed.

Lemma read_bytes_complete k c bs r :
  List.length bs = k -> view c = bs ++ r ->
  exists c', read_bytes k c = Some (bs, c') /\ view c' = r.
Proof.
  revert c bs. induction k as [|k IH]; intros c bs L V.
  - destruct bs; [|discriminate]. exists c. split; [reflexivity|exact V].
  - destruct bs as [|b bs]; [discriminate|]. cbn [read_bytes].
    destruct (next_complete c b (bs ++ r) V) as (c1 & N & V1). rewrite N.
    destruct (IH c1 bs) as (c2 & R & V2); [cbn in L; lia|exact V1|].
    rewrite R. exists c2. split; [reflexivity|exact V2].
Qed.

Lemma valid_cons_bound c b r : view c = b :: r -> 0 <= to_Z b < 256.
Proof. intros V. pose proof (view_valid c) as W. rewrite V in W. inversion W. assumption. Qed.

Lemma read_u64_complete c bs r :
  List.length bs = 8%nat -> be bs < 2 ^ 63 -> view c = bs ++ r ->
  exists v c', read_u64 c = Some (v, c') /\ view c' = r /\ to_Z v = be bs.
Proof.
  intros L B V. destruct bs as [|hi lo]; [discriminate|]. cbn in L.
  destruct (next_complete c hi (lo ++ r) V) as (c1 & N & V1).
  pose proof (valid_cons_bound _ _ _ V) as Bh.
  assert (Vlo : valid_bytes lo).
  { pose proof (view_valid c) as W. rewrite V in W. inversion W; subst.
    apply valid_bytes_app in H2. apply H2. }
  pose proof (be_bound lo Vlo) as Blo. rewrite be_cons in B.
  replace (Z.of_nat (List.length lo)) with 7 in * by lia.
  change (256 ^ 7) with (2 ^ 56) in *.
  unfold read_u64. rewrite N.
  destruct (ltbP hi 128) as [Hhi|Hhi]; change (to_Z 128) with 128 in Hhi; [|lia].
  destruct (read_be_complete 7 hi c1 lo r ltac:(lia) V1) as (v & c' & R & V' & Hv).
  exists v, c'. split; [exact R|]. split; [exact V'|].
  rewrite Hv, be_cons. replace (Z.of_nat (List.length lo)) with 7 by lia.
  change (256 ^ Z.of_nat 7) with (2 ^ 56). change (256 ^ 7) with (2 ^ 56).
  rewrite Z.mod_small; [reflexivity|]. rewrite wB_value. lia.
Qed.

Lemma read_s64_complete c bs r :
  List.length bs = 8%nat -> - 2 ^ 62 <= sext 64 (be bs) < 2 ^ 62 -> view c = bs ++ r ->
  exists v c', read_s64 c = Some (v, c') /\ view c' = r /\ sval v = sext 64 (be bs).
Proof.
  intros L B V. destruct bs as [|hi lo]; [discriminate|]. cbn in L.
  destruct (next_complete c hi (lo ++ r) V) as (c1 & N & V1).
  pose proof (valid_cons_bound _ _ _ V) as Bh.
  assert (Vlo : valid_bytes lo).
  { pose proof (view_valid c) as W. rewrite V in W. inversion W; subst.
    apply valid_bytes_app in H2. apply H2. }
  pose proof (be_bound lo Vlo) as Blo. rewrite be_cons in B.
  replace (Z.of_nat (List.length lo)) with 7 in * by lia.
  change (256 ^ 7) with (2 ^ 56) in *.
  assert (Ok : (orb (hi <? 64) (192 <=? hi))%uint63 = true).
  { unfold sext in B. destruct (Z.ltb_spec (to_Z hi * 2 ^ 56 + be lo) (2 ^ (64 - 1))).
    - apply orb_true_iff. left. apply Uint63.ltb_spec. change (to_Z 64) with 64. lia.
    - apply orb_true_iff. right. apply Uint63.leb_spec. change (to_Z 192) with 192. lia. }
  unfold read_s64. rewrite N, Ok.
  destruct (read_be_complete 7 hi c1 lo r ltac:(lia) V1) as (v & c' & R & V' & Hv).
  exists v, c'. split; [exact R|]. split; [exact V'|].
  destruct (read_s64_sound c v c') as (bs' & V'' & L' & Hs).
  { unfold read_s64. rewrite N, Ok. exact R. }
  rewrite V, V' in V''. apply app_inv_tail in V''. rewrite V''. exact Hs.
Qed.

Lemma read_string_complete len c s r :
  to_Z len = Z.of_nat (List.length s) -> view c = s ++ r ->
  exists ss c', read_string len c = Some (TString ss, c') /\ chunks_view ss = s /\ view c' = r.
Proof.
  intros L V. unfold read_string. pose proof (take_chunks_spec len c) as T.
  destruct (take_chunks len c) as [[ss c']|].
  - destruct T as (T1 & T2 & _). rewrite V in T1, T2.
    replace (to_nat len) with (List.length s) in T1, T2 by lia.
    rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all in T1.
    rewrite skipn_app, Nat.sub_diag, skipn_O, skipn_all in T2.
    exists ss, c'. auto.
  - exfalso. rewrite V, length_app in T. lia.
Qed.

(** [sval] is injective *)
Lemma sval_inj i j : sval i = sval j -> i = j.
Proof.
  intros E. apply to_Z_inj. pose proof (to_Z_bounded i). pose proof (to_Z_bounded j).
  unfold sval, sext in E. rewrite wB_value in *.
  destruct (Z.ltb_spec (to_Z i) (2 ^ (63 - 1))), (Z.ltb_spec (to_Z j) (2 ^ (63 - 1))); lia.
Qed.

(** ** Tokens *)

(* The readers of bytes are used through their specifications *)
Local Arguments read_be : simpl never.
Local Arguments read_bytes : simpl never.
Local Arguments read_u64 : simpl never.
Local Arguments read_s64 : simpl never.
Local Arguments read_string : simpl never.
Local Arguments next : simpl never.

(** [b] is the byte [z] *)
Ltac lit H :=
  match type of H with
  | to_Z ?b = ?z =>
    let i := eval vm_compute in (of_Z z) in
    assert (b = i) by (apply to_Z_inj; rewrite H; reflexivity); subst b
  end.

Lemma sub_small (a b : int) : to_Z b <= to_Z a -> to_Z (a - b)%uint63 = to_Z a - to_Z b.
Proof.
  intros H. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b).
  rewrite Uint63.sub_spec, Z.mod_small; [reflexivity|]. rewrite wB_value in *. lia.
Qed.

(** The code of a token, then [bs] *)
Ltac code_start V :=
  match type of V with
  | view ?c = (?b :: ?bs) ++ ?r =>
    let c1 := fresh "c1" in let N := fresh "N" in let V1 := fresh "V1" in
    destruct (next_complete c b (bs ++ r) V) as (c1 & N & V1);
    unfold read_token; rewrite N; simpl; unfold read_code; simpl
  end.

Lemma be_bound_view c bs r : view c = bs ++ r -> 0 <= be bs < 256 ^ Z.of_nat (List.length bs).
Proof.
  intros V. apply be_bound. pose proof (view_valid c) as W. rewrite V in W.
  apply valid_bytes_app in W. apply W.
Qed.

Lemma sval_bound i : - 2 ^ 62 <= sval i < 2 ^ 62.
Proof.
  pose proof (to_Z_bounded i). rewrite wB_value in H. unfold sval, sext.
  destruct (Z.ltb_spec (to_Z i) (2 ^ (63 - 1))); lia.
Qed.

(** The integer, the offset and the header readers *)
Ltac int_case k :=
  match goal with
  | V1 : view ?c1 = ?bs ++ ?r, L : List.length ?bs = _ |- _ =>
    let v := fresh "v" in let c' := fresh "c'" in let R := fresh "R" in
    let V' := fresh "V'" in let Hv := fresh "Hv" in let Bb := fresh "Bb" in
    destruct (read_be0_complete k c1 bs r ltac:(lia) L V1) as (v & c' & R & V' & Hv);
    rewrite R; simpl; eexists; exists c'; split; [reflexivity|]; split; [|exact V'];
    cbn [abs_token];
    pose proof (be_bound_view _ _ _ V1) as Bb; rewrite L in Bb;
    let p := eval vm_compute in (256 ^ Z.of_nat k) in change (256 ^ Z.of_nat k) with p in Bb
  end.

(** A string of [len] bytes; leaves the goal on [len] *)
Ltac str_case len V :=
  let ss := fresh "ss" in let c' := fresh "c'" in let RS := fresh "RS" in
  let Hs := fresh "Hs" in let V' := fresh "V'" in
  let Hl := fresh "Hl" in
  match type of V with
  | view _ = ?s ++ _ =>
    assert (Hl : to_Z len = Z.of_nat (List.length s));
    [|destruct (read_string_complete len _ s _ Hl V) as (ss & c' & RS & Hs & V');
      rewrite RS; exists (TString ss), c'; split; [reflexivity|];
      split; [cbn [abs_token]; rewrite Hs; reflexivity|exact V']]
  end.

(** The parser reads a token whose strings are those of [st] *)
Lemma read_token_complete st tbs c r :
  token_enc st tbs -> view c = tbs ++ r ->
  exists t c', read_token c = Some (t, c') /\ abs_token t = st /\ view c' = r.
Proof.
  intros T V.
  destruct T as
    [ i b Bb Hi
    | i b bs Hb L Hv | i b bs Hb L Hv | i b bs Hb L Hv | i b bs Hb L Hv
    | o b bs Hb L Hv | o b bs Hb L Hv | o b bs Hb L Hv | o b bs Hb L Hv
    | t n b Bb Ht Hn
    | t n b bs Hb L Ht Hn | t n b bs Hb L B Ht Hn
    | s b Bb Ls
    | s b bs Hb L Ls | s b bs Hb L Ls | s b bs Hb L B Ls
    | b bs Hb L | b bs Hb L
    | b i0 i1 i2 bs Hb H0 H1 H2 L ]; unfold byte in *;
    try (destruct Hb as [Hb|Hb]; lit Hb; lit H0; lit H1; lit H2); try lit Hb.
  - (* small int *)
    destruct (next_complete c b r V) as (c1 & N & V1). unfold read_token. rewrite N.
    destruct (lebP 128 b) as [Lb|Lb]; change (to_Z 128) with 128 in Lb; [lia|].
    destruct (lebP 64 b) as [Lb'|Lb']; change (to_Z 64) with 64 in Lb'; [|lia].
    eexists; exists c1; split; [reflexivity|]; split; [|exact V1]; cbn [abs_token]. f_equal. apply sval_inj.
    rewrite Hi, sval_small; rewrite sub_small; change (to_Z 64) with 64; lia.
  - (* INT8 *) code_start V. int_case 1%nat. f_equal. apply sval_inj. rewrite Hv, <- Hv0.
    unfold sext8. apply sext_int; try reflexivity; lia.
  - (* INT16 *) code_start V. int_case 2%nat. f_equal. apply sval_inj. rewrite Hv, <- Hv0.
    unfold sext16. apply sext_int; try reflexivity; lia.
  - (* INT32 *) code_start V. int_case 4%nat. f_equal. apply sval_inj. rewrite Hv, <- Hv0.
    unfold sext32. apply sext_int; try reflexivity; lia.
  - (* INT64 *) code_start V. pose proof (sval_bound i) as Bi. rewrite Hv in Bi.
    destruct (read_s64_complete c1 bs r L Bi V1) as (v & c' & R & V' & Hv').
    rewrite R. simpl. eexists; exists c'; split; [reflexivity|]; split; [|exact V']; cbn [abs_token]. f_equal. apply sval_inj. congruence.
  - (* SHARED8 *) code_start V. int_case 1%nat. f_equal. apply to_Z_inj. congruence.
  - (* SHARED16 *) code_start V. int_case 2%nat. f_equal. apply to_Z_inj. congruence.
  - (* SHARED32 *) code_start V. int_case 4%nat. f_equal. apply to_Z_inj. congruence.
  - (* SHARED64 *) code_start V. pose proof (to_Z_bounded o) as Bo. rewrite wB_value in Bo.
    destruct (read_u64_complete c1 bs r L ltac:(lia) V1) as (v & c' & R & V' & Hv').
    rewrite R. simpl. eexists; exists c'; split; [reflexivity|]; split; [|exact V']; cbn [abs_token]. f_equal. apply to_Z_inj. congruence.
  - (* small block *)
    destruct (next_complete c b r V) as (c1 & N & V1). unfold read_token. rewrite N.
    destruct (lebP 128 b) as [Lb|Lb]; change (to_Z 128) with 128 in Lb; [|lia].
    eexists; exists c1; split; [reflexivity|]; split; [|exact V1]; cbn [abs_token].
    f_equal; apply to_Z_inj.
    + rewrite (land_ones_spec _ 4) by (reflexivity || lia). rewrite Ht. reflexivity.
    + rewrite (land_ones_spec _ 3) by (reflexivity || lia). rewrite lsr_spec, Hn. reflexivity.
  - (* BLOCK32 *) code_start V. int_case 4%nat. unfold block_of_header. cbn [abs_token].
    f_equal; apply to_Z_inj.
    + rewrite (land_ones_spec _ 8) by (reflexivity || lia). rewrite Ht, Hv. reflexivity.
    + rewrite lsr_spec, Hn, Hv. reflexivity.
  - (* BLOCK64 *) code_start V.
    destruct (read_u64_complete c1 bs r L B V1) as (v & c' & R & V' & Hv).
    rewrite R. simpl. eexists; exists c'; split; [reflexivity|]; split; [|exact V'].
    unfold block_of_header. cbn [abs_token]. f_equal; apply to_Z_inj.
    + rewrite (land_ones_spec _ 8) by (reflexivity || lia). rewrite Ht, Hv. reflexivity.
    + rewrite lsr_spec, Hn, Hv. reflexivity.
  - (* small string *)
    destruct (next_complete c b (s ++ r) V) as (c1 & N & V1). unfold read_token. rewrite N.
    destruct (lebP 128 b) as [Lb|Lb]; change (to_Z 128) with 128 in Lb; [lia|].
    destruct (lebP 64 b) as [Lb'|Lb']; change (to_Z 64) with 64 in Lb'; [lia|].
    destruct (lebP 32 b) as [Lb''|Lb'']; change (to_Z 32) with 32 in Lb''; [|lia].
    str_case (b - 32)%uint63 V1. rewrite sub_small; change (to_Z 32) with 32; lia.
  - (* STRING8 *) code_start V. rewrite <- app_assoc in V1.
    destruct (read_be0_complete 1 c1 bs (s ++ r) ltac:(lia) L V1) as (v & c2 & R & V2 & Hv).
    rewrite R. simpl. str_case v V2. lia.
  - (* STRING32 *) code_start V. rewrite <- app_assoc in V1.
    destruct (read_be0_complete 4 c1 bs (s ++ r) ltac:(lia) L V1) as (v & c2 & R & V2 & Hv).
    rewrite R. simpl. str_case v V2. lia.
  - (* STRING64 *) code_start V. rewrite <- app_assoc in V1.
    destruct (read_u64_complete c1 bs (s ++ r) L B V1) as (v & c2 & R & V2 & Hv).
    rewrite R. simpl. str_case v V2. lia.
  - (* DOUBLE_BIG *) code_start V. destruct (read_bytes_complete 8 c1 bs r L V1) as (c' & R & V').
    rewrite R. simpl. eexists; exists c'; split; [reflexivity|]; split; [reflexivity|exact V'].
  - (* DOUBLE_LITTLE *) code_start V. destruct (read_bytes_complete 8 c1 bs r L V1) as (c' & R & V').
    rewrite R. simpl. eexists; exists c'; split; [reflexivity|]; split; [reflexivity|exact V'].
  - (* CUSTOM *) code_start V.
    destruct (read_bytes_complete 3 c1 [95; 106; 0]%uint63 (bs ++ r) eq_refl V1) as (c2 & R & V2).
    rewrite R; simpl.
    destruct (read_bytes_complete 8 c2 bs r L V2) as (c3 & R' & V3).
    rewrite R'; simpl; eexists; exists c3; split; [reflexivity|]; split; [reflexivity|exact V3].
  - (* CUSTOM_FIXED *) code_start V.
    destruct (read_bytes_complete 3 c1 [95; 106; 0]%uint63 (bs ++ r) eq_refl V1) as (c2 & R & V2).
    rewrite R; simpl.
    destruct (read_bytes_complete 8 c2 bs r L V2) as (c3 & R' & V3).
    rewrite R'; simpl; eexists; exists c3; split; [reflexivity|]; split; [reflexivity|exact V3].
Qed.

(** ** The parser of the body *)

Lemma succ_ne (n : int) : to_Z n + 1 < wB -> (n + 1 =? 0)%uint63 = false.
Proof.
  intros B. pose proof (to_Z_bounded n). rewrite eqb0_spec. apply Z.eqb_neq.
  rewrite add_spec, Z.mod_small; change (to_Z 1) with 1; lia.
Qed.

Lemma aget_set h k o j :
  aget (set h k o) j = if (k =? j)%uint63 then Some (abs_obj o) else aget h j.
Proof. unfold aget. rewrite gsspec. destruct (k =? j)%uint63; reflexivity. Qed.

Lemma extends_set_M h M k o : extends (aget h) M -> M k = Some (abs_obj o) ->
  extends (aget (set h k o)) M.
Proof.
  intros X Mk j o' G. rewrite aget_set in G.
  destruct (k =? j)%uint63 eqn:E.
  - apply eqb_Z_true, to_Z_inj in E. subst j. injection G as <-. exact Mk.
  - apply X, G.
Qed.

(** The first token of the encoding of a data *)
Lemma data_token M n d bs n' c r h :
  enc_data M n d bs n' -> view c = bs ++ r -> extends (aget h) M ->
  (exists t c1 h', read_token c = Some (t, c1) /\ token_data t n h = Some (d, n', h', None) /\
     view c1 = r /\ extends (aget h') M) \/
  (exists tag size fs fbs c1, d = DPtr n /\ read_token c = Some (TBlock tag size, c1) /\
     token_data (TBlock tag size) n h = Some (DPtr n, (n + 1)%uint63, h, Some (mkFrame n tag [] size)) /\
     view c1 = fbs ++ r /\ enc_fields M (n + 1) fs fbs n' /\ M n = Some (OBlock tag fs) /\
     List.length fs = to_nat size /\ to_Z size <> 0 /\ to_Z n + 1 < wB).
Proof.
  intros E V X.
  destruct E as [n i tbs T | n tag tbs T | n o tbs T B | n s tbs T Mn B | n z tbs T Mn B
                 | n z tbs T Mn B | n tag size fs hbs fbs n' T S Mn L B F].
  7: right; rewrite <- app_assoc in V.
  all: destruct (read_token_complete _ _ _ _ T V) as (t & c1 & RT & At & V1).
  all: destruct t as [i'|o'|tag' size'|ss|z'|z']; cbn [abs_token] in At; try discriminate At.
  all: injection At as ?; subst.
  1-6: left; eexists _, c1, _; split; [exact RT|]; split; [cbn [token_data]|split; [first [exact V1|reflexivity]|]].
  - reflexivity.
  - apply X.
  - reflexivity.
  - apply X.
  - match goal with
    | |- context [andb (0 <? ?x)%uint63 (?x <=? n)%uint63] =>
      replace (andb (0 <? x) (x <=? n))%uint63 with true; [reflexivity|];
      symmetry; apply andb_true_iff; split; [apply ltb_spec|apply leb_spec];
      change (to_Z 0) with 0; lia
    end.
  - apply X.
  - rewrite succ_ne by exact B. reflexivity.
  - apply extends_set_M; assumption.
  - rewrite succ_ne by exact B. reflexivity.
  - apply extends_set_M; assumption.
  - rewrite succ_ne by exact B. reflexivity.
  - apply extends_set_M; assumption.
  - exists tag, size, fs, fbs, c1. split; [reflexivity|]. split; [exact RT|].
    split; [|auto 10]. cbn [token_data].
    replace (size =? 0)%uint63 with false by (symmetry; rewrite eqb0_spec; apply Z.eqb_neq; exact S).
    rewrite succ_ne by exact B. reflexivity.
Qed.

Definition top_open (st : list frame) : Prop :=
  match st with [] => True | f :: _ => to_Z (f_left f) <> 0 end.

(** A state from which the parser reads the rest of the encoding of [root] in [M], whose
    objects are numbered before [nf], and stops before [rest] *)
Definition pre M root nf rest (s : state) : Prop :=
  inv s /\ extends (aget (st_heap s)) M /\ top_open (st_stack s) /\
  exists rem, view (st_cur s) = rem ++ rest /\
    match st_root s with
    | Some d => root = d /\ st_stack s <> [] /\ enc_stack M (st_next s) (st_stack s) rem nf
    | None => enc_data M (st_next s) root rem nf
    end.

(** The parser returns [root], a heap that agrees with [M] and numbers the objects before
    [nf], and the rest of the input *)
Definition done M root nf rest (r : result) : Prop :=
  exists h c', r = Some (root, h, nf, c') /\ view c' = rest /\ extends (aget h) M /\ domain h nf [].

Lemma close_complete M root nf rest c n h f below rem :
  domain h n (map f_idx (f :: below)) -> Forall (fun g => to_Z (f_idx g) < to_Z n) (f :: below) ->
  NoDup (map f_idx (f :: below)) -> extends (aget h) M ->
  enc_stack M n (f :: below) rem nf -> view c = rem ++ rest ->
  match close c n h f below (Some root) with
  | inl s' => pre M root nf rest s'
  | inr r => done M root nf rest r
  end.
Proof.
  revert h f rem. induction below as [|g below IH]; intros h f rem D F ND X Es V; cbn [close].
  all: destruct (f_left f =? 0)%uint63 eqn:L.
  2, 4: rewrite eqb0_spec in L; apply Z.eqb_neq in L;
    split; [split; [exact D|split; [exact F|split; [exact ND|discriminate]]]|];
    split; [exact X|]; split; [exact L|]; exists rem; split; [exact V|];
    split; [reflexivity|]; split; [discriminate|exact Es].
  all: apply eqb_Z_true in L; change (to_Z 0) with 0 in L.
  all: destruct (close_one _ _ _ _ D F ND L) as (X1 & D1 & F' & ND' & _).
  all: inversion Es as [|? ? ? ds bs1 bs2 n1 n2 Hm Hl Hf Hs]; subst.
  all: destruct ds as [|d ds]; [|cbn [List.length] in Hl; rewrite L in Hl; discriminate].
  all: inversion Hf; subst.
  all: set (h1 := set h (f_idx f) (OBlock (f_tag f) (rev' (f_acc f)))) in *.
  all: assert (XM : extends (aget h1) M)
         by (apply extends_set_M; [exact X|]; rewrite Hm, app_nil_r; unfold rev';
             rewrite <- rev_alt; reflexivity).
  - inversion Hs; subst. exists h1, c. split; [reflexivity|]. split; [exact V|]. auto.
  - apply (IH h1 g bs2); assumption.
Qed.

Lemma step_complete M root nf rest s : pre M root nf rest s ->
  match step s with
  | inl s' => pre M root nf rest s'
  | inr r => done M root nf rest r
  end.
Proof.
  intros ((D & F & ND & RN) & X & Top & rem & V & Hr).
  destruct s as [cur n stack h rt]; cbn [st_cur st_next st_stack st_heap st_root] in *.
  unfold step; cbn [st_cur st_next st_stack st_heap st_root].
  destruct rt as [d|].
  - destruct Hr as (<- & Ne & Es). destruct stack as [|top below]; [congruence|].
    cbn [top_open] in Top.
    inversion Es as [|? ? ? ds bs1 bs2 n1 n2 Hm Hl Hf Hs]; subst.
    destruct ds as [|d1 ds]; [cbn [List.length] in Hl; pose proof (to_Z_bounded (f_left top)); lia|].
    inversion Hf as [|? ? ? b1 b2 n3 n4 Ed Efs]; subst.
    rewrite <- !app_assoc in V.
    replace (f_left top =? 0)%uint63 with false
      by (symmetry; rewrite eqb0_spec; apply Z.eqb_neq; exact Top).
    set (top' := mkFrame (f_idx top) (f_tag top) (d1 :: f_acc top) (f_left top - 1)).
    assert (Es' : forall n0, enc_fields M n0 ds b2 n1 -> enc_stack M n0 (top' :: below) (b2 ++ bs2) nf).
    { intros n0 Ef. apply es_cons with (ds := ds) (n1 := n1); [| |exact Ef|exact Hs].
      - unfold top'; cbn [f_idx f_tag f_acc rev]. rewrite <- app_assoc. exact Hm.
      - unfold top'; cbn [f_left]. cbn [List.length] in Hl.
        rewrite sub_small; change (to_Z 1) with 1; [|lia]. lia. }
    destruct (data_token _ _ _ _ _ _ _ _ Ed V X)
      as [(t & c1 & h' & RT & TD & V1 & X') | (tag & size & fs & fbs & c1 & -> & RT & TD & V1 & Ef & Mn & Lf & S & B)].
    + rewrite RT, TD.
      destruct (read_token_sound _ _ _ RT) as (tbs & _ & T).
      destruct (token_scalar _ _ _ _ _ _ tbs (map f_idx (top :: below)) TD T D (Forall_idx _ _ F))
        as (D' & Ln & _ & _).
      apply close_complete with (rem := b2 ++ bs2).
      * exact D'.
      * apply (Forall_lt_mono n); [exact Ln|]. inversion F; constructor; assumption.
      * exact ND.
      * exact X'.
      * apply Es', Efs.
      * rewrite V1, app_assoc. reflexivity.
    + rewrite RT, TD. assert (B' : to_Z (n + 1) = to_Z n + 1).
      { rewrite add_spec, Z.mod_small; change (to_Z 1) with 1; [reflexivity|].
        pose proof (to_Z_bounded n). lia. }
      split.
      { unfold inv; cbn [st_cur st_next st_stack st_heap st_root map f_idx]. split.
        { apply domain_open; [exact D|exact B]. }
        split.
        { constructor; [cbv beta; cbn [f_idx]; lia|]. apply (Forall_lt_mono n); [lia|].
          inversion F; constructor; assumption. }
        split; [|discriminate].
        constructor; [|exact ND].
        assert (NI : ~ In n (map f_idx (top :: below))) by (apply not_in_lt; exact F). exact NI. }
      split; [exact X|]. split; [exact S|].
      exists (fbs ++ b2 ++ bs2). cbn [st_cur st_next st_stack st_root].
      split; [rewrite V1, !app_assoc; reflexivity|].
      split; [reflexivity|]. split; [discriminate|].
      apply es_cons with (ds := fs) (n1 := n3); [exact Mn|exact Lf|exact Ef|].
      apply Es', Efs.
  - specialize (RN eq_refl). subst stack.
    destruct (data_token _ _ _ _ _ _ _ _ Hr V X)
      as [(t & c1 & h' & RT & TD & V1 & X') | (tag & size & fs & fbs & c1 & -> & RT & TD & V1 & Ef & Mn & Lf & S & B)].
    + rewrite RT, TD.
      destruct (read_token_sound _ _ _ RT) as (tbs & _ & T).
      destruct (token_scalar _ _ _ _ _ _ tbs [] TD T D (Forall_nil _)) as (D' & _ & _ & _).
      exists h', c1. auto.
    + rewrite RT, TD. assert (B' : to_Z (n + 1) = to_Z n + 1).
      { rewrite add_spec, Z.mod_small; change (to_Z 1) with 1; [reflexivity|].
        pose proof (to_Z_bounded n). lia. }
      split.
      { unfold inv; cbn [st_cur st_next st_stack st_heap st_root map f_idx]. split.
        { apply domain_open; [exact D|exact B]. }
        split; [constructor; [cbv beta; cbn [f_idx]; lia|constructor]|].
        split; [constructor; [intros []|constructor]|discriminate]. }
      split; [exact X|]. split; [exact S|].
      exists fbs. cbn [st_cur st_next st_stack st_root].
      split; [exact V1|]. split; [reflexivity|]. split; [discriminate|].
      replace fbs with (fbs ++ []) by apply app_nil_r.
      apply es_cons with (ds := fs) (n1 := nf); [exact Mn|exact Lf|exact Ef|constructor].
Qed.

Lemma run_complete M root nf rest s :
  pre M root nf rest s -> done M root nf rest (run step measure step_decreases s).
Proof.
  revert s. apply (run_ind step measure step_decreases (fun s r => pre M root nf rest s -> done M root nf rest r)).
  - intros s r E P. pose proof (step_complete _ _ _ _ s P) as H. rewrite E in H. exact H.
  - intros s s' E IH P. pose proof (step_complete _ _ _ _ s P) as H. rewrite E in H. apply IH, H.
Qed.

(** The parser of the body is complete: it reads the encoding of every value, and returns
    its heap. *)
Theorem parse_body_complete M root bs n c rest :
  enc_data M 0 root bs n -> (forall k, M k <> None <-> to_Z k < to_Z n) ->
  view c = bs ++ rest ->
  exists h c', parse_body c = Some (root, h, n, c') /\ view c' = rest /\ forall k, aget h k = M k.
Proof.
  intros E Dm V.
  assert (P : pre M root n rest (init c)).
  { split.
    - split; [|split; [constructor|split; [constructor|reflexivity]]].
      intros k. cbn [st_heap st_next st_stack map init]. rewrite gempty.
      pose proof (to_Z_bounded k). change (to_Z 0) with 0. split; [congruence|lia].
    - split; [intros k o G; cbn [init st_heap] in G; unfold aget in G; rewrite gempty in G; discriminate|].
      split; [exact I|]. exists bs. split; [exact V|exact E]. }
  destruct (run_complete _ _ _ _ _ P) as (h & c' & R & V' & X & D).
  exists h, c'. split; [exact R|]. split; [exact V'|].
  intros k. destruct (aget h k) as [o|] eqn:G.
  - symmetry. apply X, G.
  - destruct (M k) as [o|] eqn:Mk; [|reflexivity]. exfalso.
    assert (Lk : to_Z k < to_Z n) by (apply Dm; congruence).
    assert (Q : get h k <> None) by (apply D; split; [exact Lk|intros []]).
    apply aget_some in Q. congruence.
Qed.

(** ** The header, and the whole value *)

Lemma eqb_lit (v w : int) : to_Z v = to_Z w -> (v =? w)%uint63 = true.
Proof. intros E. apply to_Z_inj in E. subst. apply eqb_refl. Qed.

Lemma eqb_lit_false (v w : int) : to_Z v <> to_Z w -> (v =? w)%uint63 = false.
Proof. intros E. destruct (eqbP v w); [contradiction|reflexivity]. Qed.

Lemma parse_header_complete c hbs r len nobj :
  header_enc len (to_Z nobj) hbs -> 0 <= len < 2 ^ 63 -> view c = hbs ++ r ->
  exists l c1, parse_header c = Some (l, nobj, c1) /\ to_Z l = len /\ view c1 = r.
Proof.
  intros H B V. unfold parse_header.
  destruct H as [(m & l & o & s32 & s64 & -> & Lm & Bm & Ll & Bl & Lo & Bo & L32 & L64)
                |(m & r4 & l & o & s64 & -> & Lm & Bm & Lr & Ll & Bl & Lo & Bo & L64)].
  - rewrite <- !app_assoc in V.
    destruct (read_be0_complete 4 c m _ ltac:(lia) Lm V) as (vm & c1 & R1 & V1 & Hm).
    rewrite R1. rewrite eqb_lit by (rewrite Hm, Bm; reflexivity).
    destruct (read_be0_complete 4 c1 l _ ltac:(lia) Ll V1) as (vl & c2 & R2 & V2 & Hl).
    rewrite R2.
    destruct (read_be0_complete 4 c2 o _ ltac:(lia) Lo V2) as (vo & c3 & R3 & V3 & Ho).
    rewrite R3.
    destruct (read_bytes_complete 8 c3 (s32 ++ s64) r ltac:(rewrite length_app; lia)
                ltac:(rewrite V3, app_assoc; reflexivity)) as (c4 & R4 & V4).
    rewrite R4. exists vl, c4. split; [|split; [congruence|exact V4]].
    do 3 f_equal. apply to_Z_inj. congruence.
  - rewrite <- !app_assoc in V.
    destruct (read_be0_complete 4 c m _ ltac:(lia) Lm V) as (vm & c1 & R1 & V1 & Hm).
    rewrite R1. rewrite eqb_lit_false by (rewrite Hm, Bm; vm_compute; discriminate).
    rewrite eqb_lit by (rewrite Hm, Bm; reflexivity).
    destruct (read_bytes_complete 4 c1 r4 _ Lr V1) as (c2 & R2 & V2). rewrite R2.
    destruct (read_u64_complete c2 l _ Ll ltac:(lia) V2) as (vl & c3 & R3 & V3 & Hl). rewrite R3.
    pose proof (to_Z_bounded nobj) as Bn. rewrite wB_value in Bn.
    destruct (read_u64_complete c3 o _ Lo ltac:(lia) V3) as (vo & c4 & R4 & V4 & Ho). rewrite R4.
    destruct (read_bytes_complete 8 c4 s64 r L64 V4) as (c5 & R5 & V5). rewrite R5.
    exists vl, c5. split; [|split; [congruence|exact V5]].
    do 3 f_equal. apply to_Z_inj. congruence.
Qed.

Lemma is_empty_complete c : view c = [] -> is_empty c = true.
Proof.
  intros V. unfold is_empty. pose proof (next_spec c) as N.
  destruct (next c) as [[b c']|]; [|reflexivity]. rewrite V in N. discriminate.
Qed.

(** The parser is complete: it accepts the marshalling of every value, in a file of less
    than 2^63 bytes, and returns its heap. *)
Theorem parse_complete M root c :
  encodes M root (view c) -> Z.of_nat (List.length (view c)) < wB ->
  exists h n, parse c = Some (root, h, n) /\ forall k, aget h k = M k.
Proof.
  intros (hbs & body & nobj & Vc & Hh & Ed & Dm) Len.
  assert (Lb : 0 <= Z.of_nat (List.length body) < 2 ^ 63).
  { rewrite wB_value in Len. rewrite Vc, length_app in Len. lia. }
  destruct (parse_header_complete c hbs body _ nobj Hh Lb Vc) as (l & c1 & PH & Hl & V1).
  unfold parse. rewrite PH.
  pose proof (split_spec l c1) as SP.
  destruct (split l c1) as [[b after]|].
  2: { rewrite V1 in SP. lia. }
  destruct SP as (Vb & Va & _).
  assert (Ln : to_nat l = List.length body) by lia.
  rewrite V1, Ln, firstn_all in Vb. rewrite V1, Ln, skipn_all in Va.
  rewrite (is_empty_complete _ Va).
  destruct (parse_body_complete M root body nobj b [] Ed Dm ltac:(rewrite Vb, app_nil_r; reflexivity))
    as (h & c' & PB & V' & Eh).
  rewrite PB, eqb_refl, (is_empty_complete _ V'). cbn [andb].
  exists h, nobj. split; [reflexivity|exact Eh].
Qed.
