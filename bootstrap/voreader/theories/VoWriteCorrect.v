(** * Correctness of the writer of .vo files

    Round trip ([read_write_vo]): [read_vo] (VoFile.v) reads back the version and the
    summary of the segments that [write_vo] (VoWrite.v) lays out ([layout]), in the
    order of their names, and
    [segment_body] gives back the bytes of each segment. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From Stdlib Require PString.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal MarshalCorrect MarshalComplete
  VoFile MarshalWrite MarshalWriteCorrect VoWrite.
Import ListNotations.

(** ** Round trip *)

Local Open Scope Z_scope.

(** The digests are 16 bytes long *)
Definition hash16 (s : vo_segment) : Prop := List.length (to_list (vs_hash s)) = 16%nat.

Lemma chunks_view_segments s segs :
  chunks_view (segments_chunks (s :: segs)) =
  chunks_view (vs_body s) ++ to_list (vs_hash s) ++ chunks_view (segments_chunks segs).
Proof.
  unfold segments_chunks. cbn [flat_map]. rewrite !chunks_view_app, chunks_view_cons, chunks_view_nil.
  rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.

Lemma string_length_small (s : string) : to_Z (PrimString.length s) < 4294967296.
Proof. pose proof (length_bound s). lia. Qed.

Lemma to_Z_length (s : string) : to_Z (PrimString.length s) = Z.of_nat (List.length (to_list s)).
Proof. rewrite to_Z_nat, Cursor.length_nat. reflexivity. Qed.

Lemma chunks_length_small ss :
  Z.of_nat (List.length (chunks_view ss)) < wB ->
  to_Z (chunks_length ss) = Z.of_nat (List.length (chunks_view ss)).
Proof. intros L. rewrite chunks_length_spec. apply Z.mod_small. lia. Qed.

(** Reading a primitive integer on 4 bytes *)
Lemma read_u32_bytes c v r : to_Z v < 4294967296 -> view c = be_bytes 4 v ++ r ->
  exists c', read_be 4 0 c = Some (v, c') /\ view c' = r.
Proof.
  intros B V. destruct (read_be0_complete 4 c (be_bytes 4 v) r ltac:(lia) (be_bytes_length 4 v) V)
    as (v' & c' & R & V' & Hv).
  rewrite be_bytes_small in Hv by (pows; lia). apply to_Z_inj in Hv. subst v'. eauto.
Qed.

Lemma read_u64_bytes c v r : view c = be_bytes 8 v ++ r ->
  exists c', read_u64 c = Some (v, c') /\ view c' = r.
Proof.
  intros V. pose proof (to_Z_bound v).
  assert (Hb : be (be_bytes 8 v) = to_Z v) by (apply be_bytes_small; pows; lia).
  destruct (read_u64_complete c (be_bytes 8 v) r (be_bytes_length 8 v)
              ltac:(rewrite Hb; change (2 ^ 63) with 9223372036854775808; lia) V)
    as (v' & c' & R & V' & Hv).
  rewrite Hb in Hv. apply to_Z_inj in Hv. subst v'. eauto.
Qed.

(** Taking a string that is next in the input *)
Lemma take_string c (s : string) r : view c = to_list s ++ r ->
  exists c', take (PrimString.length s) c = Some (s, c') /\ view c' = r.
Proof.
  intros V. pose proof (take_spec (PrimString.length s) c) as T.
  pose proof (Cursor.length_nat s) as Ln. pose proof (length_bound s).
  destruct (take (PrimString.length s) c) as [[s' c']|].
  - destruct T as (T1 & T2 & _). rewrite V, Ln in T1, T2.
    rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in T1.
    rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O in T2.
    apply PString.to_list_inj in T1. subst s'. eauto.
  - rewrite V, length_app, Ln in T. lia.
Qed.

Lemma summary_view s :
  chunks_view (summary_chunks s) =
  be_bytes 4 (PrimString.length (seg_name s)) ++ to_list (seg_name s) ++
  be_bytes 8 (seg_pos s) ++ be_bytes 8 (seg_len s) ++ to_list (seg_hash s).
Proof.
  unfold summary_chunks. rewrite !chunks_view_cons, chunks_view_nil, app_nil_r.
  rewrite !to_list_of_list; rewrite ?length_app, ?be_bytes_length;
    try (cbn; lia); try apply be_bytes_valid; try (apply valid_bytes_app; split; apply be_bytes_valid).
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma read_summary_complete s c r :
  List.length (to_list (seg_hash s)) = 16%nat ->
  view c = chunks_view (summary_chunks s) ++ r ->
  exists c', read_segment_summary c = Some (s, c') /\ view c' = r.
Proof.
  intros Lh V. rewrite summary_view, <- !app_assoc in V. destruct s as [name pos len hash].
  cbn [seg_name seg_pos seg_len seg_hash] in *.
  destruct (read_u32_bytes _ _ _ (string_length_small name) V) as (c1 & R1 & V1).
  destruct (take_string _ _ _ V1) as (c2 & R2 & V2).
  destruct (read_u64_bytes _ _ _ V2) as (c3 & R3 & V3).
  destruct (read_u64_bytes _ _ _ V3) as (c4 & R4 & V4).
  assert (Hl : PrimString.length hash = 16%uint63).
  { apply to_Z_inj. rewrite to_Z_length, Lh. reflexivity. }
  destruct (take_string _ _ _ V4) as (c5 & R5 & V5). rewrite Hl in R5.
  exists c5. unfold read_segment_summary. rewrite R1, R2, R3, R4, R5. split; [reflexivity|exact V5].
Qed.

Lemma read_summaries_complete l c r :
  Forall (fun s => List.length (to_list (seg_hash s)) = 16%nat) l ->
  view c = chunks_view (flat_map summary_chunks l) ++ r ->
  read_summaries (List.length l) c = Some l.
Proof.
  revert c. induction l as [|s l IH]; intros c F V; [reflexivity|].
  inversion F as [|? ? Fs Fl]; subst.
  cbn [flat_map] in V. rewrite chunks_view_app, <- app_assoc in V.
  destruct (read_summary_complete _ _ _ Fs V) as (c' & R & V').
  cbn [List.length read_summaries]. rewrite R, (IH c' Fl V'). reflexivity.
Qed.

Lemma layout_hashes pos segs : Forall hash16 segs ->
  Forall (fun s => List.length (to_list (seg_hash s)) = 16%nat) (layout pos segs).
Proof.
  revert pos. induction segs as [|s segs IH]; intros pos F; [constructor|].
  inversion F; subst. constructor; [assumption|]. apply IH. assumption.
Qed.

Lemma Forall_insert_by {A} (P : A -> Prop) le x l :
  P x -> Forall P l -> Forall P (insert_by le x l).
Proof.
  intros Px F. induction F as [|y l Py F IH]; cbn [insert_by]; [constructor; auto|].
  destruct (le x y); constructor; auto.
Qed.

Lemma Forall_sort_by {A} (P : A -> Prop) le l : Forall P l -> Forall P (sort_by le l).
Proof.
  induction 1 as [|x l Px F IH]; [constructor|]. cbn [sort_by fold_right].
  apply Forall_insert_by; assumption.
Qed.

Lemma length_insert_by {A} le (x : A) l : List.length (insert_by le x l) = S (List.length l).
Proof.
  induction l as [|y l IH]; [reflexivity|]. cbn [insert_by]. destruct (le x y); cbn; auto.
Qed.

Lemma length_sort_by {A} le (l : list A) : List.length (sort_by le l) = List.length l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [sort_by fold_right].
  rewrite length_insert_by. cbn. rewrite <- IH. reflexivity.
Qed.

Lemma layout_length pos segs : List.length (layout pos segs) = List.length segs.
Proof.
  revert pos. induction segs as [|s segs IH]; intros pos; [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.

(** The position of the next segment *)
Lemma next_pos (pos : int) ss :
  to_Z pos + Z.of_nat (List.length (chunks_view ss)) + 16 < wB ->
  to_Z (pos + chunks_length ss + 16)%uint63 = to_Z pos + Z.of_nat (List.length (chunks_view ss)) + 16.
Proof.
  intros L. rewrite Cursor.wB_value in L. pose proof (to_Z_bound pos).
  assert (Hc : to_Z (chunks_length ss) = Z.of_nat (List.length (chunks_view ss)))
    by (apply chunks_length_small; rewrite Cursor.wB_value; lia).
  rewrite add_small; rewrite ?add_small; rewrite ?Hc; change (to_Z 16) with 16; lia.
Qed.

Lemma segments_end_spec pos segs : Forall hash16 segs ->
  to_Z pos + Z.of_nat (List.length (chunks_view (segments_chunks segs))) < wB ->
  to_Z (segments_end pos segs) = to_Z pos + Z.of_nat (List.length (chunks_view (segments_chunks segs))).
Proof.
  revert pos. induction segs as [|s segs IH]; intros pos F L.
  - cbn [segments_end segments_chunks flat_map]. rewrite chunks_view_nil. cbn [List.length Z.of_nat]. lia.
  - inversion F as [|? ? Fs Fl]; subst. unfold hash16 in Fs.
    rewrite chunks_view_segments, !length_app, Fs in *. cbn [segments_end].
    rewrite IH; [|exact Fl|rewrite next_pos; lia]. rewrite next_pos by lia. lia.
Qed.

Lemma skipn_prefix {A} (p l : list A) n : List.length p = n -> skipn n (p ++ l) = l.
Proof. intros <-. rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity. Qed.

Lemma firstn_prefix {A} (p l : list A) n : List.length p = n -> firstn n (p ++ l) = p.
Proof. intros <-. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity. Qed.

Lemma to_nat_of (v : int) n : to_Z v = Z.of_nat n -> to_nat v = n.
Proof. intros H. apply Nat2Z.inj. rewrite <- to_Z_nat. exact H. Qed.

(** The bytes of the segments, at their positions in the file *)
Lemma segment_bodies file P segs R pos : Forall hash16 segs ->
  view file = P ++ chunks_view (segments_chunks segs) ++ R ->
  to_Z pos = Z.of_nat (List.length P) -> Z.of_nat (List.length (view file)) < wB ->
  Forall2 (fun s vs => exists c, segment_body file s = Some c /\ view c = chunks_view (vs_body vs))
    (layout pos segs) segs.
Proof.
  revert P pos. induction segs as [|s segs IH]; intros P pos F V Hp L; [constructor|].
  inversion F as [|? ? Fs Fl]; subst. unfold hash16 in Fs.
  rewrite chunks_view_segments in V.
  assert (Lf : List.length (view file) =
               (List.length P + List.length (chunks_view (vs_body s)) + 16 +
                List.length (chunks_view (segments_chunks segs)) + List.length R)%nat)
    by (rewrite V, !length_app, Fs; lia).
  cbn [layout]. constructor.
  - unfold segment_body. cbn [seg_pos seg_len].
    assert (Hn : to_nat pos = List.length P) by (apply to_nat_of; exact Hp).
    pose proof (split_spec pos file) as S1.
    destruct (split pos file) as [[pre c]|]; [|rewrite Hn in S1; lia].
    destruct S1 as (_ & S1 & _). rewrite Hn, V, skipn_prefix in S1 by reflexivity. rewrite <- !app_assoc in S1.
    assert (Hl : to_nat (chunks_length (vs_body s)) = List.length (chunks_view (vs_body s))).
    { apply to_nat_of, chunks_length_small. lia. }
    pose proof (split_spec (chunks_length (vs_body s)) c) as S2.
    destruct (split (chunks_length (vs_body s)) c) as [[body c']|];
      [|rewrite Hl, S1, !length_app in S2; lia].
    destruct S2 as (S2 & _ & _). eexists; split; [reflexivity|].
    rewrite S2, Hl, S1, firstn_prefix by reflexivity. reflexivity.
  - apply (IH (P ++ chunks_view (vs_body s) ++ to_list (vs_hash s))).
    + exact Fl.
    + rewrite V, <- !app_assoc. reflexivity.
    + rewrite next_pos by lia. rewrite !length_app, Fs. lia.
    + exact L.
Qed.

Lemma vo_header_length v e : List.length (vo_header v e) = 16%nat.
Proof. unfold vo_header. rewrite !length_app, !be_bytes_length. reflexivity. Qed.

Lemma vo_header_valid v e : valid_bytes (vo_header v e).
Proof. unfold vo_header. repeat (apply valid_bytes_app; split); apply be_bytes_valid. Qed.

Lemma write_vo_view version segs :
  chunks_view (write_vo version segs) =
  vo_header version (segments_end 16 segs) ++ chunks_view (segments_chunks segs) ++
  be_bytes 4 (len_int segs) ++ chunks_view (flat_map summary_chunks (sort_by name_le (layout 16 segs))).
Proof.
  unfold write_vo. rewrite chunks_view_cons, chunks_view_app, chunks_view_cons.
  rewrite !to_list_of_list by first [apply vo_header_valid|apply be_bytes_valid
                                    |rewrite vo_header_length; lia|rewrite be_bytes_length; lia].
  reflexivity.
Qed.

(** The round trip: [read_vo] reads the version and the summary of the segments (in the
    order of their names), and
    [segment_body] gives back the bytes of each segment, when the version fits in 32
    bits, there are at most 256 segments, whose digests are 16 bytes long, and the file
    is shorter than 2^63 bytes. *)
Theorem read_write_vo version segs :
  to_Z version < 4294967296 -> (List.length segs <= 256)%nat -> Forall hash16 segs ->
  Z.of_nat (List.length (chunks_view (write_vo version segs))) < wB ->
  read_vo (of_chunks (write_vo version segs)) = Some (version, sort_by name_le (layout 16 segs)) /\
  Forall2 (fun s vs => exists c, segment_body (of_chunks (write_vo version segs)) s = Some c /\
                                 view c = chunks_view (vs_body vs))
    (layout 16 segs) segs.
Proof.
  intros Hv Hn F L.
  pose proof (write_vo_view version segs) as V. rewrite <- view_of_chunks in V, L.
  remember (of_chunks (write_vo version segs)) as file eqn:Ef. clear Ef.
  assert (Lf : List.length (view file) =
               (16 + List.length (chunks_view (segments_chunks segs)) + 4 +
                List.length (chunks_view (flat_map summary_chunks (sort_by name_le (layout 16 segs)))))%nat)
    by (rewrite V, !length_app, vo_header_length, be_bytes_length; lia).
  split.
  - assert (Hend : to_Z (segments_end 16 segs) = 16 + Z.of_nat (List.length (chunks_view (segments_chunks segs)))).
    { rewrite segments_end_spec by first [exact F|change (to_Z 16) with 16; lia]. reflexivity. }
    pose proof V as V0. unfold vo_header in V0. rewrite <- !app_assoc in V0.
    unfold read_vo.
    destruct (read_u32_bytes file vo_magic _ ltac:(vm_compute; reflexivity) V0) as (c1 & R1 & V1).
    rewrite R1, eqb_refl. cbn [negb].
    destruct (read_u32_bytes c1 version _ Hv V1) as (c2 & R2 & V2). rewrite R2.
    destruct (read_u64_bytes c2 _ _ V2) as (c3 & R3 & _). rewrite R3.
    assert (Ne : to_nat (segments_end 16 segs) =
                 (16 + List.length (chunks_view (segments_chunks segs)))%nat)
      by (apply to_nat_of; rewrite Hend; lia).
    pose proof (split_spec (segments_end 16 segs) file) as Sp.
    destruct (split (segments_end 16 segs) file) as [[pre c4]|]; [|rewrite Ne in Sp; lia].
    destruct Sp as (_ & V4 & _).
    rewrite Ne, V, app_assoc, skipn_prefix in V4 by (rewrite length_app, vo_header_length; reflexivity).
    assert (Hs : to_Z (len_int segs) = Z.of_nat (List.length segs)).
    { rewrite len_int_spec. apply Z.mod_small. rewrite Cursor.wB_value. lia. }
    destruct (read_u32_bytes c4 (len_int segs) _ ltac:(lia) V4) as (c5 & R5 & V5). rewrite R5.
    assert (Lt : (256 <? len_int segs)%uint63 = false).
    { apply not_true_iff_false. rewrite ltb_spec. change (to_Z 256) with 256. lia. }
    rewrite Lt, Hs, Nat2Z.id, <- (layout_length 16 segs), <- (length_sort_by name_le).
    rewrite (read_summaries_complete _ c5 [] (Forall_sort_by _ _ _ (layout_hashes 16 segs F)))
      by (rewrite V5, app_nil_r; reflexivity).
    reflexivity.
  - apply (segment_bodies file _ segs _ 16 F V); [|exact L].
    rewrite vo_header_length. reflexivity.
Qed.
