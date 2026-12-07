(* The correspondence between MetaRocq's bytestrings and the primitive strings that
   RemapString.v remaps them to: a bytestring [s] is represented by a primitive string
   [p] when [p] holds the bytes of [s] ([repr s p]). From the axioms of PrimString
   (PrimStringAxioms), for the strings shorter than PrimString.max_length:
   - the constructors of String.t are bs_Empty and bs_String, and its eliminator bs_elim
     takes apart the representations of the strings as [match] takes apart the strings;
   - String.compare, String.eqb, String.append and String.length are PrimString.compare,
     its equality, PrimString.cat and PrimString.length on the representations.
   The C functions that RemapString.v and prim_bytes.h register implement them on flat
   strings (and on lists of bytes): that they do is not proven. *)

From Corelib Require Import PrimInt63 PrimString PrimStringAxioms.
From Stdlib Require Import ZArith Lia List.
From Stdlib Require Import Uint63.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require bytestring ByteCompare ByteCompareSpec.
From MetaRocq.Common Require Levels.
From CertiRocq.Plugin Require Import RemapString.

Import ListNotations.
Module BS := MetaRocq.Utils.bytestring.String.

(** * Representation *)

(* The character of a byte: its number, as CertiRocq represents the constructor *)
Definition char_of_byte (b : Byte.byte) : int := Uint63.of_Z (Z.of_N (Byte.to_N b)).

Fixpoint chars (s : BS.t) : list int :=
  match s with
  | BS.EmptyString => []
  | BS.String b s => char_of_byte b :: chars s
  end.

Definition repr (s : BS.t) (p : PrimString.string) : Prop := to_list p = chars s.

Definition small (s : BS.t) : Prop := List.length (chars s) <= to_nat max_length.

(** * Lemmas on characters and lengths *)

Lemma to_N_bound b : (Byte.to_N b < 256)%N.
Proof. destruct b; reflexivity. Qed.

Lemma to_Z_char_of_byte b : to_Z (char_of_byte b) = Z.of_N (Byte.to_N b).
Proof.
  unfold char_of_byte. rewrite Uint63.of_Z_spec.
  apply Z.mod_small. pose proof (to_N_bound b).
  split; [lia|]. unfold wB, size. cbn. lia.
Qed.

Lemma land_char_of_byte b : PrimInt63.land (char_of_byte b) 255 = char_of_byte b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma chars_length s : List.length (chars s) = BS.length s.
Proof. induction s; cbn; auto. Qed.

Lemma to_Z_max_length : to_Z max_length = 16777211%Z.
Proof. reflexivity. Qed.

Lemma max_length_pos : (1 <= to_nat max_length)%nat.
Proof.
  unfold to_nat. rewrite to_Z_max_length. change 1%nat with (Z.to_nat 1).
  pose proof (Pos2Nat.is_pos 16777211). cbn. lia.
Qed.

Lemma to_nat_pred i : (0 < to_nat i)%nat -> to_nat (PrimInt63.sub i 1) = Nat.pred (to_nat i).
Proof.
  intros h. rewrite Uint63.sub_spec, Uint63.to_Z_1.
  pose proof (Uint63.to_Z_bounded i).
  assert (0 < to_Z i)%Z. { destruct (to_Z i); cbn in h; lia. }
  rewrite Z.mod_small by lia. rewrite Z2Nat.inj_sub by lia. cbn. lia.
Qed.

(** * The constructors *)

Lemma repr_Empty : repr BS.EmptyString bs_Empty.
Proof.
  unfold repr, bs_Empty. cbn [chars].
  rewrite make_spec. reflexivity.
Qed.

Lemma repr_String b s p :
  repr s p -> List.length (chars s) < to_nat max_length ->
  repr (BS.String b s) (bs_String (char_of_byte b) p).
Proof.
  unfold repr, bs_String, bs_flat. intros hp hl. cbn [chars].
  rewrite cat_spec, make_spec, hp, land_char_of_byte.
  pose proof max_length_pos.
  change (to_nat 1) with 1%nat.
  rewrite Nat.min_l by lia.
  cbn [repeat app]. apply firstn_all2. cbn [List.length]. exact hl.
Qed.

(** * The eliminator *)

Lemma repr_length s p : repr s p -> to_nat (PrimString.length p) = BS.length s.
Proof. unfold repr. intros h. rewrite length_spec, h. apply chars_length. Qed.

Lemma length_zero p : to_nat (PrimString.length p) = 0%nat -> PrimString.length p = 0%uint63.
Proof.
  intros h. apply Uint63.to_Z_inj.
  pose proof (Uint63.to_Z_bounded (PrimString.length p)).
  unfold to_nat in h. rewrite Uint63.to_Z_0.
  destruct (to_Z (PrimString.length p)) as [|q|q]; [reflexivity| |lia].
  pose proof (Pos2Nat.is_pos q). lia.
Qed.

Lemma bs_elim_Empty p fE fS : repr BS.EmptyString p -> bs_elim p fE fS = fE 0%uint63.
Proof.
  intros h. unfold bs_elim, bs_flat.
  pose proof (repr_length _ _ h) as hl. cbn in hl.
  now rewrite (length_zero _ hl), Uint63.eqb_refl.
Qed.

Lemma bs_elim_String b s p fE fS :
  repr (BS.String b s) p ->
  exists p', repr s p' /\ bs_elim p fE fS = fS (char_of_byte b) p'.
Proof.
  intros h. unfold bs_elim, bs_flat.
  pose proof (repr_length _ _ h) as hl. cbn [BS.length] in hl.
  exists (PrimString.sub p 1 (PrimInt63.sub (PrimString.length p) 1)). split.
  - unfold repr in *. rewrite PrimStringAxioms.sub_spec, h.
    change (to_nat 1) with 1%nat. cbn [chars skipn].
    rewrite to_nat_pred, hl by (rewrite hl; apply Nat.lt_0_succ).
    rewrite firstn_all2; [reflexivity|].
    rewrite chars_length. cbn. apply le_n.
  - destruct (PrimInt63.eqb (PrimString.length p) 0%uint63) eqn:e.
    + apply Uint63.eqb_spec in e. rewrite e in hl. discriminate.
    + f_equal. rewrite get_spec, h. reflexivity.
Qed.

(** * The operations *)

Lemma compare_char_of_byte b c :
  ByteCompare.compare b c = PrimInt63.compare (char_of_byte b) (char_of_byte c).
Proof.
  rewrite ByteCompareSpec.compare_equiv, Uint63.compare_spec, !to_Z_char_of_byte.
  symmetry. apply N2Z.inj_compare.
Qed.

Lemma repr_compare s t p q :
  repr s p -> repr t q -> BS.compare s t = PrimString.compare p q.
Proof.
  unfold repr. intros hp hq. rewrite PrimStringAxioms.compare_spec, hp, hq. clear.
  revert t; induction s as [|b s IH]; intros [|c t]; cbn; auto.
  rewrite compare_char_of_byte.
  destruct (PrimInt63.compare (char_of_byte b) (char_of_byte c)); auto.
Qed.

Lemma repr_eqb s t p q :
  repr s p -> repr t q ->
  BS.eqb s t = match PrimString.compare p q with Eq => true | _ => false end.
Proof.
  intros hp hq. rewrite BS.eqb_compare. now rewrite (repr_compare _ _ _ _ hp hq).
Qed.

Lemma chars_append s t : chars (BS.append s t) = chars s ++ chars t.
Proof. induction s; cbn; f_equal; auto. Qed.

Lemma repr_append s t p q :
  repr s p -> repr t q -> (List.length (chars s ++ chars t) <= to_nat max_length)%nat ->
  repr (BS.append s t) (PrimString.cat p q).
Proof.
  unfold repr. intros hp hq hl.
  rewrite cat_spec, hp, hq, chars_append. now apply firstn_all2.
Qed.

(** * Every small bytestring has a representation, built by the constructors *)

Fixpoint to_pstring (s : BS.t) : PrimString.string :=
  match s with
  | BS.EmptyString => bs_Empty
  | BS.String b s => bs_String (char_of_byte b) (to_pstring s)
  end.

Lemma repr_to_pstring s : small s -> repr s (to_pstring s).
Proof.
  unfold small. induction s as [|b s IH]; cbn [to_pstring chars List.length]; intros h.
  - apply repr_Empty.
  - apply repr_String; [apply IH, Nat.lt_le_incl|]; exact h.
Qed.

(** MetaRocq's conversion from bytestrings to primitive strings (remapped to [bs_flat])
    gives their representations *)
Lemma char63_of_byte_eq b : MetaRocq.Common.Levels.PStringOT.char63_of_byte b = char_of_byte b.
Proof. destruct b; reflexivity. Qed.

Lemma repr_of_string s : small s -> repr s (MetaRocq.Common.Levels.PStringOT.of_string s).
Proof.
  unfold small. induction s as [|b s IH]; cbn [chars List.length]; intros h.
  - unfold repr. reflexivity.
  - cbn [MetaRocq.Common.Levels.PStringOT.of_string].
    rewrite char63_of_byte_eq. change (repr (BS.String b s) (bs_String (char_of_byte b)
      (MetaRocq.Common.Levels.PStringOT.of_string s))).
    apply repr_String; [apply IH, Nat.lt_le_incl|]; exact h.
Qed.

(** The literal of a string (the literal function of [bs_String] and [bs_Empty] in
    CertiRocq's remap_literals.v gives [of_list] of its bytes) is the string that the
    constructors build *)
Lemma to_pstring_of_list s : small s -> to_pstring s = PrimStringAxioms.of_list (chars s).
Proof.
  intros h. rewrite <- (repr_to_pstring s h). symmetry. apply of_to_list.
Qed.
