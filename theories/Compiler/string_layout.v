(** * C constructor layout of [String.t] and [Byte.byte] *)

From Stdlib Require Import ssreflect ssrbool ZArith NArith List Lia.
Require Import Common.Common Common.AstCommon Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed EProgram.
From MetaRocq.ErasurePlugin Require Import CheckWellformed.
Require Import LambdaANF.term LambdaANF.state.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env anf_cenv anf_ordinal.
From CertiRocq.Compiler Require Import pipeline metarocq_pipeline pipeline_correctness string_value.
From CertiRocq.Codegen Require LambdaANF_to_C.
Import ListNotations.

(** The tag, ordinal and arity of the [c]-th constructor of an inductive of the erased program *)
Lemma pipeline_ctor_layout nid dbg p o hwt hmap w r w' ind mdecl idecl c a :
  direct o = true ->
  runState (CertiRocq_pipeline nid [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  declared_inductive (erased_program o p hwt hmap).1 ind mdecl idecl ->
  nth_error (map cstr_nargs (ind_ctors idecl)) c = Some a ->
  exists t info,
    dcon_to_tag (dcon_of_con ind c) (erased_tag_map o p hwt hmap) = Some t /\
    (anf_cenv r) ! t = Some info /\
    ctor_arity info = N.of_nat a /\
    ctor_ordinal info = N.of_nat (kind_rank (map cstr_nargs (ind_ctors idecl)) c).
Proof.
  intros hd hrun hdecl hc.
  have [hwf _] := CertiRocq_pipeline_wf _ _ _ _ _ _ _ _ _ hd hrun.
  have hext := CertiRocq_pipeline_cenv _ _ _ _ _ _ _ _ _ hd hrun.
  rewrite nth_error_map in hc. destruct nth_error as [cdecl|] eqn:hc' => //. injection hc as <-.
  destruct (declared_ctor_layout default_ctor_tag default_ind_tag _ _ _ _ _ _ hwf hdecl hc')
    as (t & info & h1 & h2 & h3 & h4).
  exists t, info. split => //. split => //. now apply hext.
Qed.

Lemma ctor_rep_of_constant cenv t info z :
  cenv ! t = Some info -> ctor_arity info = N.of_nat 0 -> Z.of_N (ctor_ordinal info) = z ->
  (z <=? LambdaANF_to_C.max_constant_ordinal)%Z = true ->
  LambdaANF_to_C.ctor_rep_of cenv t = compM.Ret (LambdaANF_to_C.Constant z).
Proof. intros h ha <- hz. by rewrite /LambdaANF_to_C.ctor_rep_of h ha /= hz. Qed.

Lemma ctor_rep_of_block cenv t info z a :
  cenv ! t = Some info -> ctor_arity info = N.of_nat a -> a <> 0 -> Z.of_N (ctor_ordinal info) = z ->
  (z <=? LambdaANF_to_C.max_block_ordinal)%Z = true ->
  LambdaANF_to_C.ctor_rep_of cenv t = compM.Ret (LambdaANF_to_C.Block z a).
Proof.
  intros h ha hna <- hz. rewrite /LambdaANF_to_C.ctor_rep_of h ha.
  case: N.eqb_spec => [|_]; [lia|]. by rewrite hz Nat2N.id.
Qed.

(** How [String.t] and [Byte.byte] values are represented in C *)
Record string_layout (cenv : ctor_env) (tE tS : ctor_tag) (tb : nat -> ctor_tag) : Prop :=
  { sl_empty : LambdaANF_to_C.ctor_rep_of cenv tE = compM.Ret (LambdaANF_to_C.Constant 0);
    sl_cons : LambdaANF_to_C.ctor_rep_of cenv tS = compM.Ret (LambdaANF_to_C.Block 0 2);
    sl_byte : forall n, n < 256 ->
      LambdaANF_to_C.ctor_rep_of cenv (tb n) = compM.Ret (LambdaANF_to_C.Constant (Z.of_nat n)) }.

Definition byte_tag (tgm : conId_map) (n : nat) : ctor_tag :=
  match dcon_to_tag (dcon_of_con byte_ind n) tgm with Some t => t | None => 1%positive end.

Lemma max_constant_ordinal_256 : (256 <= LambdaANF_to_C.max_constant_ordinal)%Z.
Proof. apply Z.leb_le. reflexivity. Qed.

(** Hypotheses: [String.t] and [Byte.byte] are declared in the erased program with constructor
    arities [[0; 2]] and [repeat 0 256] (as for the erasure of [MetaRocq.Utils.bytestring]). *)
Theorem pipeline_string_layout nid dbg p o hwt hmap w r w' mdS idS mdB idB :
  direct o = true ->
  runState (CertiRocq_pipeline nid [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
  declared_inductive (erased_program o p hwt hmap).1 string_ind mdS idS ->
  map cstr_nargs (ind_ctors idS) = [0; 2] ->
  declared_inductive (erased_program o p hwt hmap).1 byte_ind mdB idB ->
  map cstr_nargs (ind_ctors idB) = repeat 0 256 ->
  exists tE tS,
    string_tags (erased_tag_map o p hwt hmap) tE tS (byte_tag (erased_tag_map o p hwt hmap)) /\
    string_layout (anf_cenv r) tE tS (byte_tag (erased_tag_map o p hwt hmap)).
Proof.
  intros hd hrun hS hSa hB hBa.
  have L := pipeline_ctor_layout _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hrun.
  destruct (L _ _ _ 0 0 hS) as (tE & iE & hE1 & hE2 & hE3 & hE4); [by rewrite hSa|].
  destruct (L _ _ _ 1 2 hS) as (tS & iS & hS1 & hS2 & hS3 & hS4); [by rewrite hSa|].
  rewrite hSa in hE4 hS4.
  have hb : forall n, n < 256 -> exists info,
    dcon_to_tag (dcon_of_con byte_ind n) (erased_tag_map o p hwt hmap) = Some (byte_tag (erased_tag_map o p hwt hmap) n) /\
    (anf_cenv r) ! (byte_tag (erased_tag_map o p hwt hmap) n) = Some info /\
    ctor_arity info = N.of_nat 0 /\ ctor_ordinal info = N.of_nat n.
  { intros n hn. destruct (L _ _ _ n 0 hB) as (t & info & h1 & h2 & h3 & h4).
    - rewrite hBa nth_error_repeat //.
    - exists info. rewrite /byte_tag h1 h4 hBa kind_rank_repeat0; [|lia]. easy. }
  exists tE, tS. split; split.
  - exact hE1.
  - exact hS1.
  - intros n hn. by destruct (hb n hn) as (? & ? & _).
  - apply: (ctor_rep_of_constant _ _ _ _ hE2 hE3); [by rewrite hE4|reflexivity].
  - apply: (ctor_rep_of_block _ _ _ _ _ hS2 hS3); [lia|by rewrite hS4|reflexivity].
  - intros n hn. destruct (hb n hn) as (info & _ & h2 & h3 & h4).
    apply: (ctor_rep_of_constant _ _ _ _ h2 h3); [by rewrite h4 nat_N_Z|].
    apply Z.leb_le. have := max_constant_ordinal_256. lia.
Qed.

(** Decidable fallback, to be run on a concrete compiled program *)
Definition rep_eqb (r : error LambdaANF_to_C.ctor_rep) (c : LambdaANF_to_C.ctor_rep) : bool :=
  match r, c with
  | compM.Ret (LambdaANF_to_C.Constant z), LambdaANF_to_C.Constant z' => Z.eqb z z'
  | compM.Ret (LambdaANF_to_C.Block z a), LambdaANF_to_C.Block z' a' => Z.eqb z z' && Nat.eqb a a'
  | _, _ => false
  end.

Lemma rep_eqb_spec r c : rep_eqb r c = true -> r = compM.Ret c.
Proof.
  destruct r as [|[z|z a]]; destruct c as [z'|z' a'] => //= h.
  - by apply Z.eqb_eq in h as ->.
  - move/andP: h => [/Z.eqb_eq -> /Nat.eqb_eq ->]. reflexivity.
Qed.

Definition check_string_layout (tgm : conId_map) (cenv : ctor_env) : bool :=
  match dcon_to_tag (dcon_of_con string_ind 0) tgm, dcon_to_tag (dcon_of_con string_ind 1) tgm with
  | Some tE, Some tS =>
    rep_eqb (LambdaANF_to_C.ctor_rep_of cenv tE) (LambdaANF_to_C.Constant 0) &&
    rep_eqb (LambdaANF_to_C.ctor_rep_of cenv tS) (LambdaANF_to_C.Block 0 2) &&
    forallb (fun n => match dcon_to_tag (dcon_of_con byte_ind n) tgm with
                      | Some t => rep_eqb (LambdaANF_to_C.ctor_rep_of cenv t)
                                    (LambdaANF_to_C.Constant (Z.of_nat n))
                      | None => false
                      end) (seq 0 256)
  | _, _ => false
  end.

Lemma check_string_layout_sound tgm cenv :
  check_string_layout tgm cenv = true ->
  exists tE tS, string_tags tgm tE tS (byte_tag tgm) /\ string_layout cenv tE tS (byte_tag tgm).
Proof.
  rewrite /check_string_layout.
  destruct (dcon_to_tag (dcon_of_con string_ind 0) tgm) as [tE|] eqn:hE => //.
  destruct (dcon_to_tag (dcon_of_con string_ind 1) tgm) as [tS|] eqn:hS => //.
  move/andP => [/andP [/rep_eqb_spec h1 /rep_eqb_spec h2] /forallb_forall hb].
  have hb' : forall n, n < 256 -> dcon_to_tag (dcon_of_con byte_ind n) tgm = Some (byte_tag tgm n) /\
    LambdaANF_to_C.ctor_rep_of cenv (byte_tag tgm n) = compM.Ret (LambdaANF_to_C.Constant (Z.of_nat n)).
  { intros n hn. have := hb n. rewrite in_seq /byte_tag. move=> h. specialize (h ltac:(lia)).
    case: (dcon_to_tag (dcon_of_con byte_ind n) tgm) h => // t h. split => //. now apply rep_eqb_spec. }
  exists tE, tS. split; split => // n hn; apply (hb' n hn).
Qed.
