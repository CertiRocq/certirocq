(** * Readback of the values in the memory of compiled programs

    A program compiled by CertiRocq represents the constructors of inductive types in
    memory by their ordinals, numbered separately for the constructors without arguments,
    which are unboxed integers, and for the others, which are blocks of their arguments
    ([convert_env], see [ordinal_after]). The memory does not say of which inductive type a
    constructor is: [raw] is this shape of the values, and [raw_rep] relates it to the
    LambdaANF values, through the table of constructors [cenv] that gives their ordinals.

    [readback_raw_at] reads back a [raw] value at an expected PCUIC type, as
    [readback_unboxed_at] does for erased values: the type gives the inductive type of the
    constructor, whose ordinal gives the constructor ([decode_raw]).
    [readback_raw_at_unboxed] shows that both give the same result, on the values that the
    pipeline computes ([raw_of_obs_val]). *)

From Stdlib Require Import ssreflect ssrbool List Lia NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.Erasure Require EAst EProgram EReorderCstrs.
From MetaRocq.Erasure Require Import EFirstorder.
From MetaRocq.ErasurePlugin Require Import Readback.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
Require Import compcert.lib.Maps.
From CertiRocq.Common Require Import AstCommon.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env.
Require Import LambdaANF.term.
From CertiRocq Require Import pipeline_correctness readback_unbox.
From CertiRocq Require Export readback_defs.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.

Import ListNotations.

(** ** The shape of values in memory *)

(** [raw] ([readback_defs.v]) is the shape of the values in memory: a constructor without
    arguments is its ordinal, and the others are a block of their arguments whose header
    gives their ordinal *)
Inductive raw_rep (cenv : ctor_env) : LambdaANF.term.val -> raw -> Prop :=
| raw_rep_const tag info :
  M.get tag cenv = Some info ->
  ctor_arity info = 0%N ->
  raw_rep cenv (Vconstr tag []) (RConst (N.to_nat (ctor_ordinal info)))
| raw_rep_block tag info vs rs :
  M.get tag cenv = Some info ->
  vs <> [] ->
  ctor_arity info = N.of_nat #|vs| ->
  Forall2 (raw_rep cenv) vs rs ->
  raw_rep cenv (Vconstr tag vs) (RBlock (N.to_nat (ctor_ordinal info)) rs).

(** ** Constructors of ordinals *)

(** [find_ctor] and [decode_raw]: see [readback_defs.v] *)

Lemma find_ctor_spec ks c k c0 :
  nth_error ks c = Some k ->
  find_ctor (Nat.eqb k 0) ks (ordinal_after (firstn c ks) k) c0 = Some (c0 + c).
Proof.
  induction ks as [|k' ks IH] in c, c0 |- *; [by rewrite nth_error_nil|].
  destruct c as [|c]; cbn [nth_error].
  - intros [= <-]. clear IH. rewrite /ordinal_after Nat.add_0_r.
    case: k' => [|k'] /=; reflexivity.
  - intros h. move: (IH c (S c0) h) => {IH h}. rewrite /ordinal_after /= -plus_n_Sm.
    case: k' => [|k']; case: k => [|k] /= h; exact h.
Qed.

Lemma decode_raw_spec ie ind c pack ity k rs :
  lookup_env_east ie (inductive_mind ind) = Some pack ->
  nth_error pack (inductive_ind ind) = Some ity ->
  nth_error (ityp_arities ity) c = Some k ->
  let ord := ordinal_after (firstn c (ityp_arities ity)) k in
  decode_raw ie ind (if Nat.eqb k 0 then RConst ord else RBlock ord rs) =
    Some (c, if Nat.eqb k 0 then [] else rs).
Proof.
  intros h1 h2 h3 ord. rewrite /decode_raw h1 h2.
  have := find_ctor_spec _ _ _ 0 h3. rewrite -/ord.
  by case: (Nat.eqb k 0) => /= ->.
Qed.

(** ** Readback *)

Section Readback.
  Context (Σ : global_env) (Σer : EAst.global_context) (m : EProgram.inductives_mapping)
    (ie : ienv).

  (** [readback_raw_at]: see [readback_defs.v] *)
  Local Notation readback_raw_at := (readback_defs.readback_raw_at Σ Σer m ie).

  (** The erased tree of constructors that a [raw] value represents *)
  Inductive raw_of : EAst.term -> raw -> Prop :=
  | raw_of_constr ind c args r rs :
    decode_raw ie ind r = Some (c, rs) ->
    Forall2 raw_of args rs ->
    raw_of (EAst.tConstruct ind c args) r.

  Notation compile_unboxed := (compile_unboxed Σ Σer m).

  Context (hm : readback_mapping_ok Σ Σer m).

  (** On the values of their expected types, the readbacks of the [raw] value and of the
      erased value give the same result *)
  Lemma readback_raw_at_unboxed T v :
    fo_value_unbox Σ Σer T v ->
    forall r, raw_of (compile_unboxed v) r ->
    forall fuel, readback_raw_at fuel T r = readback_unboxed_at Σ Σer m fuel T (compile_unboxed v).
  Proof.
    intros h.
    apply (fo_value_unbox_mut Σ Σer
      (fun T v _ => forall r, raw_of (compile_unboxed v) r ->
        forall fuel, readback_raw_at fuel T r = readback_unboxed_at Σ Σer m fuel T (compile_unboxed v))
      (fun lfuel ty args _ =>
        (forall rs, Forall2 raw_of (map compile_unboxed args) rs -> forall fuel,
          readback_args_with (readback_raw_at fuel) lfuel ty rs =
          readback_args_with (readback_unboxed_at Σ Σer m fuel) lfuel ty (map compile_unboxed args)) /\
        (forall na A B a, args = [a] -> skip_lets lfuel ty = tProd na A B ->
          forall r, raw_of (compile_unboxed a) r ->
          forall fuel, readback_raw_at fuel A r = readback_unboxed_at Σ Σer m fuel A (compile_unboxed a))));
      auto.
    - intros T' ind n u l args mdecl idecl cdecl hT hl hnp hunb _ [IHargs IHa] r hr [|fuel] => //.
      move: hr. rewrite /readback_unbox.compile_unboxed
        (compile_value_box_mapping_constructor _ _ _ _ _ _ _ _ _ _ hl hnp).
      cbn [readback_defs.readback_raw_at readback_unboxed_at]. rewrite hT.
      destruct (ErasureFirstorder.is_unboxable_ctor Σer ind 0) eqn:hu.
      + (* the constructor was unboxed *)
        destruct (hunb eq_refl) as [-> hlen]. destruct args as [|a [|]] => //.
        rewrite ((proj2 hm) ind hu).
        cbn [ErasureFirstorder.unbox_fo map]. rewrite hu hl => hr.
        destruct skip_lets as [] eqn:hs => //.
        by rewrite (IHa _ _ _ a eq_refl eq_refl _ hr).
      + (* it was not *)
        have hu' : ErasureFirstorder.is_unboxable_ctor Σer ind
            (EReorderCstrs.lookup_constructor_ordinal m ind n) = false
          by destruct EReorderCstrs.lookup_constructor_ordinal => //.
        rewrite ErasureFirstorder.unbox_fo_constr; try by rewrite hu'.
        rewrite map_map => hr. inversion hr as [? ? ? ? rs hdec hrs]; subst.
        cbv zeta. rewrite hdec ((proj1 hm) _ _ _ _ _ hl) hl. by rewrite (IHargs _ hrs).
    - split; [|by move=> ? ? ? ? ?; discriminate].
      intros rs hrs. inversion hrs; subst. reflexivity.
    - intros lfuel ty na A B a args hs hva IHa hargs [IHr _]. split.
      + intros rs hrs fuel. inversion hrs as [|? r ? rs' hr hrs']; subst.
        cbn. rewrite hs (IHa _ hr).
        destruct (readback_unboxed_at Σ Σer m fuel A (compile_unboxed a)) as [a'|] eqn:ha => //=.
        (* the readback of [a] is correct *)
        have -> := readback_unboxed_at_sound Σ Σer m hm _ _ _ _ hva ha.
        by rewrite (IHr _ hrs').
      + intros na' A' B' a' [= <- ->]. rewrite hs => [= _ <- _]. exact IHa.
  Qed.

  (** The readback is correct, when it succeeds, and succeeds with enough fuel *)
  Corollary readback_raw_at_correct T v r :
    fo_value_unbox Σ Σer T v -> raw_of (compile_unboxed v) r ->
    (exists n, forall fuel, n <= fuel -> readback_raw_at fuel T r = Some v) /\
    (forall fuel x, readback_raw_at fuel T r = Some x -> x = v).
  Proof.
    intros hv hr. split.
    - destruct (readback_unboxed_at_compile Σ Σer m hm _ _ hv) as [n hn].
      exists n. intros fuel hfuel. rewrite (readback_raw_at_unboxed _ _ hv _ hr). exact (hn _ hfuel).
    - intros fuel x. rewrite (readback_raw_at_unboxed _ _ hv _ hr).
      exact (readback_unboxed_at_sound Σ Σer m hm _ _ _ _ hv).
  Qed.
End Readback.

(** ** The values of the pipeline *)

(** The memory representation of a LambdaANF value that represents an erased tree of
    constructors is the [raw] value of this tree *)
Lemma raw_of_obs_val default_tag default_itag ie Σw t :
  wf_env_east ie ->
  firstorder_evalue_block Σw t ->
  forall v r,
    obs_val (top_tgm default_tag default_itag ie) t v ->
    raw_rep (top_cenv default_tag default_itag ie) v r ->
    raw_of ie t r.
Proof.
  intros hwf.
  induction 1 as [ind c args hl hargs IH] using firstorder_evalue_block_elim.
  intros v r hobs hrep.
  inversion hobs as [? ? ? tag vs htag hvs| | | |]; subst; try (cbn in *; contradiction).
  destruct (convert_env_ctor _ _ _ _ _ _ hwf htag)
    as (pack & ity & k & info & h1 & h2 & h3 & h4 & h5 & h6).
  have hdec := decode_raw_spec _ _ _ _ _ _ [] h1 h2 h3. cbn zeta in hdec.
  inversion hrep as [? info' hget har| ? info' ? rs hget hne har hrs]; subst;
    rewrite h4 in hget; injection hget as <-; rewrite h6 Nnat.Nat2N.id.
  - (* a constructor without arguments *)
    have hk : k = 0 by lia. subst k. inversion hvs; subst.
    econstructor; [exact hdec|constructor].
  - (* a block *)
    have hk : Nat.eqb k 0 = false.
    { apply/Nat.eqb_spec. destruct vs => //. cbn in har. lia. }
    have hdec' := decode_raw_spec _ _ _ _ _ _ rs h1 h2 h3. cbn zeta in hdec'.
    rewrite hk in hdec'. econstructor; [exact hdec'|].
    clear -IH hvs hrs. induction hvs as [|t v ts vs hv _ IHvs] in rs, hrs, IH |- *;
      inversion hrs as [|? r ? rs' hr hrs']; subst; constructor.
    + inversion IH; subst. eauto.
    + inversion IH; subst. eauto.
Qed.
