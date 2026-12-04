(** * Readback of the values computed by compiled programs

    The correctness theorems of CertiRocq relate the value [v] of the source program to the
    value [v_tgt] computed by the compiled program through relations: [obs_val] maps the
    constructors of the erased value to their LambdaANF tags, and, for values of first-order
    inductive types, [fo_value_ref] also skips the constructors unboxed by [EUnboxing].

    This file computes back: [readback_val] maps a LambdaANF value to the erased value that it
    represents, inverting [obs_val] on trees of constructors ([readback_val_obs_val]), and
    giving the unboxed tree of constructors of [fo_value_ref] ([readback_val_fo_value_ref]).
    It only needs the map of constructor tags, which is injective ([inj_conIdMap]). *)

From Stdlib Require Import ssreflect ssrbool List ZArith NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Erasure Require Import EAst EFirstorder.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env.
Require Import LambdaANF.term.
From CertiRocq Require Import pipeline_correctness.

Import ListNotations.

(** ** Constructors of tags *)

(** The constructor of the tag [tg]: the first constructor of [tgm] that [dcon_to_tag]
    maps to [tg]. *)
Definition has_tag (tgm : conId_map) (tg : ctor_tag) (e : dcon * ind_tag * ctor_tag) : bool :=
  let '(dc, _, _) := e in
  match dcon_to_tag dc tgm with
  | Some tg' => Pos.eqb tg' tg
  | None => false
  end.

Definition tag_to_dcon (tgm : conId_map) (tg : ctor_tag) : option dcon :=
  option_map (fun '(dc, _, _) => dc) (find (has_tag tgm tg) tgm).

Lemma tag_to_dcon_spec tgm dc tg :
  inj_conIdMap tgm -> dcon_to_tag dc tgm = Some tg -> tag_to_dcon tgm tg = Some dc.
Proof.
  intros hinj htag. rewrite /tag_to_dcon.
  destruct dc as [ind n].
  have [itag hin] := dcon_to_info_spec ind n tg tgm htag.
  destruct (find (has_tag tgm tg) tgm) as [[[dc' itag'] tg']|] eqn:hfind.
  - apply find_some in hfind as [_ hdc']. cbn in hdc' |- *.
    destruct (dcon_to_tag dc' tgm) as [tg''|] eqn:htag' => //.
    move/Pos.eqb_spec: hdc' => ?; subst tg''.
    f_equal. exact (hinj _ _ _ htag' htag).
  - have := find_none _ _ hfind _ hin. cbn. rewrite htag. by rewrite Pos.eqb_refl.
Qed.

(** ** Readback *)

Section Readback.
  Context (tgm : conId_map).

  (** The erased value that the LambdaANF value [v] represents: a tree of constructors.
      Functions are not read back. *)
  Fixpoint readback_val (v : val) : option EAst.term :=
    match v with
    | Vconstr tag vs =>
      match tag_to_dcon tgm tag with
      | Some (ind, c) =>
        let fix readback_vals (vs : list val) : option (list EAst.term) :=
          match vs with
          | [] => Some []
          | v :: vs =>
            match readback_val v, readback_vals vs with
            | Some t, Some ts => Some (t :: ts)
            | _, _ => None
            end
          end in
        option_map (EAst.tConstruct ind (N.to_nat c)) (readback_vals vs)
      | None => None
      end
    | Vprim p => Some (EAst.tPrim (prim_val_of_primitive_value p))
    | _ => None
    end.

  (** The readback of the arguments of a constructor *)
  Fixpoint readback_vals (vs : list val) : option (list EAst.term) :=
    match vs with
    | [] => Some []
    | v :: vs =>
      match readback_val v, readback_vals vs with
      | Some t, Some ts => Some (t :: ts)
      | _, _ => None
      end
    end.

  Lemma readback_val_constr tag vs :
    readback_val (Vconstr tag vs) =
    match tag_to_dcon tgm tag with
    | Some (ind, c) => option_map (EAst.tConstruct ind (N.to_nat c)) (readback_vals vs)
    | None => None
    end.
  Proof.
    (* the inner fixpoint is [readback_vals] *)
    cbn. by destruct tag_to_dcon as [[ind c]|].
  Qed.

  Lemma readback_vals_Forall2 (R : EAst.term -> val -> Prop) ts vs :
    Forall2 (fun t v => R t v /\ readback_val v = Some t) ts vs -> readback_vals vs = Some ts.
  Proof.
    induction 1 as [|t v ts vs [_ hv] _ IH]; cbn => //. by rewrite hv IH.
  Qed.

  Context (hinj : inj_conIdMap tgm).

  Lemma readback_val_tag ind c tag :
    dcon_to_tag (dcon_of_con ind c) tgm = Some tag ->
    tag_to_dcon tgm tag = Some (ind, N.of_nat c).
  Proof. exact (tag_to_dcon_spec tgm (dcon_of_con ind c) tag hinj). Qed.

  (** [readback_val] inverts [obs_val] on trees of constructors *)
  Lemma readback_val_obs_val Σw t :
    firstorder_evalue_block Σw t ->
    forall v, obs_val tgm t v -> readback_val v = Some t.
  Proof.
    induction 1 as [ind c args hl hargs IH] using firstorder_evalue_block_elim.
    intros v hobs. inversion hobs as [? ? ? tag vs htag hvs| | |]; subst;
      try (cbn in *; contradiction).
    rewrite readback_val_constr (readback_val_tag _ _ _ htag) Nnat.Nat2N.id.
    rewrite (readback_vals_Forall2 (obs_val tgm) args vs) //.
    clear -IH hvs. induction hvs as [|t v ts vs hv _ IHvs]; constructor.
    - inversion IH; subst. split; auto.
    - inversion IH; subst. auto.
  Qed.

  (** On values of first-order inductive types, [readback_val] gives the unboxed tree of
      constructors that [fo_value_ref] relates to the value *)
  Lemma readback_val_fo_value_ref Σ Σw t :
    firstorder_evalue_block Σw t ->
    forall v, fo_value_ref Σ tgm t v -> readback_val v = Some (ErasureFirstorder.unbox_fo Σ t).
  Proof.
    induction 1 as [ind c args hl hargs IH] using firstorder_evalue_block_elim.
    intros v href. inversion href as [? ? a v' hunb href'|? ? ? tag vs hnot htag hvs]; subst.
    - inversion IH as [|? ? IHa]; subst. cbn. rewrite hunb. exact (IHa _ href').
    - rewrite ErasureFirstorder.unbox_fo_constr //.
      rewrite readback_val_constr (readback_val_tag _ _ _ htag) Nnat.Nat2N.id.
      rewrite (readback_vals_Forall2 (fun _ _ => True) (map (ErasureFirstorder.unbox_fo Σ) args) vs) //.
      clear -IH hvs. induction hvs as [|t v ts vs hv _ IHvs]; cbn; constructor.
      + inversion IH; subst. split; auto.
      + inversion IH; subst. auto.
  Qed.
End Readback.
