(** * Readback of unboxed first-order values

    CertiRocq's pipeline unboxes the constructors of inductive types with one constructor of
    one argument ([EUnboxing], see [ErasureFirstorder.unbox_fo]): their values are represented
    by the value of their argument. The value alone does not say where constructors were
    unboxed: the readback is type-directed, as MetaRocq's [readback_at], which it extends.

    [readback_unboxed_at Σ Σer fuel T t] reads back the unboxed tree of constructors [t] at the
    expected PCUIC type [T]: where [T] is an inductive type whose constructor is unboxable in
    the erased environment [Σer], it puts the constructor back. A value can be unboxed several
    times in a row (a box of a box), so the readback takes fuel, of which a readback that
    succeeds has enough ([readback_unboxed_at_mono]).

    The constructors of the erased program are reordered by the inductive mapping [m]
    ([EReorderCstrs]): the readback puts back those of the source ([original_ordinal]).

    [readback_unboxed_at_compile] shows that it inverts [compile_value_box_mapping] followed
    by [unbox_fo] on the first-order values whose constructors are those of their expected
    types ([fo_value_unbox], a strengthening of MetaRocq's [fo_value_at]), when [m] is
    invertible on the constructors of [Σ] and does not move unboxed constructors
    ([readback_mapping_ok]). *)

From Stdlib Require Import ssreflect ssrbool List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.Erasure Require EAst EProgram EReorderCstrs.
From MetaRocq.ErasurePlugin Require Import ErasureCorrectness Readback.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From CertiRocq Require Export readback_unbox_defs.

Import ListNotations.

(** The inductive mapping [m] is invertible on the constructors of [Σ], and the constructor
    of an inductive type unboxed in [Σer] keeps its position *)
Definition readback_mapping_ok (Σ : global_env) (Σer : EAst.global_context)
  (m : EProgram.inductives_mapping) : Prop :=
  (forall ind n mdecl idecl cdecl, lookup_constructor Σ ind n = Some (mdecl, idecl, cdecl) ->
    original_ordinal m ind (EReorderCstrs.lookup_constructor_ordinal m ind n) = n) /\
  (forall ind, ErasureFirstorder.is_unboxable_ctor Σer ind 0 ->
    EReorderCstrs.lookup_constructor_ordinal m ind 0 = 0).

Section Readback.
  Context (Σ : global_env) (Σer : EAst.global_context) (m : EProgram.inductives_mapping).

  Notation unboxable ind := (ErasureFirstorder.is_unboxable_ctor Σer ind 0).

  (** [readback_args_with] and [readback_unboxed_at]: see [readback_unbox_defs.v] *)
  Local Notation readback_unboxed_at := (readback_unbox_defs.readback_unboxed_at Σ Σer m).

  (** ** Fuel *)

  Lemma readback_args_with_mono {V} (rb rb' : term -> V -> option term) lfuel ty args x :
    (forall A a x, rb A a = Some x -> rb' A a = Some x) ->
    readback_args_with rb lfuel ty args = Some x ->
    readback_args_with rb' lfuel ty args = Some x.
  Proof.
    intros hrb. induction args as [|a args IH] in ty, x |- *; cbn => //.
    destruct skip_lets => //. destruct (rb _ a) as [a'|] eqn:ha => //.
    rewrite (hrb _ _ _ ha). destruct readback_args_with eqn:hargs => //=.
    by rewrite (IH _ _ hargs).
  Qed.

  (** A readback that succeeds gives the same result with more fuel *)
  Lemma readback_unboxed_at_mono fuel fuel' T t x :
    fuel <= fuel' -> readback_unboxed_at fuel T t = Some x ->
    readback_unboxed_at fuel' T t = Some x.
  Proof.
    induction fuel as [|fuel IH] in fuel', T, t, x |- * => //.
    destruct fuel' as [|fuel']; [lia|]. intros hle h.
    have IH' : forall A a x, readback_unboxed_at fuel A a = Some x ->
      readback_unboxed_at fuel' A a = Some x by intros; apply IH => //; lia.
    move: h. cbn [readback_unbox_defs.readback_unboxed_at]. destruct decompose_app as [[] l] => //.
    destruct ErasureFirstorder.is_unboxable_ctor.
    - destruct lookup_constructor as [[[mdecl idecl] cdecl]|] => //.
      destruct skip_lets => //. destruct (readback_unboxed_at fuel _ t) eqn:ht => //=.
      by rewrite (IH' _ _ _ ht).
    - destruct t => //. destruct lookup_constructor as [[[mdecl idecl] cdecl]|] => //.
      destruct readback_args_with eqn:hargs => //=.
      by rewrite (readback_args_with_mono _ _ _ _ _ _ IH' hargs).
  Qed.

  (** ** First-order values at their expected types *)

  (** [fo_value_at], where the constructor of the value is one of the inductive type of the
      expected type, and is applied to one argument when the inductive is unboxed *)
  Inductive fo_value_unbox : term -> term -> Prop :=
  | fo_value_unbox_C T ind n u l args mdecl idecl cdecl :
    decompose_app T = (tInd ind u, l) ->
    lookup_constructor Σ ind n = Some (mdecl, idecl, cdecl) ->
    mdecl.(ind_npars) <= #|l| ->
    (unboxable ind -> n = 0 /\ #|args| = 1) ->
    fo_args_unbox (cstr_fuel mdecl cdecl)
      (cstr_args_type mdecl cdecl ind n u (firstn mdecl.(ind_npars) l)) args ->
    fo_value_unbox T (mkApps (tConstruct ind n u) (firstn mdecl.(ind_npars) l ++ args))
  with fo_args_unbox : nat -> term -> list term -> Prop :=
  | fo_args_unbox_nil lfuel ty : fo_args_unbox lfuel ty []
  | fo_args_unbox_cons lfuel ty na A B a args :
    skip_lets lfuel ty = tProd na A B ->
    fo_value_unbox A a ->
    fo_args_unbox lfuel (subst10 a B) args ->
    fo_args_unbox lfuel ty (a :: args).

  Scheme fo_value_unbox_mut := Induction for fo_value_unbox Sort Prop
    with fo_args_unbox_mut := Induction for fo_args_unbox Sort Prop.

  Lemma fo_value_unbox_at T v : fo_value_unbox T v -> fo_value_at Σ T v.
  Proof.
    apply (fo_value_unbox_mut (fun T v _ => fo_value_at Σ T v)
      (fun lfuel ty args _ => fo_args_at Σ lfuel ty args)).
    - intros. econstructor; eauto.
    - constructor.
    - intros. econstructor; eauto.
  Qed.

  (** ** The readback inverts the compilation *)

  Definition compile_unboxed (v : term) : EAst.term :=
    ErasureFirstorder.unbox_fo Σer (ErasureFirstorder.compile_value_box_mapping m Σ v).

  Lemma pcuic_lookup_inductive_pars_constructor ind n mdecl idecl cdecl :
    lookup_constructor Σ ind n = Some (mdecl, idecl, cdecl) ->
    pcuic_lookup_inductive_pars Σ ind = Some (ind_npars mdecl).
  Proof.
    rewrite /lookup_constructor /lookup_constructor_gen /lookup_inductive_gen
      /lookup_minductive_gen /pcuic_lookup_inductive_pars.
    destruct lookup_env as [[]|] => //.
    destruct nth_error => //. destruct nth_error => //.
    now intros [= -> _ _].
  Qed.

  Lemma compile_value_box_constructor ind n u l args mdecl idecl cdecl :
    lookup_constructor Σ ind n = Some (mdecl, idecl, cdecl) ->
    mdecl.(ind_npars) <= #|l| ->
    compile_value_box Σ (mkApps (tConstruct ind n u) (firstn mdecl.(ind_npars) l ++ args)) [] =
    EAst.tConstruct ind n (map (Basics.flip (compile_value_box Σ) []) args).
  Proof.
    intros hl hnp.
    rewrite (compile_value_box_mkApps (pcuic_lookup_inductive_pars_constructor _ _ _ _ _ hl)).
    rewrite app_nil_r map_app.
    have hlen : #|firstn (ind_npars mdecl) l| = ind_npars mdecl by rewrite length_firstn; lia.
    rewrite -{1}hlen -(length_map (Basics.flip (compile_value_box Σ) []) (firstn _ l)).
    by rewrite skipn_all_app.
  Qed.

  Lemma compile_value_box_mapping_constructor ind n u l args mdecl idecl cdecl :
    lookup_constructor Σ ind n = Some (mdecl, idecl, cdecl) ->
    mdecl.(ind_npars) <= #|l| ->
    ErasureFirstorder.compile_value_box_mapping m Σ
      (mkApps (tConstruct ind n u) (firstn mdecl.(ind_npars) l ++ args)) =
    EAst.tConstruct ind (EReorderCstrs.lookup_constructor_ordinal m ind n)
      (map (ErasureFirstorder.compile_value_box_mapping m Σ) args).
  Proof.
    intros hl hnp.
    rewrite /ErasureFirstorder.compile_value_box_mapping
      (compile_value_box_constructor _ _ _ _ _ _ _ _ hl hnp).
    cbn [EReorderCstrs.reorder]. by rewrite map_map.
  Qed.

  Context (hm : readback_mapping_ok Σ Σer m).

  (** The readback of the arguments, and when there is one argument, of the argument alone *)
  Definition args_readback (lfuel : nat) (ty : term) (args : list term) :=
    exists n, forall fuel, n <= fuel ->
      readback_args_with (readback_unboxed_at fuel) lfuel ty (map compile_unboxed args) =
        Some args /\
      (forall na A B a, args = [a] -> skip_lets lfuel ty = tProd na A B ->
        readback_unboxed_at fuel A (compile_unboxed a) = Some a).

  Lemma readback_unboxed_at_compile T v :
    fo_value_unbox T v ->
    exists n, forall fuel, n <= fuel -> readback_unboxed_at fuel T (compile_unboxed v) = Some v.
  Proof.
    intros h.
    apply (fo_value_unbox_mut
      (fun T v _ => exists n, forall fuel, n <= fuel ->
        readback_unboxed_at fuel T (compile_unboxed v) = Some v)
      (fun lfuel ty args _ => args_readback lfuel ty args)); auto.
    - intros T' ind n u l args mdecl idecl cdecl hT hl hnp hunb _ [k IH].
      exists (S k). intros [|fuel] hfuel; [lia|]. have hfm : k <= fuel by lia.
      rewrite /compile_unboxed (compile_value_box_mapping_constructor _ _ _ _ _ _ _ _ hl hnp).
      cbn [readback_unbox_defs.readback_unboxed_at]. rewrite hT.
      destruct (unboxable ind) eqn:hu.
      + (* the constructor was unboxed *)
        destruct (hunb eq_refl) as [-> hlen]. destruct args as [|a [|]] => //.
        rewrite ((proj2 hm) ind hu).
        cbn [ErasureFirstorder.unbox_fo map]. rewrite hu hl.
        destruct (IH fuel hfm) as [hargs IHa]. move: hargs IHa. cbn [map readback_args_with].
        (* the argument has a product type *)
        destruct skip_lets as [] => // _ IHa.
        by rewrite (IHa _ _ _ a eq_refl eq_refl).
      + (* it was not *)
        have hu' : ErasureFirstorder.is_unboxable_ctor Σer ind
            (EReorderCstrs.lookup_constructor_ordinal m ind n) = false
          by destruct EReorderCstrs.lookup_constructor_ordinal => //.
        rewrite ErasureFirstorder.unbox_fo_constr; first by rewrite hu'.
        cbv zeta. rewrite ((proj1 hm) _ _ _ _ _ hl) hl.
        destruct (IH fuel hfm) as [hargs _]. rewrite /compile_unboxed in hargs.
        by rewrite map_map hargs.
    - exists 0. intros fuel _. by split => // ? ? ? ? [=].
    - intros lfuel ty na A B a args hs _ [na' IHa] _ [nr IHr].
      exists (Nat.max na' nr). intros fuel hfuel.
      have ha : readback_unboxed_at fuel A (compile_unboxed a) = Some a by apply IHa; lia.
      split.
      + cbn. rewrite hs ha /=. by rewrite (proj1 (IHr fuel ltac:(lia))).
      + intros na'' A' B' a' [= <- ->]. rewrite hs => [= _ <- _]. exact ha.
  Qed.

  (** The readback is correct whatever the fuel, when it succeeds *)
  Corollary readback_unboxed_at_sound fuel T v x :
    fo_value_unbox T v ->
    readback_unboxed_at fuel T (compile_unboxed v) = Some x -> x = v.
  Proof.
    intros hv hx. destruct (readback_unboxed_at_compile T v hv) as [n hn].
    have h1 := readback_unboxed_at_mono fuel (Nat.max fuel n) _ _ _ ltac:(lia) hx.
    rewrite hn in h1; [lia|]. congruence.
  Qed.
End Readback.
