(** * Ordinals and arities of constructors in [convert_env], as seen by the C backend *)

From Stdlib Require Import ssreflect ssrbool ZArith NArith List Lia.
Require Import Common.Common Common.AstCommon Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed EProgram.
Require Import LambdaANF.term LambdaANF.state.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env anf_cenv.
Import ListNotations.

(** Whether a constructor of arity [a] is nullary *)
Definition nullary (a : nat) : bool := Nat.eqb a O.

(** The rank of the [n]-th constructor among those of the same kind, given the arities *)
Definition kind_rank (ars : list nat) (n : nat) : nat :=
  #|List.filter (fun b => nullary b == nullary (nth n ars O)) (firstn n ars)|.

Lemma kind_rank_0 ars : kind_rank ars O = O.
Proof. reflexivity. Qed.

Lemma kind_rank_S a ars n :
  kind_rank (a :: ars) (S n) =
  ((if nullary a == nullary (nth n ars O) then 1 else 0) + kind_rank ars n)%nat.
Proof. rewrite /kind_rank /=. by case: (_ == _). Qed.

Lemma dcon_to_tag_cons dc dc' it t dcm :
  dcon_to_tag dc ((dc', it, t) :: dcm) =
  match conId_dec dc dc' with left _ => Some t | right _ => dcon_to_tag dc dcm end.
Proof. reflexivity. Qed.

(** ** [convert_cnstrs] *)

Lemma convert_cnstrs_cenv_other tyname cct itC ind nCon unb box niT ce dcm t :
  ~ In t cct -> (convert_cnstrs tyname cct itC ind nCon unb box niT ce dcm).1 ! t = ce ! t.
Proof.
  induction cct as [|cn cct IH] in itC, nCon, unb, box, ce, dcm |- *;
    destruct itC as [|[cname ccn] itC]; cbn; auto.
  intros hn. rewrite IH; [now intros ?; apply hn; right|].
  rewrite M.gso //. intros ->. apply hn. now left.
Qed.

Lemma convert_cnstrs_dcm_other tyname cct itC ind nCon unb box niT ce dcm dc :
  (forall k, dc = (ind, k) -> (k < nCon)%N) ->
  dcon_to_tag dc (convert_cnstrs tyname cct itC ind nCon unb box niT ce dcm).2 =
  dcon_to_tag dc dcm.
Proof.
  induction cct as [|cn cct IH] in itC, nCon, unb, box, ce, dcm |- *;
    destruct itC as [|[cname ccn] itC] => //= hk.
  rewrite IH; [intros k hk'; specialize (hk k hk'); lia|].
  rewrite dcon_to_tag_cons. destruct conId_dec as [->|] => //.
  specialize (hk nCon eq_refl). lia.
Qed.

Lemma convert_cnstrs_in tyname cct itC ind nCon unb box niT ce dcm n t cst :
  NoDup cct -> nth_error cct n = Some t -> nth_error itC n = Some cst ->
  let r := convert_cnstrs tyname cct itC ind nCon unb box niT ce dcm in
  dcon_to_tag (ind, (nCon + N.of_nat n)%N) r.2 = Some t /\
  exists info, r.1 ! t = Some info /\ ctor_arity info = N.of_nat (CnstrArity cst) /\
    ctor_ordinal info =
      ((if nullary (CnstrArity cst) then unb else box) +
       N.of_nat (kind_rank (map CnstrArity itC) n))%N.
Proof.
  induction cct as [|cn cct IH] in n, itC, nCon, unb, box, ce, dcm |- *;
    destruct itC as [|[cname ccn] itC]; intros hnd ht hc; destruct n as [|n] => //=.
  - cbn in ht, hc. injection ht as <-. injection hc as <-. inversion hnd; subst. split.
    + rewrite convert_cnstrs_dcm_other; [intros k hk; injection hk as hk; subst k; lia|].
      rewrite dcon_to_tag_cons. destruct conId_dec as [|hne] => //. now rewrite N.add_0_r in hne.
    + eexists. rewrite convert_cnstrs_cenv_other // M.gss. split; [reflexivity|].
      cbn. split; [reflexivity|]. rewrite /kind_rank /= N.add_0_r. reflexivity.
  - cbn in ht, hc. inversion hnd; subst.
    destruct (IH itC (nCon + 1)%N (if Nat.eqb ccn 0 then unb + 1 else unb)%N
      (if Nat.eqb ccn 0 then box else box + 1)%N
      (M.set cn {| ctor_name := BasicAst.nNamed cname; ctor_ind_name := BasicAst.nNamed tyname;
        ctor_ind_tag := niT; ctor_arity := N.of_nat ccn;
        ctor_ordinal := if Nat.eqb ccn 0 then unb else box |} ce)
      (((ind, nCon), niT, cn) :: dcm) n H2 ht hc) as [hd (info & hi & ha & ho)].
    split.
    + move: hd. by have -> : (nCon + 1 + N.of_nat n = nCon + N.of_nat (S n))%N by lia.
    + exists info. split => //. split => //. rewrite ho kind_rank_S.
      have -> : nth n (map CnstrArity itC) O = CnstrArity cst by apply nth_error_nth; apply map_nth_error.
      rewrite /nullary. destruct (Nat.eqb ccn 0), (Nat.eqb (CnstrArity cst) 0) => /=; lia.
Qed.

(** ** [convert_typack] and [convert_env'] *)

Lemma fromN_ok n m :
  let '(l, n') := fromN n m in
  (n <= n')%positive /\ (forall t, In t l -> (n <= t < n')%positive) /\ NoDup l /\ #|l| = m.
Proof.
  induction m as [|m IH] in n |- *; cbn; [split; [lia|split; [easy|split; [constructor|easy]]]|].
  specialize (IH (n + 1)%positive). destruct fromN as [l nm]. destruct IH as (hle & hin & hnd & hlen).
  split; [lia|split; [|split; [constructor; [intros h; specialize (hin _ h); lia|exact hnd]|cbn; lia]]].
  intros t [<-|ht]; [lia|]. specialize (hin t ht). lia.
Qed.

Lemma convert_typack_other typ id n ie ce ct it dcm :
  let r := convert_typack typ id n (ie, ce, ct, it, dcm) in
  (ct <= r.1.1.2)%positive /\
  (forall t, (t < ct)%positive -> r.1.1.1.2 ! t = ce ! t) /\
  (forall dc, (forall j, dc.1 = mkInd id j -> j < n) -> dcon_to_tag dc r.2 = dcon_to_tag dc dcm).
Proof.
  induction typ as [|[itN itC] typ IH] in n, ie, ce, ct, it, dcm |- *; cbn; [easy|].
  have := fromN_ok ct #|itC|. destruct fromN as [cct ct'] => -[hle [hin _]].
  destruct convert_cnstrs as [ce' dcm'] eqn:hcv.
  destruct (IH (n + 1) (M.set it
    (combine cct (map (fun c : Cnstr => let (_, n) := c in N.of_nat n) itC)) ie)
    ce' ct' (Pos.succ it) dcm') as (hle' & hce & hdc).
  split; [lia|split].
  - intros t ht. rewrite hce; [lia|].
    have := convert_cnstrs_cenv_other itN cct itC (mkInd id n) 0 0 0 it ce dcm t.
    rewrite hcv. apply. intros h. specialize (hin t h). lia.
  - intros dc hdc'. rewrite hdc; [intros j hj; specialize (hdc' j hj); lia|].
    have := convert_cnstrs_dcm_other itN cct itC (mkInd id n) 0 0 0 it ce dcm dc.
    rewrite hcv. apply. intros k ->. specialize (hdc' n eq_refl). lia.
Qed.

Lemma convert_typack_in typ id n ie ce ct it dcm i ity c cst :
  nth_error typ i = Some ity -> nth_error (itypCnstrs ity) c = Some cst ->
  let r := convert_typack typ id n (ie, ce, ct, it, dcm) in
  exists t info,
    dcon_to_tag (mkInd id (n + i), N.of_nat c) r.2 = Some t /\
    r.1.1.1.2 ! t = Some info /\ (t < r.1.1.2)%positive /\
    ctor_arity info = N.of_nat (CnstrArity cst) /\
    ctor_ordinal info = N.of_nat (kind_rank (map CnstrArity (itypCnstrs ity)) c).
Proof.
  induction typ as [|[itN itC] typ IH] in n, ie, ce, ct, it, dcm, i |- *; intros hi hc;
    destruct i as [|i] => //=.
  - cbn in hi. injection hi as <-. cbn in hc.
    have := fromN_ok ct #|itC|. destruct fromN as [cct ct'] => -[hle [hin [hnd hlen]]].
    have [t ht] : exists t, nth_error cct c = Some t.
    { apply nth_error_Some_length in hc. destruct (nth_error cct c) eqn:h; [now eexists|].
      apply nth_error_None in h. lia. }
    have := convert_cnstrs_in itN cct itC (mkInd id n) 0 0 0 it ce dcm c t cst hnd ht hc.
    destruct convert_cnstrs as [ce' dcm'] eqn:hcv. cbn. intros [hd (info & hci & ha & ho)].
    destruct (convert_typack_other typ id (n + 1) (M.set it
      (combine cct (map (fun c : Cnstr => let (_, n) := c in N.of_nat n) itC)) ie)
      ce' ct' (Pos.succ it) dcm') as (hle' & hce & hdc).
    have htlt : (t < ct')%positive by apply hin; eapply nth_error_In; eauto.
    exists t, info. rewrite Nat.add_0_r hdc; [intros j hj; injection hj as <-; lia|]. rewrite hce //.
    split; [exact hd|split; [exact hci|split; [lia|split; [exact ha|]]]].
    rewrite ho. by case: nullary.
  - cbn in hi.
    have := fromN_ok ct #|itC|. destruct fromN as [cct ct'] => _.
    destruct convert_cnstrs as [ce' dcm'].
    have -> : n + S i = n + 1 + i by lia.
    now apply IH.
Qed.

Lemma convert_env'_other g ie ce ct it dcm :
  let r := convert_env' g (ie, ce, ct, it, dcm) in
  (ct <= r.1.1.2)%positive /\
  (forall t, (t < ct)%positive -> r.1.1.1.2 ! t = ce ! t) /\
  (forall dc, Forall (fun d => d.1 <> inductive_mind dc.1) g ->
     dcon_to_tag dc r.2 = dcon_to_tag dc dcm).
Proof.
  induction g as [|[id ty] g IH] in ie, ce, ct, it, dcm |- *; cbn; [easy|].
  have := convert_typack_other ty id 0 ie ce ct it dcm.
  destruct convert_typack as [[[[ie' ce'] ct'] it'] dcm']. cbn => -[hle [hce hdc]].
  destruct (IH ie' ce' ct' it' dcm') as (hle' & hce' & hdc').
  split; [lia|split].
  - intros t ht. rewrite hce' ?hce //. lia.
  - intros dc hf. inversion hf; subst. rewrite hdc' //. apply: hdc.
    intros j hj. destruct dc as [[mind k] c]; cbn in *. injection hj as -> ->. congruence.
Qed.

Lemma convert_env'_in g ie ce ct it dcm kn itp i ity c cst :
  wf_env_east g -> In (kn, itp) g ->
  nth_error itp i = Some ity -> nth_error (itypCnstrs ity) c = Some cst ->
  let r := convert_env' g (ie, ce, ct, it, dcm) in
  exists t info,
    dcon_to_tag (mkInd kn i, N.of_nat c) r.2 = Some t /\ r.1.1.1.2 ! t = Some info /\
    ctor_arity info = N.of_nat (CnstrArity cst) /\
    ctor_ordinal info = N.of_nat (kind_rank (map CnstrArity (itypCnstrs ity)) c).
Proof.
  induction g as [|[id ty] g IH] in ie, ce, ct, it, dcm |- *; intros hwf hin hi hc; [easy|].
  inversion hwf as [|? ? ? hwf' hfresh]; subst. cbn.
  destruct hin as [hin|hin].
  - injection hin as -> ->.
    have := convert_typack_in itp kn 0 ie ce ct it dcm i ity c cst hi hc.
    destruct convert_typack as [[[[ie' ce'] ct'] it'] dcm']. cbn; intros (t & info & hd & hci & hlt & hr).
    destruct (convert_env'_other g ie' ce' ct' it' dcm') as (_ & hce & hdc).
    exists t, info. split; [|split; [rewrite hce //|easy]].
    rewrite (hdc (mkInd kn i, N.of_nat c)) //.
  - destruct convert_typack as [[[[ie' ce'] ct'] it'] dcm']. now apply IH.
Qed.

(** ** The constructor environment of an inductive environment *)

Lemma top_ctor_layout dt dit g kn itp i ity c cst :
  wf_env_east g -> In (kn, itp) g ->
  nth_error itp i = Some ity -> nth_error (itypCnstrs ity) c = Some cst ->
  exists t info,
    dcon_to_tag (mkInd kn i, N.of_nat c) (top_tgm dt dit g) = Some t /\
    (top_cenv dt dit g) ! t = Some info /\
    ctor_arity info = N.of_nat (CnstrArity cst) /\
    ctor_ordinal info = N.of_nat (kind_rank (map CnstrArity (itypCnstrs ity)) c).
Proof.
  intros hwf hin hi hc. rewrite /top_tgm /top_cenv /convert_env.
  match goal with |- context [convert_env' g (?ie, ?ce, ?ct, ?it, ?dcm)] =>
    have := convert_env'_in g ie ce ct it dcm kn itp i ity c cst hwf hin hi hc end.
  destruct convert_env' as [[[[ie' ce'] ct'] it'] dcm']. cbn. eauto.
Qed.

Lemma lookup_env_east_In ie kn itp : lookup_env_east ie kn = Some itp -> In (kn, itp) ie.
Proof.
  induction ie as [|[k v] ie IH]; cbn; [easy|].
  case: (eqb_spec kn k) => [-> [= ->]|_ h]; [now left|right; auto].
Qed.

Lemma kind_rank_repeat0 m n : (n <= m)%nat -> kind_rank (repeat O m) n = n.
Proof.
  induction m as [|m IH] in n |- *; intros hn.
  - have -> : n = O by lia. apply kind_rank_0.
  - destruct n as [|n]; [apply kind_rank_0|].
    rewrite /= kind_rank_S nth_repeat IH /=; lia.
Qed.

(** The tag of the [c]-th constructor of a declared inductive and its ordinal and arity *)
Lemma declared_ctor_layout {efl : EEnvFlags} dt dit Σ ind mdecl idecl c cdecl :
  wf_glob Σ -> declared_inductive Σ ind mdecl idecl ->
  nth_error (ind_ctors idecl) c = Some cdecl ->
  exists t info,
    dcon_to_tag (ind, N.of_nat c) (top_tgm dt dit (inductive_env_east Σ)) = Some t /\
    (top_cenv dt dit (inductive_env_east Σ)) ! t = Some info /\
    ctor_arity info = N.of_nat (cstr_nargs cdecl) /\
    ctor_ordinal info = N.of_nat (kind_rank (map cstr_nargs (ind_ctors idecl)) c).
Proof.
  intros hwf [hm hi] hc. apply declared_minductive_ienv, lookup_env_east_In in hm.
  have hwfe : wf_env_east (inductive_env_east Σ) by eapply wf_env_inductive.
  destruct ind as [kn i]. cbn in *.
  edestruct (top_ctor_layout dt dit _ kn _ i (ibody_ityp idecl) c (cnstr_Cnstr cdecl) hwfe hm)
    as (t & info & hd & hci & har & hord).
  - rewrite /ibodies_itypPack nth_error_map hi //.
  - rewrite /ibody_ityp /= nth_error_map hc //.
  - exists t, info. rewrite hord /ibody_ityp /= map_map in hd hci har *. easy.
Qed.
