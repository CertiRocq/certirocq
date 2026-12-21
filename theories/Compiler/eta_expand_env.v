(** * [EEtaExpand.eta_expand_env] and [EEtaExpand.eta_env_gen]

  The lemmas of MetaRocq on the eta-expanded environment are stated for
  [eta_env_gen Σ Σ]. Up to MetaRocq 9.1, [eta_expand_env Σ] is convertible to
  it; from MetaRocq#1423 on, [eta_expand_env] reads the constructor arities from
  an [EnvMap] and only equals it ([EEtaExpand.eta_expand_env_spec]). The proof of
  the equation below works with both versions. *)

From Stdlib Require Import ssreflect ssrbool List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames EnvMap.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EFirstorder.
From MetaRocq.Erasure Require EEtaExpand.
From MetaRocq.ErasurePlugin Require ETransform ErasureCorrectness ErasureFirstorder.

Lemma lookup_env_of_global_env Σ kn :
  EnvMap.lookup kn (EnvMap.of_global_env Σ) = lookup_env Σ kn.
Proof.
  induction Σ as [|[kn' d] Σ IH]; [reflexivity|].
  change (EnvMap.of_global_env ((kn', d) :: Σ)) with (EnvMap.add kn' d (EnvMap.of_global_env Σ)).
  cbn [lookup_env fst snd]. destruct (eqb_spec kn kn') as [->|neq].
  - apply EnvMap.lookup_add.
  - rewrite EnvMap.lookup_add_other //.
Qed.

Lemma eta_expand_env_eta_env_gen Σ :
  EEtaExpand.eta_expand_env Σ = EEtaExpand.eta_env_gen Σ Σ.
Proof.
  apply: map_ext => -[kn d]. rewrite /on_snd /=. congr pair.
  (* MetaRocq 9.1 has no goal left here *)
  all: apply: EEtaExpand.eta_decl_gen_ext => ind c.
  all: lazymatch goal with |- ?l = ?r => let l' := eval red in l in change (l' = r) end.
  all: rewrite lookup_env_of_global_env /lookup_constructor_pars_args /lookup_constructor
    /lookup_inductive /lookup_minductive.
  all: destruct lookup_env as [[]|] => //=; destruct nth_error => //=; destruct nth_error => //.
Qed.

Lemma eta_expand_env_lookup_constructor Σ ind c :
  lookup_constructor (EEtaExpand.eta_expand_env Σ) ind c = lookup_constructor Σ ind c.
Proof. rewrite eta_expand_env_eta_env_gen. apply EEtaExpand.lookup_constructor_eta_env_gen. Qed.

Lemma eta_expand_env_lookup_minductive Σ kn :
  lookup_minductive (EEtaExpand.eta_expand_env Σ) kn = lookup_minductive Σ kn.
Proof. rewrite eta_expand_env_eta_env_gen. apply EEtaExpand.lookup_minductive_eta_env_gen. Qed.

Lemma eta_expand_env_firstorder_evalue Σ t :
  firstorder_evalue Σ t -> firstorder_evalue (EEtaExpand.eta_expand_env Σ) t.
Proof. rewrite eta_expand_env_eta_env_gen. apply ETransform.firstorder_evalue_eta_env_gen. Qed.

Lemma eta_expand_env_preserves_inductives Σ Σ' :
  ErasureCorrectness.erase_preserves_inductives Σ Σ' ->
  ErasureCorrectness.erase_preserves_inductives Σ (EEtaExpand.eta_expand_env Σ').
Proof. rewrite eta_expand_env_eta_env_gen. apply ErasureFirstorder.erase_preserves_inductives_eta_env_gen. Qed.
