(** * Decidable hypotheses of [certirocq_fo_io] checked by [CertiRocq CompileIO]:
    [axiom_free_b], [expanded_check], [options_check] *)

From Stdlib Require Import List ListDec.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames EnvMap.
From MetaRocq.Template Require Import Ast TemplateEnvMap EtaExpand TemplateProgram ReflectAst.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC TemplateToPCUICExpanded.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICEtaExpand PCUICProgram.
From MetaRocq.ErasurePlugin Require Import Erasure ErasureFirstorder.
From Stdlib Require ssreflect ssrbool.
Import ListNotations.

(** ** Axiom-freeness *)

Definition axiom_free_b (Σ : Env.global_env) : bool :=
  forallb (fun d => match d.2 with
                    | Env.ConstantDecl cb => match cb.(Env.cst_body) with Some _ => true | None => false end
                    | Env.InductiveDecl _ => true
                    end) Σ.(Env.declarations).

Lemma axiom_free_b_sound Σ : axiom_free_b Σ -> axiom_free Σ.
Proof.
  intros h c decl hd. red in hd. unfold axiom_free_b in h.
  pose proof (proj1 (forallb_forall _ _) h _ hd) as h'. cbn in h'.
  destruct (Env.cst_body decl); [discriminate|discriminate h'].
Qed.

(** ** Eta-expansion of the main term (the plugin's wrapper) *)

Module ExpandedCheck.
Import ssreflect ssrbool.
(* Not the notations of PCUICAst, which redefine those of Template's Ast *)
Import PCUICAst(term(..)) PCUICAst.PCUICLookup PCUICAstUtils PCUICAst.PCUICEnvironment.

Definition rel0 (Γ : list nat) (n : nat) : bool :=
  match nth_error Γ n with Some 0 => true | _ => false end.

Definition ctor_app_check (Σ : global_env) (Γ : list nat) (t : term) : bool :=
  let (hd, args) := decompose_app t in
  match hd with
  | tConstruct ind c _ =>
    match lookup_constructor Σ ind c with
    | Some (mdecl, idecl, cdecl) =>
      (ind_npars mdecl + context_assumptions (cstr_args cdecl) <=? #|args|) &&
      forallb (fun a => match a with tRel n => rel0 Γ n | _ => false end) args
    | None => false
    end
  | _ => false
  end.

Fixpoint expb (Σ : global_env) (Γ : list nat) (t : term) : bool :=
  match t with
  | tConst _ _ => true
  | tLambda _ _ b => expb Σ (0 :: Γ) b
  | tLetIn _ d _ b => expb Σ Γ d && expb Σ (0 :: Γ) b
  | tApp (tConst _ _) (tRel n) => rel0 Γ n
  | _ => ctor_app_check Σ Γ t
  end.

Lemma rel0_sound Σ Γ n : rel0 Γ n -> PCUICEtaExpand.expanded Σ Γ (tRel n).
Proof.
  rewrite /rel0. destruct nth_error as [[|m]|] eqn:h => // _.
  exact (PCUICEtaExpand.expanded_tRel Σ Γ n 0 [] h (le_n 0) (Forall_nil _)).
Qed.

Lemma ctor_app_check_sound Σ Γ t : ctor_app_check Σ Γ t -> PCUICEtaExpand.expanded Σ Γ t.
Proof.
  rewrite /ctor_app_check. destruct (decompose_app t) as [hd args] eqn:he.
  rewrite (decompose_app_inv he).
  destruct hd => //. destruct lookup_constructor as [[[mdecl idecl] cdecl]|] eqn:hl => //.
  move/andP => [hlen hargs].
  eapply PCUICEtaExpand.expanded_tConstruct_app.
  - exact (PCUICTyping.declared_constructor_from_gen (lookup_constructor_declared_gen (id := (ind, n)) hl)).
  - move/Nat.leb_le: hlen. lia.
  - apply Forall_forall => a ha. move: hargs => /forallb_forall /(_ a ha).
    destruct a => //. apply rel0_sound.
Qed.

Lemma expb_sound Σ Γ t : expb Σ Γ t -> PCUICEtaExpand.expanded Σ Γ t.
Proof.
  induction t in Γ |- *.
  all: match goal with
       | |- is_true (expb _ _ (tConst _ _)) -> _ => intros _; constructor
       | |- is_true (expb _ _ (tLambda _ _ _)) -> _ => cbn => h; constructor; auto
       | |- is_true (expb _ _ (tLetIn _ _ _ _)) -> _ => cbn => /andP [h1 h2]; constructor; auto
       | |- is_true (expb _ _ (tApp _ _)) -> _ => idtac
       | |- _ => apply ctor_app_check_sound
       end.
  destruct t1; try apply ctor_app_check_sound.
  destruct t2; try apply ctor_app_check_sound.
  cbn => h.
  apply (PCUICEtaExpand.expanded_mkApps _ _ (tConst _ _) [tRel _]).
  - cbn. auto.
  - constructor.
  - constructor; [now apply rel0_sound | constructor].
Qed.

End ExpandedCheck.

Definition expanded_check (p : Env.program) : bool :=
  let q := trans_template_program p in
  ExpandedCheck.expb (PCUICProgram.global_env_ext_map_global_env_ext q.1).1 [] q.2.

Lemma expanded_check_sound p :
  expanded_check p ->
  PCUICEtaExpand.expanded
    (PCUICProgram.global_env_ext_map_global_env_ext (trans_template_program p).1).1 []
    (trans_template_program p).2.
Proof. apply ExpandedCheck.expb_sound. Qed.

(** ** Erasure options: untyped erasure, no extraction of inductive types (the only unsafe
    pass of CertiRocq's erasure, see [certirocq_post_metarocq_pipeline]) *)

Definition options_check (c : erasure_configuration) : bool :=
  negb c.(enable_typed_erasure) && negb c.(enable_unsafe).(inductives_extraction).

Lemma options_check_sound c :
  options_check c -> enable_typed_erasure c = false /\ inductives_extraction (enable_unsafe c) = false.
Proof.
  unfold options_check. destruct c as [[? [] ?] [] ? ? ? ?]; cbn; try discriminate.
  now split.
Qed.
