(** * The table of first-order types of a PCUIC environment

    Arguments at propositional parameters and at indices are unconstrained. *)

From Stdlib Require Import Program ssreflect ssrbool List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.Utils Require Import MRRelations.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive
  PCUICReduction PCUICLiftSubst PCUICUnivSubst PCUICSigmaCalculus PCUICClosed PCUICClosedTyp
  PCUICReflect PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICTyping PCUICGlobalEnv PCUICInversion PCUICGeneration
  PCUICConfluence PCUICConversion PCUICContextSubst PCUICSubstitution
  PCUICCumulativity PCUICSR PCUICSafeLemmata
  PCUICValidity PCUICPrincipality PCUICElimination
  PCUICOnFreeVars PCUICWellScopedCumulativity PCUICSN PCUICClassification
  PCUICArities PCUICSpine PCUICInductives PCUICInductiveInversion PCUICFirstorder PCUICFirstorderGen.
From MetaRocq.PCUIC Require PCUICWcbvEval PCUICContexts.
From MetaRocq.ErasurePlugin Require ErasureCorrectness.
From MetaRocq.ErasurePlugin Require Import ErasureFirstorderGen.
From CertiRocq.Compiler Require erasure_fo_exact.
From CertiRocq.Compiler Require Import fo_sig.

Import ListNotations.

Section Keys.
  Context (Σ : global_env) (mind : kername) (n : nat) (params : context) (pars : list fo_ty).

  Definition npars_of (i : inductive) : nat :=
    match lookup_env Σ (inductive_mind i) with
    | Some (InductiveDecl m) => #|ind_params m|
    | _ => 0
    end.

  (** The key of an inductive applied to arguments of keys [ks] (in order). *)
  Definition mk_key (i : inductive) (ks : list fo_ty) : fo_ty :=
    FoTy i (List.rev (firstn (npars_of i) ks)).

  Definition rel_idx (t : term) := match t with tRel x => x | _ => 0 end.

  (** Head and argument keys of a spine ([fo_spine0]) at depth [k] *)
  Fixpoint spine_key (k : nat) (t : term) : option (inductive × list fo_ty) :=
    match t with
    | tRel x =>
      if (k + #|params| <=? x) && (x <? k + #|params| + n)
      then Some (mkInd mind (n - S (x - (k + #|params|))), []) else None
    | tInd ind _ => Some (ind, [])
    | tApp f a =>
      let ka := if is_type_param params k a then nth (rel_idx a - k) pars FoAny
        else match spine_key k a with Some (i, ks) => mk_key i ks | None => FoAny end in
      match spine_key k f with Some (i, ks) => Some (i, ks ++ [ka]) | None => None end
    | _ => None
    end.

  (** The key of a scheme ([fo_scheme0]) at depth [k] *)
  Definition sch_key (k : nat) (t : term) : fo_ty :=
    if is_type_param params k t then nth (rel_idx t - k) pars FoAny
    else match spine_key k t with Some (i, ks) => mk_key i ks | None => FoAny end.

  Lemma spine_key_tApp k f a :
    spine_key k (tApp f a) =
      match spine_key k f with Some (i, ks) => Some (i, ks ++ [sch_key k a]) | None => None end.
  Proof. reflexivity. Qed.

  (** The key of a constructor argument: [FoErased] for proofs *)
  Definition fld_key (k : nat) (t : term) : fo_ty :=
    if prop_head (declarations Σ) params k t then FoErased else sch_key k t.

  (** Keys of the arguments [Γ] (first argument first), starting at depth [k] *)
  Fixpoint keys_of (k : nat) (Γ : list context_decl) : list fo_ty :=
    match Γ with
    | [] => []
    | d :: Γ => fld_key k (decl_type d) :: keys_of (S k) Γ
    end.

  Lemma keys_of_app k Γ Γ' : keys_of k (Γ ++ Γ') = keys_of k Γ ++ keys_of (k + #|Γ|) Γ'.
  Proof.
    elim: Γ k => [|d Γ IH] k /=; first by rewrite Nat.add_0_r.
    by rewrite IH Nat.add_succ_r.
  Qed.

End Keys.

(** Constructor argument schemes applied to their parameters; arguments at propositional
    parameters and at indices are arbitrary. *)
Section Scheme0.
  Context (Σb : list (kername × bool)) (Σd : global_declarations) (ninds : nat) (params : context).

  Fixpoint fo_spine0 (k : nat) (t : term) : option (context × nat) :=
    match t with
    | tRel x =>
      if (k + #|params| <=? x) && (x <? k + #|params| + ninds) then Some (params, #|params|)
      else None
    | tInd (mkInd kn _) _ =>
      match plookup_env Σb kn, lookup_global Σd kn with
      | Some true, Some (InductiveDecl m) => Some (ind_params m, #|ind_params m|)
      | _, _ => None
      end
    | tApp f a =>
      match fo_spine0 k f with
      | Some (ps, 0) => Some (ps, 0)
      | Some (ps, S m) =>
        let sch := is_type_param params k a ||
          match fo_spine0 k a with Some (_, 0) => true | _ => false end in
        if sch || block_free_arg ps m then Some (ps, m) else None
      | None => None
      end
    | _ => None
    end.

  Definition fo_shead0 k t := match fo_spine0 k t with Some (_, 0) => true | _ => false end.

  Definition fo_scheme0 k t := is_type_param params k t || fo_shead0 k t.
End Scheme0.

Definition ctor_ok (Σ : global_env) (m : mutual_inductive_body) (c : constructor_body) : bool :=
  alli (fun k d => fo_scheme0 (firstorder_env_gen Σ) (declarations Σ) #|ind_bodies m| (ind_params m) k (decl_type d) ||
    prop_head (declarations Σ) (ind_params m) k (decl_type d)) 0 (List.rev (cstr_args c)).

(** The constructors of a key *)
Definition entry_of (Σ : global_env) (key : fo_ty) : option (list fo_ctor) :=
  match key with
  | FoTy i pars =>
    match lookup_env Σ (inductive_mind i) with
    | Some (InductiveDecl m) =>
      match nth_error (ind_bodies m) (inductive_ind i) with
      | Some ob =>
        if forallb (ctor_ok Σ m) (ind_ctors ob) then
          Some (map (fun c => mk_fo_ctor (cstr_name c)
            (keys_of Σ (inductive_mind i) #|ind_bodies m| (ind_params m) pars 0 (List.rev (cstr_args c))))
            (ind_ctors ob))
        else None
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

Lemma entry_of_ok Σ i pars cs m :
  entry_of Σ (FoTy i pars) = Some cs ->
  lookup_env Σ (inductive_mind i) = Some (InductiveDecl m) ->
  forall ob, nth_error (ind_bodies m) (inductive_ind i) = Some ob ->
  forallb (ctor_ok Σ m) (ind_ctors ob).
Proof. rewrite /entry_of => + hl ob hob. rewrite hl hob. by case: forallb. Qed.

(** Worklist closure of the roots, skipping proofs. Fails on non-uniform nested types (infinitely
    many keys). *)
Fixpoint build_aux (Σ : global_env) (fuel : nat) (todo : list fo_ty) (acc : fo_sig) : option fo_sig :=
  match fuel with
  | 0 => None
  | S fuel =>
    match todo with
    | [] => Some acc
    | k :: todo =>
      if isSome (sig_lookup acc k) || (k == FoErased) then build_aux Σ fuel todo acc
      else match entry_of Σ k with
        | Some cs => build_aux Σ fuel (todo ++ flat_map fc_args cs) ((k, cs) :: acc)
        | None => None
        end
    end
  end.

Definition table_fuel := 4096.

Definition build_sig (Σ : global_env) (roots : list fo_ty) : option fo_sig :=
  build_aux Σ table_fuel roots [].

(** Every entry is computed by [entry_of]. *)
Definition sig_sound (Σ : global_env) (sig : fo_sig) :=
  forall k cs, sig_lookup sig k = Some cs -> entry_of Σ k = Some cs.

Lemma build_aux_sound Σ fuel todo acc sig :
  sig_sound Σ acc -> build_aux Σ fuel todo acc = Some sig -> sig_sound Σ sig.
Proof.
  elim: fuel todo acc => [|fuel IH] [|k todo] acc //= hacc.
  - by move=> [<-].
  - case: (isSome _ || _); first exact: IH.
    case he: entry_of => [cs|] //. apply: IH => k' cs' /=.
    case: (eqb_specT k k') => [<- [<-]|_] //. exact: hacc.
Qed.

Lemma build_sig_sound Σ roots sig : build_sig Σ roots = Some sig -> sig_sound Σ sig.
Proof. apply: build_aux_sound => //. Qed.

Lemma sig_sound_erased Σ sig : sig_sound Σ sig -> sig_lookup sig FoErased = None.
Proof. move=> h. case e: sig_lookup => [cs|] //. by move: (h _ _ e). Qed.

(** First-order types with their keys: [fo_type_inst] with the keys of the type parameters. *)
Inductive fo_den {cf : checker_flags} (Σ : global_env_ext) : term -> fo_ty -> Prop :=
| fo_den_C T ind u args mdecl pars :
  Σ ;;; [] ⊢ T = mkApps (tInd ind u) args ->
  firstorder_ind_gen Σ ind ->
  lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
  (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
    nth_error (List.rev (firstn #|ind_params mdecl| args)) p = Some a ->
    exists k, nth_error pars p = Some k /\ fo_den Σ a k) ->
  fo_den Σ T (FoTy ind pars).

Lemma nth_error_firstn_if {A} n (l : list A) j :
  nth_error (firstn n l) j = if j <? n then nth_error l j else None.
Proof.
  elim: n l j => [|n IH] [|x l] [|j] //=; try by case: (_ <? _).

Qed.

Definition sort_param (Σ : global_env) (i : inductive) (j : nat) : bool :=
  match lookup_env Σ (inductive_mind i) with
  | Some (InductiveDecl m) =>
    match nth_error (List.rev (ind_params m)) j with Some d => is_sort (decl_type d) | None => true end
  | _ => true
  end.

Section Den.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

  Lemma fo_den_type_inst T k : fo_den Σ T k -> fo_type_inst Σ T.
  Proof.
    revert T k. fix IH 3. intros T k [T' ind u args mdecl pars c hfo hl hpars].
    econstructor; tea. intros p d a hp hs hn.
    destruct (hpars p d a hp hs hn) as [k' [_ hk]]. exact (IH _ _ hk).
  Qed.

  Lemma fo_den_conv T T' k : Σ ;;; [] ⊢ T = T' -> fo_den Σ T' k -> fo_den Σ T k.
  Proof.
    intros c h. destruct h as [T'' ind u args mdecl pars c' hfo hl hpars].
    econstructor; tea. eapply ws_cumul_pb_trans; tea.
  Qed.

  Lemma fo_den_inv t T k :
    Σ ;;; [] |- t : T -> fo_den Σ T k ->
    exists ind u args mdecl pars, k = FoTy ind pars /\ ∥ Σ ;;; [] |- t : mkApps (tInd ind u) args ∥ /\
      firstorder_ind_gen Σ ind /\
      lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) /\
      (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
        nth_error (List.rev (firstn #|ind_params mdecl| args)) p = Some a ->
        exists k, nth_error pars p = Some k /\ fo_den Σ a k).
  Proof.
    intros ht hT. destruct hT as [T' ind u args mdecl pars c hfo hl hpars].
    eapply ws_cumul_pb_Ind_r_inv in c as [u' [l' [red _ conv]]].
    exists ind, u', l', mdecl, pars. split => //. split; [sq; eapply type_reduction; tea; apply red|].
    split => //. split => //.
    intros p d a hp hs hn.
    have conv' : ws_cumul_pb_terms Σ [] (List.rev (firstn #|ind_params mdecl| l'))
      (List.rev (firstn #|ind_params mdecl| args)).
    { eapply All2_rev. now eapply All2_firstn. }
    destruct (All2_nth_error_Some _ _ conv' hn) as [a' [hn' ca]].
    destruct (hpars _ _ _ hp hs hn') as [k [hk ha]].
    exists k; split => //. eapply fo_den_conv; tea.
  Qed.

  Lemma fo_den_mkApps ind u l ks mdecl :
    closedn 0 (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
    #|ks| = #|l| ->
    (forall j a k, j < #|ind_params mdecl| -> nth_error l j = Some a -> nth_error ks j = Some k ->
      fo_den Σ a k) ->
    fo_den Σ (mkApps (tInd ind u) l) (mk_key Σ ind ks).
  Proof.
    intros cl hfo hlk hlen hl.
    rewrite /mk_key /npars_of hlk.
    econstructor; tea.
    - apply ws_cumul_pb_refl; [now cbn|]. now eapply closedn_on_free_vars.
    - intros p d a _ _ hn.
      have hp : p < #|firstn #|ind_params mdecl| l|.
      { apply nth_error_Some_length in hn. by rewrite List.length_rev in hn. }
      rewrite nth_error_rev in hn; [|by rewrite List.length_rev]. rewrite ?rev_involutive ?List.rev_involutive ?length_rev ?List.length_rev in hn.
      set j := #|firstn #|ind_params mdecl| l| - S p in hn.
      have hj : j < #|ind_params mdecl| /\ j < #|l|.
      { rewrite length_firstn in hp. rewrite /j length_firstn. lia. }
      rewrite nth_error_firstn_if in hn. case: (Nat.ltb_spec j #|ind_params mdecl|) hn => // _ hn.
      case hk: (nth_error ks j) => [k|].
      2:{ apply nth_error_None in hk. lia. }
      exists k. split; [|exact (hl j a k (proj1 hj) hn hk)].
      rewrite nth_error_rev. 2:{ rewrite List.length_rev !length_firstn hlen. rewrite length_firstn in hp. lia. }
      rewrite List.rev_involutive List.length_rev nth_error_firstn_if !length_firstn hlen.
      have <- : j = Nat.min #|ind_params mdecl| #|l| - S p by rewrite /j length_firstn.
      case: Nat.ltb_spec => //; lia.
  Qed.
  (** Parameters of sorts need keys, others (e.g. predicates) are arbitrary. *)
  Lemma fo_den_mkApps_root ind u l ks mdecl :
    closedn 0 (mkApps (tInd ind u) l) ->
    plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true ->
    lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) ->
    #|ks| = #|l| -> #|ind_params mdecl| <= #|l| ->
    (forall j a k, j < #|ind_params mdecl| -> sort_param Σ ind j ->
      nth_error l j = Some a -> nth_error ks j = Some k -> fo_den Σ a k) ->
    fo_den Σ (mkApps (tInd ind u) l) (mk_key Σ ind ks).
  Proof.
    intros cl hfo hlk hlen hle hl.
    rewrite /mk_key /npars_of hlk.
    econstructor; tea.
    - apply ws_cumul_pb_refl; [now cbn|]. now eapply closedn_on_free_vars.
    - intros p d a hp hs hn.
      have hpl : p < #|ind_params mdecl| by apply nth_error_Some_length in hp.
      have efl : #|firstn #|ind_params mdecl| l| = #|ind_params mdecl| by rewrite length_firstn; lia.
      rewrite nth_error_rev in hn; [|by rewrite List.length_rev efl]. rewrite ?List.rev_involutive ?List.length_rev efl in hn.
      set j := #|ind_params mdecl| - S p in hn.
      have hj : j < #|ind_params mdecl| by rewrite /j; lia.
      rewrite nth_error_firstn_if in hn. case: (Nat.ltb_spec j #|ind_params mdecl|) hn => // _ hn.
      case hk: (nth_error ks j) => [k|].
      2:{ apply nth_error_None in hk. lia. }
      exists k. split.
      + rewrite nth_error_rev. 2:{ rewrite List.length_rev !length_firstn hlen. lia. }
        rewrite List.rev_involutive List.length_rev nth_error_firstn_if !length_firstn hlen.
        have -> : Nat.min #|ind_params mdecl| #|l| = #|ind_params mdecl| by lia.
        have <- : j = #|ind_params mdecl| - S p by [].
        case: Nat.ltb_spec => //; lia.
      + apply: (hl j a k hj) => //. rewrite /sort_param hlk nth_error_rev; last by rewrite List.length_rev.
        rewrite List.rev_involutive List.length_rev.
        have -> : #|ind_params mdecl| - S j = p by rewrite /j; lia.
        by rewrite hp.
  Qed.
End Den.

(** Invariance of the scheme checks and keys under universe instances *)
Lemma is_type_param_subst_instance params k u t :
  is_type_param params k (subst_instance u t) = is_type_param params k t.
Proof. by case: t. Qed.

Lemma rel_idx_subst_instance u t : rel_idx (subst_instance u t) = rel_idx t.
Proof. by case: t. Qed.

Lemma fo_spine_subst_instance Σb Σd n params k u t :
  fo_spine0 Σb Σd n params k (subst_instance u t) = fo_spine0 Σb Σd n params k t.
Proof.
  elim: t => //=.
  - move=> f IHf a IHa. by rewrite IHf IHa is_type_param_subst_instance.
Qed.

Lemma spine_key_subst_instance Σ mind n params pars k u t :
  spine_key Σ mind n params pars k (subst_instance u t) = spine_key Σ mind n params pars k t.
Proof.
  elim: t => //=. move=> f IHf a IHa.
  by rewrite IHf IHa is_type_param_subst_instance rel_idx_subst_instance.
Qed.

Lemma sch_key_subst_instance Σ mind n params pars k u t :
  sch_key Σ mind n params pars k (subst_instance u t) = sch_key Σ mind n params pars k t.
Proof.
  by rewrite /sch_key is_type_param_subst_instance rel_idx_subst_instance spine_key_subst_instance.
Qed.

Section Spec.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
  Context (Σb : list (kername × bool)) (n : nat) (params : context) (mind : kername)
    (iss ps : list term) (pars : list fo_ty).
  Context (hΣb : forall kn, plookup_env Σb kn = Some true ->
    plookup_env (firstorder_env_gen Σ) kn = Some true)
    (hmind : 0 < n -> plookup_env (firstorder_env_gen Σ) mind = Some true)
    (his : #|iss| = n)
    (hisind : forall b t, nth_error iss b = Some t -> exists ui, t = tInd (mkInd mind (n - S b)) ui)
    (Σd : global_declarations) (hΣd : forall kn d, lookup_global Σd kn = Some d -> lookup_env Σ kn = Some d)
    (hmindp : 0 < n -> forall m, lookup_env Σ mind = Some (InductiveDecl m) -> ind_params m = params)
    (hps : #|ps| = #|params|)
    (hpars : forall p d a, nth_error params p = Some d -> is_sort (decl_type d) ->
      nth_error ps p = Some a -> fo_den Σ a (nth p pars FoAny)).

  Definition fo_inst s k A := subst0 s (subst ps k (subst iss (#|params| + k) A)).

  Notation spine_key := (spine_key Σ mind n params pars).
  Notation sch_key := (sch_key Σ mind n params pars).

  Lemma is_type_param_inst_key s k A :
    #|s| = k -> is_type_param params k A ->
    fo_den Σ (fo_inst s k A) (nth (rel_idx A - k) pars FoAny).
  Proof.
    intros hs. destruct A => //=. move/andP => [/andP [/Nat.leb_le h1 /Nat.ltb_lt h2]].
    destruct nth_error as [d|] eqn:hd => // hsort.
    rewrite /fo_inst subst_rel_lt; [|lia].
    destruct (nth_error ps (n0 - k)) as [a|] eqn:ha.
    2:{ apply nth_error_None in ha. lia. }
    rewrite (subst_rel_eq _ _ _ _ _ ha); [|lia].
    rewrite simpl_subst_k; [|by rewrite hs]. eapply hpars; tea.
  Qed.

  Lemma fo_spine_inst_key s k A ps' r :
    #|s| = k -> closedn 0 (fo_inst s k A) -> fo_spine0 Σb Σd n params k A = Some (ps', r) ->
    exists ind ui l ks mdecl, fo_inst s k A = mkApps (tInd ind ui) l /\
      spine_key k A = Some (ind, ks) /\ #|ks| = #|l| /\
      plookup_env (firstorder_env_gen Σ) (inductive_mind ind) = Some true /\
      lookup_env Σ (inductive_mind ind) = Some (InductiveDecl mdecl) /\
      ind_params mdecl = ps' /\ r = #|ps'| - #|l| /\
      forall j a kk, j < #|ps'| -> sort_param Σ ind j -> nth_error l j = Some a ->
        nth_error ks j = Some kk -> fo_den Σ a kk.
  Proof.
    intros hs. induction A in ps', r |- * => //=.
    - intros _. case: ifP => // /andP [/Nat.leb_le h1 /Nat.ltb_lt h2] [= <- <-].
      destruct (nth_error iss (n0 - (#|params| + k))) as [t|] eqn:ht.
      2:{ apply nth_error_None in ht. lia. }
      destruct (hisind _ _ ht) as [ui ->].
      have hn : 0 < n by lia.
      destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ (hmind hn)) as [m'' [hlk _]].
      exists (mkInd mind (n - S (n0 - (#|params| + k)))), ui, [], [], m''. split.
      { rewrite /fo_inst (subst_rel_eq _ _ _ _ _ ht); [|lia]. reflexivity. }
      rewrite Nat.add_comm. split => //. split => //. split; [exact (hmind hn)|]. cbn.
      split => //. split; [exact (hmindp hn _ hlk)|]. split; [lia|]. move=> j a kk _ _. by case: j.
    - rewrite /fo_inst /= => /andP [clf cla].
      case hf: (fo_spine0 Σb Σd n params k A1) => [[ps1 r1]|] // hr.
      destruct (IHA1 _ _ clf hf) as [ind [ui [l [ks [mdecl [eq [hk [hlen [hl [hlk [hps1 [hr1 hfo]]]]]]]]]]]].
      have hsch : is_type_param params k A2 ||
          match fo_spine0 Σb Σd n params k A2 with Some (_, 0) => true | _ => false end ->
        fo_den Σ (fo_inst s k A2) (sch_key k A2).
      { rewrite /sch_key. case hp: is_type_param => /=; [move=> _; now apply is_type_param_inst_key|].
        case ha: (fo_spine0 Σb Σd n params k A2) => [[ps2 [|r2]]|] // _.
        destruct (IHA2 _ _ cla ha) as [ind' [ui' [l' [ks' [mdecl' [eq' [hk' [hlen' [hl' [hlk' [hps2 [hr2 hfo']]]]]]]]]]]].
        rewrite eq' hk'. apply: fo_den_mkApps_root; tea; first by rewrite -eq'.
        - rewrite hps2. lia.
        - by rewrite hps2. }
      exists ind, ui, (l ++ [fo_inst s k A2]), (ks ++ [sch_key k A2]), mdecl.
      have eqa : subst0 s (subst ps k (subst iss (#|params| + k) (tApp A1 A2))) =
        mkApps (tInd ind ui) (l ++ [fo_inst s k A2]).
      { rewrite mkApps_app -eq. reflexivity. }
      have hlen2 : #|ks ++ [sch_key k A2]| = #|l ++ [fo_inst s k A2]| by rewrite !length_app hlen.
      have hext : (#|l| < #|ps1| -> sort_param Σ ind #|l| -> fo_den Σ (fo_inst s k A2) (sch_key k A2)) ->
        forall j a kk, j < #|ps1| -> sort_param Σ ind j -> nth_error (l ++ [fo_inst s k A2]) j = Some a ->
          nth_error (ks ++ [sch_key k A2]) j = Some kk -> fo_den Σ a kk.
      { move=> h2 j a kk hj hsj. case: (Nat.ltb_spec j #|l|) => hjl.
        - rewrite nth_error_app1 // nth_error_app1 ?hlen //. exact: hfo.
        - rewrite nth_error_app2 // nth_error_app2 ?hlen // => ha hk'.
          have e0 : j - #|l| = 0.
          { apply nth_error_Some_length in ha. cbn in ha. lia. }
          rewrite e0 /= in ha hk'. case: ha => <-. case: hk' => <-.
          have ej : j = #|l| by lia. rewrite ej in hj hsj. by apply: h2. }
      rewrite hk. destruct r1 as [|m].
      + move: hr => [= <- <-].
        do 6 (split => //). split; [rewrite length_app /=; lia|].
        apply: hext => hlt. lia.
      + move: hr. case: ifP => // hs' [= <- <-].
        do 6 (split => //). split; [rewrite length_app /=; lia|].
        apply: hext => _ hsp. move/orP: hs' => [|hb]; first exact: hsch.
        move: hsp hb. rewrite /sort_param hlk /block_free_arg hps1 nth_error_rev_inv; last lia.
        have -> : #|ps1| - S #|l| = m by lia.
        case: (nth_error ps1 m) => [d|] //= ->. by rewrite andb_false_r.
    - destruct ind as [kn j] => _ /=. case hl: (plookup_env Σb kn) => [[]|] //.
      case hd: (lookup_global Σd kn) => [[|m]|] // [= <- <-].
      exists (mkInd kn j), ui, [], [], m. split => //. split => //. split => //. split; [exact (hΣb _ hl)|].
      split; [exact (hΣd _ _ hd)|]. split => //. split; [cbn; lia|]. move=> j' a kk _ _. by case: j'.
  Qed.

  Lemma fo_scheme_inst_key s k A :
    #|s| = k -> closedn 0 (fo_inst s k A) -> fo_scheme0 Σb Σd n params k A ->
    fo_den Σ (fo_inst s k A) (sch_key k A).
  Proof.
    intros hs cl. rewrite /fo_scheme0 /sch_key.
    case hp: is_type_param => /=; [move=> _; now apply is_type_param_inst_key|].
    rewrite /fo_shead0. case h: (fo_spine0 Σb Σd n params k A) => [[ps' [|r]]|] // _.
    destruct (fo_spine_inst_key s k A ps' 0 hs cl h) as [ind [ui [l [ks [mdecl [eq [hk [hlen [hl [hlk [hps' [hr hfo]]]]]]]]]]]].
    rewrite eq hk. apply: fo_den_mkApps_root; tea; first by rewrite -eq.
    - rewrite hps'. lia.
    - by rewrite hps'.
  Qed.

  (** Fields have [fo_den] types or are proofs at key [FoErased]. *)
  Definition fld_den kk f := exists F, ∥ Σ ;;; [] |- f : F ∥ /\ (fo_den Σ F kk \/
    kk = FoErased /\ exists s', ∥ Σ ;;; [] |- F : tUniv s' ∥ /\ Universe.is_propositional s').

  Lemma fo_fields_key {wfe : wf_ext Σ} (Δ : context) s u :
    (forall p d a, nth_error params p = Some d -> is_prop_arity (decl_type d) ->
      nth_error ps p = Some a -> exists Ar, ∥ Σ ;;; [] |- a : Ar ∥ /\ is_prop_arity Ar) ->
    subslet Σ [] s (subst_context ps 0 (subst_context iss #|params| (subst_instance u Δ))) ->
    assumption_context Δ ->
    alli (fun k d => fo_scheme0 Σb Σd n params k (decl_type d) ||
      prop_head (declarations Σ) params k (decl_type d)) 0 (List.rev Δ) ->
    Forall2 fld_den (keys_of Σ mind n params pars 0 (List.rev Δ)) (List.rev s).
  Proof.
    intros hppars. induction Δ as [|d Δ IH] in s |- *.
    - intros sl _ _. cbn in sl. depelim sl. constructor.
    - intros sl ha hal. depelim ha.
      have e : subst_instance u (vass na t :: Δ) = vass na (subst_instance u t) :: subst_instance u Δ
        by reflexivity.
      rewrite e !subst_context_snoc in sl.
      cbn [subst_decl map_decl option_map decl_body decl_type decl_name] in sl.
      depelim sl.
      have eq1 : #|subst_context iss #|params| (subst_instance u Δ)| + 0 = #|Δ| by len.
      have eq2 : #|subst_instance u Δ| + #|params| = #|params| + #|Δ| by len; lia.
      rewrite eq1 eq2 in t1.
      have hs : #|s| = #|Δ| by rewrite (subslet_length sl); len.
      rewrite /= alli_app /= in hal. move/andP: hal => [hal /andP [hd _]].
      rewrite List.length_rev in hd.
      rewrite /= keys_of_app /= ?List.length_rev ?Nat.add_0_l.
      apply Forall2_app; [now apply IH|]. constructor; [|constructor].
      exists (fo_inst s #|Δ| (subst_instance u t)); split; [now sq|].
      cbn in hd. rewrite Nat.add_0_r in hd. rewrite /fld_key /=.
      case hp: prop_head; [right; split => //|left].
      + have hty : isType Σ [] (PCUICFirstorderGen.fo_inst params u iss ps s #|Δ| t)
          by exact (PCUICValidity.validity t1).
        exact (prop_head_type (wfΣ := wfΣ) (declarations Σ) n params u iss ps wfe
          (fun kn d h => h) his hps hppars s #|Δ| t hs hty hp).
      + rewrite hp orb_false_r in hd.
        rewrite -(sch_key_subst_instance _ _ _ _ _ _ u).
        apply fo_scheme_inst_key => //; first exact (type_closed t1).
        by rewrite /fo_scheme0 is_type_param_subst_instance /fo_shead0 fo_spine_subst_instance.
  Qed.

End Spec.

Section SpecMain.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

  Lemma fo_den_construct {wfe : wf_ext Σ} ind n ui args i u targs mdecl pars :
    Σ ;;; [] |- mkApps (tConstruct ind n ui) args : mkApps (tInd i u) targs ->
    firstorder_ind_gen Σ i ->
    lookup_env Σ (inductive_mind i) = Some (InductiveDecl mdecl) ->
    (forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
      nth_error (List.rev (firstn #|ind_params mdecl| targs)) p = Some a ->
      exists k, nth_error pars p = Some k /\ fo_den Σ a k) ->
    (forall ob, nth_error (ind_bodies mdecl) (inductive_ind i) = Some ob ->
      forallb (ctor_ok Σ mdecl) (ind_ctors ob)) ->
    exists idecl cdecl, ind = i /\ declared_constructor Σ (i, n) mdecl idecl cdecl /\
      Forall2 (fld_den (Σ := Σ))
        (keys_of Σ (inductive_mind i) #|ind_bodies mdecl| (ind_params mdecl) pars 0
          (List.rev (cstr_args cdecl)))
        (skipn (ind_npars mdecl) args).
  Proof.
    intros Hty Hfo Hl Hpars Hok.
    move: (Construct_Ind_ind_eq' wfΣ Hty) => [mdecl' [idecl [cdecl H]]].
    destruct H as [decl [[[[[ei _] _] _] hlen]
      [parsubst [argsubst [parsubst' [argsubst' [sp _ sa _ [s [_ [cpars _]]]]]]]]]].
    subst i.
    unshelve epose proof (decl_ := declared_constructor_to_gen decl); eauto.
    destruct decl_ as [[d1 d2] d3]. red in d1.
    rewrite d1 in Hl. injection Hl as ->.
    destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ Hfo) as [m [hl hm]].
    rewrite d1 in hl. injection hl as <-.
    move/andP: hm => [/andP [hfin hpa] hb].
    eapply forallb_nth_error in hb; tea. erewrite d2 in hb. cbn in hb.
    move/andP: hb => [hc _].
    eapply forallb_nth_error in hc; tea. erewrite d3 in hc. cbn in hc.
    move/andP: hc => [hca _].
    have hcal : is_true (ctor_ok Σ mdecl cdecl).
    { move: (forallb_nth_error _ _ n (Hok _ d2)). by rewrite d3. }
    apply assumption_ctxb_spec in hca, hpa.
    have hnp : ind_npars mdecl = #|ind_params mdecl|.
    { rewrite (declared_minductive_ind_npars (proj1 (proj1 decl))) PCUICContexts.assumption_context_length //. }
    have epars : parsubst = List.rev (firstn (ind_npars mdecl) args).
    { eapply context_subst_assumptions_rev; [exact (inst_ctx_subst sp)|].
      now apply assumption_context_subst_instance. }
    have eargs : argsubst = List.rev (skipn (ind_npars mdecl) args).
    { eapply context_subst_assumptions_rev; [exact (inst_ctx_subst sa)|].
      rewrite /subst_context. do 2 apply PCUICContexts.assumption_context_fold.
      now apply assumption_context_subst_instance. }
    have hisind : forall b t', nth_error (inds (inductive_mind ind) ui (ind_bodies mdecl)) b = Some t' ->
      exists ui', t' = tInd (mkInd (inductive_mind ind) (#|ind_bodies mdecl| - S b)) ui'.
    { intros b t' hb. have hlt : b < #|ind_bodies mdecl|.
      { apply nth_error_Some_length in hb. now rewrite inds_length in hb. }
      rewrite (nth_error_inds hlt) in hb. injection hb as <-. now eexists. }
    have hps : #|parsubst| = #|ind_params mdecl|.
    { rewrite epars List.length_rev length_firstn hlen -hnp. lia. }
    have hpars' : forall p d a, nth_error (ind_params mdecl) p = Some d -> is_sort (decl_type d) ->
      nth_error parsubst p = Some a -> fo_den Σ a (nth p pars FoAny).
    { intros p d a hp hs hn. rewrite epars in hn.
      have conv : ws_cumul_pb_terms Σ [] (List.rev (firstn (ind_npars mdecl) args))
        (List.rev (firstn (ind_npars mdecl) targs)) by now apply All2_rev.
      destruct (All2_nth_error_Some _ _ conv hn) as [a' [hn' ca]].
      rewrite hnp in hn'. destruct (Hpars _ _ _ hp hs hn') as [k [hk ha]].
      rewrite (nth_error_nth _ _ _ hk). eapply fo_den_conv; tea. }
    have hmindp : 0 < #|ind_bodies mdecl| -> forall m, lookup_env Σ (inductive_mind ind) = Some (InductiveDecl m) ->
      ind_params m = ind_params mdecl.
    { intros _ m' hm'. rewrite d1 in hm'. by injection hm' as ->. }
    have hppars : forall p d a, nth_error (ind_params mdecl) p = Some d ->
      is_prop_arity (decl_type d) -> nth_error parsubst p = Some a ->
      exists Ar, ∥ Σ ;;; [] |- a : Ar ∥ /\ is_prop_arity Ar.
    { intros p d a hp hpar hn.
      have hp' : nth_error (subst_instance ui (ind_params mdecl)) p =
        Some (map_decl (subst_instance ui) d).
      { rewrite /subst_instance /= /subst_instance_context /map_context nth_error_map hp //. }
      destruct (subslet_nth_error (inst_subslet sp) hp') as [a' [hn' [ta _]]].
      rewrite hn in hn'. injection hn' as <-.
      eexists; split; [now sq|].
      apply is_prop_arity_subst. cbn. now apply is_prop_arity_subst_instance, hpar. }
    have hf := fo_fields_key (wfΣ := wfΣ) (firstorder_env_gen Σ) #|ind_bodies mdecl| (ind_params mdecl)
      (inductive_mind ind) (inds (inductive_mind ind) ui (ind_bodies mdecl)) parsubst pars
      (fun kn h => h) (fun _ => Hfo) (inds_length _ _ _) hisind (declarations Σ) (fun kn d h => h) hmindp hps hpars' (cstr_args cdecl) argsubst ui
      hppars (inst_subslet sa) hca hcal.
    exists idecl, cdecl. split => //. split => //.
    rewrite eargs List.rev_involutive in hf. exact (hf wfe).
  Qed.

  (** First-order values are not erased positions. *)
  Lemma firstorder_value_gen_not_erased t : firstorder_value_gen Σ t -> fo_erased Σ t = false.
  Proof.
    case=> i n ui args mdecl idecl cdecl _ _ _ hp _.
    rewrite /fo_erased decompose_app_mkApps //=. exact: negbTE hp.
  Qed.

  (** Closed first-order values of a type with a key of a table computed by [entry_of] have no
      proof fields: the fields of its entries ([ctor_ok]) have [fo_den] types. *)
  Theorem fo_den_nopf {wfe : wf_ext Σ} sig :
    sig_sound Σ sig -> sig_closed sig ->
    forall t, firstorder_value_gen Σ t -> PCUICWcbvEval.value Σ t ->
    forall T k, Σ ;;; [] |- t : T -> fo_den Σ T k ->
    isSome (sig_lookup sig k) -> firstorder_value_nopf Σ t.
  Proof.
    move=> hsound hcl t hv. pattern t. apply: (firstorder_value_gen_inds Σ _ _ t hv) => {t hv}.
    move=> i0 n ui args mdecl0 idecl0 cdecl0 hd0 hlen _ IH hprop hfin hval T k hty hden hk.
    have hvals : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) args.
    { have hall : All (PCUICWcbvEval.value Σ) args by exact: PCUICWcbvEval.value_mkApps_values hval _.
      elim: hall => [|x l hx _ IHl]; constructor => //; by sq. }
    destruct (fo_den_inv _ _ _ hty hden) as [i [u [targs [mdecl [pars [-> [[hty'] [hfo [hl hpars]]]]]]]]].
    move: hk. case hcs: sig_lookup => [cs|] // _.
    have he := hsound _ _ hcs.
    have hok := entry_of_ok _ _ _ _ _ he hl.
    destruct (fo_den_construct _ _ _ _ _ _ _ _ _ hty' hfo hl hpars hok) as [idecl [cdecl [<- [hd hF]]]].
    unshelve epose proof (hd0' := declared_constructor_to_gen hd0); eauto.
    destruct hd0' as [[d01 _] _]. red in d01.
    move: (hl). rewrite d01 => [[e0]]. subst mdecl0.
    apply: (firstorder_value_nopf_C _ _ _ _ _ _ _ _ hd0 hlen) => //.
    unshelve epose proof (hd' := declared_constructor_to_gen hd); eauto.
    destruct hd' as [[_ d2] d3].
    move: he. rewrite /entry_of hl d2 (hok _ d2) => [[ecs]].
    set fc := mk_fo_ctor (cstr_name cdecl)
      (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0 (List.rev (cstr_args cdecl))).
    have hctor : sig_ctor sig (FoTy i0 pars) n = Some fc.
    { by rewrite /sig_ctor hcs -ecs nth_error_map d3. }
    have hin : forall J, In J (fc_args fc) -> isSome (sig_lookup sig J).
    { move=> J hJ. by case: (sig_closed_spec _ _ _ _ _ hcl hctor hJ) => cs' ->. }
    have hvs : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) (skipn (ind_npars mdecl) args).
    { exact: Forall_skipn hvals. }
    rewrite /fc /= in hin. move: hF IH hin hvs.
    generalize (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0
      (List.rev (cstr_args cdecl))) => ks.
    generalize (skipn (ind_npars mdecl) args) => xs hF.
    elim: hF => [|J a l l' [F [[htF] hdF]] _ IHl] hP hin hvs; constructor.
    - case: hdF => [hdF|[eJ _]]; last first.
      { move: (hin J (or_introl eq_refl)). by rewrite eJ (sig_sound_erased _ _ hsound). }
      move/Forall_cons_iff: hP => [[herased|ha] _]; move/Forall_cons_iff: hvs => [[hva] _].
      + exfalso. have hg := firstorder_value_gen_spec (wfΣ := wfΣ) (wfe := wfe) a F htF hva
          (fo_den_type_inst _ _ hdF).
        by rewrite (firstorder_value_gen_not_erased _ hg) in herased.
      + exact: (ha hva _ _ htF hdF (hin J (or_introl eq_refl))).
    - move/Forall_cons_iff: hP => [_ hP]; move/Forall_cons_iff: hvs => [_ hvs].
      apply: IHl => // J' h. apply: hin. by right.
  Qed.

  (** Closed first-order values of a type with key [k] compile to trees sorted at [k]. The
      fields of the table have keys, so they are no erased positions (proof fields). *)
  Theorem fo_den_sorted {wfe : wf_ext Σ} sig :
    sig_sound Σ sig -> sig_closed sig ->
    forall t, firstorder_value_gen Σ t -> PCUICWcbvEval.value Σ t ->
    forall T k, Σ ;;; [] |- t : T -> fo_den Σ T k ->
    isSome (sig_lookup sig k) ->
    fo_sorted sig k (ErasureCorrectness.compile_value_box Σ t []).
  Proof.
    move=> hsound hcl t hv. pattern t. apply: (firstorder_value_gen_inds Σ _ _ t hv) => {t hv}.
    move=> i0 n ui args mdecl0 idecl0 cdecl0 hd0 _ _ IH _ _ hval T k hty hden hk.
    have hvals : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) args.
    { have hall : All (PCUICWcbvEval.value Σ) args by exact: PCUICWcbvEval.value_mkApps_values hval _.
      elim: hall => [|x l hx _ IHl]; constructor => //; by sq. }
    destruct (fo_den_inv _ _ _ hty hden) as [i [u [targs [mdecl [pars [-> [[hty'] [hfo [hl hpars]]]]]]]]].
    move: hk. case hcs: sig_lookup => [cs|] // _.
    have he := hsound _ _ hcs.
    have hok := entry_of_ok _ _ _ _ _ he hl.
    destruct (fo_den_construct _ _ _ _ _ _ _ _ _ hty' hfo hl hpars hok) as [idecl [cdecl [<- [hd hF]]]].
    have hnp : ErasureCorrectness.pcuic_lookup_inductive_pars Σ i0 = Some (ind_npars mdecl).
    { by rewrite /ErasureCorrectness.pcuic_lookup_inductive_pars hl. }
    unshelve epose proof (hd0' := declared_constructor_to_gen hd0); eauto.
    destruct hd0' as [[d01 _] _]. red in d01.
    move: (hl). rewrite d01 => [[e0]]. subst mdecl0.
    rewrite (ErasureCorrectness.compile_value_box_mkApps hnp) app_nil_r.
    unshelve epose proof (hd' := declared_constructor_to_gen hd); eauto.
    destruct hd' as [[_ d2] d3].
    move: he. rewrite /entry_of hl d2 (hok _ d2) => [[ecs]].
    set fc := mk_fo_ctor (cstr_name cdecl)
      (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0 (List.rev (cstr_args cdecl))).
    have hctor : sig_ctor sig (FoTy i0 pars) n = Some fc.
    { by rewrite /sig_ctor hcs -ecs nth_error_map d3. }
    change (fo_sorted sig (FoTy i0 pars) (EAst.tConstruct (key_ind (FoTy i0 pars)) n
      (skipn (ind_npars mdecl) (map (Basics.flip (ErasureCorrectness.compile_value_box Σ) []) args)))).
    apply: (fo_sorted_con _ _ _ _ fc hctor).
    have hin : forall J, In J (fc_args fc) -> isSome (sig_lookup sig J).
    { move=> J hJ. by case: (sig_closed_spec _ _ _ _ _ hcl hctor hJ) => cs' ->. }
    have hvs : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) (skipn (ind_npars mdecl) args).
    { exact: Forall_skipn hvals. }
    rewrite skipn_map /fc /=. rewrite /fc /= in hin. move: hF IH hin hvs.
    generalize (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0
      (List.rev (cstr_args cdecl))) => ks.
    generalize (skipn (ind_npars mdecl) args) => xs hF.
    elim: hF => [|J a l l' [F [[htF] hdF]] _ IHl] hP hin hvs /=; constructor.
    - case: hdF => [hdF|[eJ _]]; last first.
      { move: (hin J (or_introl eq_refl)). by rewrite eJ (sig_sound_erased _ _ hsound). }
      move/Forall_cons_iff: hP => [[herased|ha] _]; move/Forall_cons_iff: hvs => [[hva] _].
      + exfalso. have hg := firstorder_value_gen_spec (wfΣ := wfΣ) (wfe := wfe) a F htF hva
          (fo_den_type_inst _ _ hdF).
        by rewrite (firstorder_value_gen_not_erased _ hg) in herased.
      + exact: (ha hva _ _ htF hdF (hin J (or_introl eq_refl))).
    - move/Forall_cons_iff: hP => [_ hP]; move/Forall_cons_iff: hvs => [_ hvs].
      apply: IHl => // J' h. apply: hin. by right.
  Qed.

  Lemma fo_den_not_erased T k : fo_den Σ T k -> k <> FoErased.
  Proof. by case. Qed.

  (** Closed first-order values (possibly with proof fields) compile ([compile_value_gen]) to
      trees sorted at [k], with [tBox] at proof fields. *)
  Theorem fo_den_sorted_gen {wfe : wf_ext Σ} sig :
    sig_sound Σ sig -> sig_closed_gen sig ->
    forall t, firstorder_value_gen Σ t -> PCUICWcbvEval.value Σ t ->
    forall T k, Σ ;;; [] |- t : T -> fo_den Σ T k ->
    isSome (sig_lookup sig k) ->
    fo_sorted_gen sig k (compile_value_gen Σ t []).
  Proof.
    move=> hsound hcl t hv. pattern t. apply: (firstorder_value_gen_inds Σ _ _ t hv) => {t hv}.
    move=> i0 n ui args mdecl0 idecl0 cdecl0 hd0 _ _ IH hprop _ hval T k hty hden hk.
    have hvals : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) args.
    { have hall : All (PCUICWcbvEval.value Σ) args by exact: PCUICWcbvEval.value_mkApps_values hval _.
      elim: hall => [|x l hx _ IHl]; constructor => //; by sq. }
    destruct (fo_den_inv _ _ _ hty hden) as [i [u [targs [mdecl [pars [-> [[hty'] [hfo [hl hpars]]]]]]]]].
    move: hk. case hcs: sig_lookup => [cs|] // _.
    have he := hsound _ _ hcs.
    have hok := entry_of_ok _ _ _ _ _ he hl.
    destruct (fo_den_construct _ _ _ _ _ _ _ _ _ hty' hfo hl hpars hok) as [idecl [cdecl [<- [hd hF]]]].
    have hnp : ErasureCorrectness.pcuic_lookup_inductive_pars Σ i0 = Some (ind_npars mdecl).
    { by rewrite /ErasureCorrectness.pcuic_lookup_inductive_pars hl. }
    unshelve epose proof (hd0' := declared_constructor_to_gen hd0); eauto.
    destruct hd0' as [[d01 _] _]. red in d01.
    move: (hl). rewrite d01 => [[e0]]. subst mdecl0.
    rewrite (compile_value_gen_construct _ _ _ _ _ _ hprop hnp).
    unshelve epose proof (hd' := declared_constructor_to_gen hd); eauto.
    destruct hd' as [[_ d2] d3].
    move: he. rewrite /entry_of hl d2 (hok _ d2) => [[ecs]].
    set fc := mk_fo_ctor (cstr_name cdecl)
      (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0 (List.rev (cstr_args cdecl))).
    have hctor : sig_ctor sig (FoTy i0 pars) n = Some fc.
    { by rewrite /sig_ctor hcs -ecs nth_error_map d3. }
    change (fo_sorted_gen sig (FoTy i0 pars) (EAst.tConstruct (key_ind (FoTy i0 pars)) n
      (skipn (ind_npars mdecl) (map (fun a => compile_value_gen Σ a []) args)))).
    apply: (fo_sorted_gen_con _ _ _ _ fc hctor).
    have hin : forall J, In J (fc_args fc) -> J = FoErased \/ exists cs, sig_lookup sig J = Some cs.
    { move=> J hJ. exact: (sig_closed_gen_spec _ _ _ _ _ hcl hctor hJ). }
    have hvs : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) (skipn (ind_npars mdecl) args).
    { exact: Forall_skipn hvals. }
    rewrite skipn_map /fc /=. rewrite /fc /= in hin. move: hF IH hin hvs.
    generalize (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0
      (List.rev (cstr_args cdecl))) => ks.
    generalize (skipn (ind_npars mdecl) args) => xs hF.
    elim: hF => [|J a l l' [F [[htF] hdF]] _ IHl] hP hin hvs /=; constructor.
    - case: hdF => [hdF|[-> [s' [[hs'] hps]]]].
      + move/Forall_cons_iff: hP => [[herased|ha] _]; move/Forall_cons_iff: hvs => [[hva] _].
        * exfalso. have hg := firstorder_value_gen_spec (wfΣ := wfΣ) (wfe := wfe) a F htF hva
            (fo_den_type_inst _ _ hdF).
          by rewrite (firstorder_value_gen_not_erased _ hg) in herased.
        * apply: (ha hva _ _ htF hdF).
          case: (hin J (or_introl eq_refl)) => [eJ|[cs' ->]] //.
          by case: (fo_den_not_erased _ _ hdF eJ).
      + rewrite (compile_value_gen_erased _ _ (proof_fo_erased (wfΣ := wfΣ) (wfe := wfe) _ _ _ htF hs' hps)).
        constructor.
    - move/Forall_cons_iff: hP => [_ hP]; move/Forall_cons_iff: hvs => [_ hvs].
      apply: IHl => // J' h. apply: hin. by right.
  Qed.
  (** Proof fields of such values are erasable proofs. *)
  Theorem fo_den_pval {wfe : wf_ext Σ} sig :
    sig_sound Σ sig -> sig_closed_gen sig ->
    forall t, firstorder_value_gen Σ t -> PCUICWcbvEval.value Σ t ->
    forall T k, Σ ;;; [] |- t : T -> fo_den Σ T k ->
    isSome (sig_lookup sig k) ->
    erasure_fo_exact.fo_pval Σ t.
  Proof.
    move=> hsound hcl t hv. pattern t. apply: (firstorder_value_gen_inds Σ _ _ t hv) => {t hv}.
    move=> i0 n ui args mdecl0 idecl0 cdecl0 hd0 hlen _ IH hprop _ hval T k hty hden hk.
    have hvals : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) args.
    { have hall : All (PCUICWcbvEval.value Σ) args by exact: PCUICWcbvEval.value_mkApps_values hval _.
      elim: hall => [|x l hx _ IHl]; constructor => //; by sq. }
    destruct (fo_den_inv _ _ _ hty hden) as [i [u [targs [mdecl [pars [-> [[hty'] [hfo [hl hpars]]]]]]]]].
    move: hk. case hcs: sig_lookup => [cs|] // _.
    have he := hsound _ _ hcs.
    have hok := entry_of_ok _ _ _ _ _ he hl.
    destruct (fo_den_construct _ _ _ _ _ _ _ _ _ hty' hfo hl hpars hok) as [idecl [cdecl [<- [hd hF]]]].
    have hnp : ErasureCorrectness.pcuic_lookup_inductive_pars Σ i0 = Some (ind_npars mdecl).
    { by rewrite /ErasureCorrectness.pcuic_lookup_inductive_pars hl. }
    unshelve epose proof (hd0' := declared_constructor_to_gen hd0); eauto.
    destruct hd0' as [[d01 _] _]. red in d01.
    move: (hl). rewrite d01 => [[e0]]. subst mdecl0.
    apply: (erasure_fo_exact.fo_pval_C _ i0 n ui args (ind_npars mdecl)) => //; first lia.
    unshelve epose proof (hd' := declared_constructor_to_gen hd); eauto.
    destruct hd' as [[_ d2] d3].
    move: he. rewrite /entry_of hl d2 (hok _ d2) => [[ecs]].
    set fc := mk_fo_ctor (cstr_name cdecl)
      (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0 (List.rev (cstr_args cdecl))).
    have hctor : sig_ctor sig (FoTy i0 pars) n = Some fc.
    { by rewrite /sig_ctor hcs -ecs nth_error_map d3. }
    have hin : forall J, In J (fc_args fc) -> J = FoErased \/ exists cs, sig_lookup sig J = Some cs.
    { move=> J hJ. exact: (sig_closed_gen_spec _ _ _ _ _ hcl hctor hJ). }
    have hvs : Forall (fun a => ∥ PCUICWcbvEval.value Σ a ∥) (skipn (ind_npars mdecl) args).
    { exact: Forall_skipn hvals. }
    rewrite /fc /= in hin. move: hF IH hin hvs.
    generalize (keys_of Σ (inductive_mind i0) #|ind_bodies mdecl| (ind_params mdecl) pars 0
      (List.rev (cstr_args cdecl))) => ks.
    generalize (skipn (ind_npars mdecl) args) => xs hF.
    elim: hF => [|J a l l' [F [[htF] hdF]] _ IHl] hP hin hvs /=; constructor.
    - case: hdF => [hdF|[_ [s' [[hs'] hps]]]].
      + move/Forall_cons_iff: hP => [[herased|ha] _]; move/Forall_cons_iff: hvs => [[hva] _].
        * exfalso. have hg := firstorder_value_gen_spec (wfΣ := wfΣ) (wfe := wfe) a F htF hva
            (fo_den_type_inst _ _ hdF).
          by rewrite (firstorder_value_gen_not_erased _ hg) in herased.
        * right. apply: (ha hva _ _ htF hdF).
          case: (hin J (or_introl eq_refl)) => [eJ|[cs' ->]] //.
          by case: (fo_den_not_erased _ _ hdF eJ).
      + left. split; last exact: (proof_fo_erased (wfΣ := wfΣ) (wfe := wfe) _ _ _ htF hs' hps).
        constructor. exists F. split; [exact htF|]. right. exists s'. split; [exact hs'|exact hps].
    - move/Forall_cons_iff: hP => [_ hP]; move/Forall_cons_iff: hvs => [_ hvs].
      apply: IHl => // J' h. apply: hin. by right.
  Qed.
End SpecMain.

(** Keys of closed types ([fo_shead0] with no parameters) *)
Definition root_sch (Σ : global_env) (T : term) : bool :=
  fo_shead0 (firstorder_env_gen Σ) (declarations Σ) 0 [] 0 T.
Definition root_key (Σ : global_env) (T : term) : fo_ty := sch_key Σ (MPfile [], "") 0 [] [] 0 T.

Lemma root_sch_den {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} T :
  closedn 0 T -> root_sch Σ T -> fo_den Σ T (root_key Σ T).
Proof.
  move=> cl h.
  have e : fo_inst [] [] [] [] 0 T = T by rewrite /fo_inst !subst_empty.
  rewrite -{1}e. apply: (fo_scheme_inst_key (wfΣ := wfΣ) (firstorder_env_gen Σ) 0 [] (MPfile [], "")
    [] [] [] _ _ _ _ (declarations Σ) (fun kn d h => h)) => //.
  - move=> h0. lia.
  - by move=> [].
  - move=> h0. lia.
  - by move=> [].
  - by rewrite e.
  - rewrite /fo_scheme0. apply/orP. right. exact h.
Qed.

Lemma alli_nth_error {A} (p : nat -> A -> bool) n l j a :
  alli p n l -> nth_error l j = Some a -> p (n + j) a.
Proof.
  elim: l n j => [|x l IH] n [|j] //=; first by rewrite Nat.add_0_r => /andP [h _] [<-].
  move=> /andP [_ h] hj. rewrite Nat.add_succ_r -Nat.add_succ_l. exact: IH h hj.
Qed.

(** Roots may also carry indices (e.g. [vec bool 2]) and non-type parameters (e.g. the
    predicate of [sig]): only the parameters of sorts must be schemes. *)
Definition root_idx (Σ : global_env) (T : term) : bool :=
  match decompose_app T with
  | (tInd i _, args) =>
    match plookup_env (firstorder_env_gen Σ) (inductive_mind i) with
    | Some true => (npars_of Σ i <=? #|args|) &&
      alli (fun j a => root_sch Σ a || ~~ sort_param Σ i j) 0 (firstn (npars_of Σ i) args)
    | _ => false
    end
  | _ => false
  end.

Definition root_ok (Σ : global_env) (T : term) : bool := root_sch Σ T || root_idx Σ T.

Lemma spine_key_mkApps_tInd Σ mind n params pars k i u l :
  spine_key Σ mind n params pars k (mkApps (tInd i u) l) =
    Some (i, map (sch_key Σ mind n params pars k) l).
Proof.
  elim/List.rev_ind: l => [|a l IH] //. by rewrite mkApps_app /= IH map_app.
Qed.

Lemma root_key_den {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} T :
  closedn 0 T -> root_ok Σ T -> fo_den Σ T (root_key Σ T).
Proof.
  move=> cl /orP [h|]; first exact: root_sch_den.
  rewrite /root_idx. case ed: decompose_app => [hd args]. case: hd ed => // i u ed.
  case hfo: plookup_env => [[]|] // hargs.
  have eT : T = mkApps (tInd i u) args.
  { by rewrite (decompose_app_inv ed). }
  subst T.
  have e1 : root_key Σ (mkApps (tInd i u) args) = mk_key Σ i (map (sch_key Σ (MPfile [], "") 0 [] [] 0) args).
  { have hp : forall t, is_type_param [] 0 t = false by case.
    by rewrite /root_key /sch_key hp spine_key_mkApps_tInd. }
  rewrite e1.
  destruct (firstorder_ind_gen_spec (wfΣ := wfΣ) _ hfo) as [m [hlk _]].
  move: hargs. rewrite /npars_of hlk => /andP [/Nat.leb_le hle hargs].
  apply: fo_den_mkApps_root; tea; first by rewrite length_map.
  move=> j a kk hj hs ha hk. rewrite nth_error_map ha /= in hk. case: hk => <-.
  have cla : closedn 0 a.
  { rewrite PCUICClosed.closedn_mkApps in cl. move/andP: cl => [_ cl].
    move: (forallb_nth_error _ _ j cl). by rewrite ha. }
  apply: root_sch_den => //.
  have hjf : nth_error (firstn #|ind_params m| args) j = Some a by rewrite nth_error_firstn_if; case: Nat.ltb_spec => //; lia.
  move: (alli_nth_error _ _ _ _ _ hargs hjf) => /=. by rewrite hs orb_false_r.
Qed.
