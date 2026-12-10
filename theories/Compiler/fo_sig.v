(** * Tables of first-order types, computed from PCUIC and checked against the erased environment *)

From Stdlib Require Import ssreflect ssrbool List NArith Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICFirstorder.
From MetaRocq.Erasure Require EAst EGlobalEnv EFirstorder EProgram EReorderCstrs.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem.
From CertiRocq.Compiler Require Import fo_print.
From CertiRocq.Compiler Require pipeline_defs.

Import ListNotations.
Local Open Scope bs_scope.

(** Instantiated inductive types; [FoAny] at non-type parameters, [FoErased] at proof fields. *)
Inductive fo_ty := FoTy (ft_ind : inductive) (ft_pars : list fo_ty) | FoAny | FoErased.

Definition key_ind (k : fo_ty) : inductive :=
  match k with FoTy i _ => i | _ => mkInd (MPfile [], "") 0 end.
Definition key_pars (k : fo_ty) : list fo_ty := match k with FoTy _ ps => ps | _ => [] end.

Fixpoint fo_ty_eqb (k k' : fo_ty) : bool :=
  match k, k' with
  | FoTy i ps, FoTy i' ps' =>
    eqb i i' &&
    (fix go ps ps' := match ps, ps' with
      | [], [] => true
      | p :: ps, p' :: ps' => fo_ty_eqb p p' && go ps ps'
      | _, _ => false end) ps ps'
  | FoAny, FoAny => true
  | FoErased, FoErased => true
  | _, _ => false
  end.

Fixpoint fo_ty_ind' (P : fo_ty -> Prop) (hT : forall i ps, Forall P ps -> P (FoTy i ps))
  (hA : P FoAny) (hE : P FoErased) (k : fo_ty) : P k :=
  match k with
  | FoTy i ps => hT i ps ((fix go ps : Forall P ps :=
      match ps with [] => Forall_nil _ | p :: ps => Forall_cons _ (fo_ty_ind' P hT hA hE p) (go ps) end) ps)
  | FoAny => hA
  | FoErased => hE
  end.

Lemma fo_ty_eqb_iff k k' : fo_ty_eqb k k' <-> k = k'.
Proof.
  elim/fo_ty_ind': k k' => [i ps IH||] [i' ps'||] //=.
  split.
  - move=> /andP [h0 h]. have e : i = i' by case: (eqb_spec i i') h0. subst i'. f_equal. elim: ps ps' IH h => [|p ps IHp] [|p' ps'] //= IH.
    move=> /andP [h1 h2]. inversion IH; subst. rewrite (IHp _ H2 h2). by rewrite (proj1 (H1 p') h1).
  - move=> [<- <-]. rewrite eqb_refl /=. elim: ps IH => //= p ps IHp IH. inversion IH; subst.
    rewrite IHp // andbT. exact: (proj2 (H1 p) eq_refl).
Qed.

Lemma fo_ty_eqb_spec k k' : reflectProp (k = k') (fo_ty_eqb k k').
Proof. apply reflect_reflectProp, iff_reflect. symmetry. apply fo_ty_eqb_iff. Qed.

#[global] Instance fo_ty_reflect : ReflectEq fo_ty := {| eqb := fo_ty_eqb; eqb_spec := fo_ty_eqb_spec |}.

(** A constructor: its name and the types of its arguments, in order (parameters and
    let-ins excluded, so [#|fc_args|] is the erased arity). *)
Record fo_ctor := mk_fo_ctor { fc_name : String.t; fc_args : list fo_ty }.

(** For each type, its constructors in order. The first entry of a type wins. *)
Definition fo_sig := list (fo_ty * list fo_ctor).

Fixpoint sig_lookup (sig : fo_sig) (ind : fo_ty) : option (list fo_ctor) :=
  match sig with
  | [] => None
  | (J, cs) :: sig => if eqb J ind then Some cs else sig_lookup sig ind
  end.

Definition sig_ctor (sig : fo_sig) (ind : fo_ty) (c : nat) : option fo_ctor :=
  match sig_lookup sig ind with
  | Some cs => nth_error cs c
  | None => None
  end.

(** ** Restriction to the inductives reachable from some roots *)

Definition sig_succ (sig : fo_sig) (ind : fo_ty) : list fo_ty :=
  match sig_lookup sig ind with Some cs => flat_map fc_args cs | None => [] end.

Definition add_new (acc l : list fo_ty) : list fo_ty :=
  fold_left (fun acc J => if existsb (eqb J) acc then acc else List.app acc [J]) l acc.

Fixpoint reach_aux (sig : fo_sig) (fuel : nat) (acc : list fo_ty) : list fo_ty :=
  match fuel with
  | 0 => acc
  | S n =>
    let acc' := add_new acc (flat_map (sig_succ sig) acc) in
    if #|acc'| =? #|acc| then acc else reach_aux sig n acc'
  end.

Definition sig_reach (sig : fo_sig) (roots : list fo_ty) : list fo_ty :=
  reach_aux sig (S #|sig|) (add_new [] roots).

Definition sig_restrict (sig : fo_sig) (roots : list fo_ty) : fo_sig :=
  let r := sig_reach sig roots in
  filter (fun e => existsb (eqb e.1) r) sig.

(** ** Checks *)

(** Every argument inductive has an entry. *)
Definition sig_closed (sig : fo_sig) : bool :=
  forallb (fun e => forallb (fun fc => forallb (fun J => isSome (sig_lookup sig J)) fc.(fc_args)) e.2) sig.

(** Every argument inductive has an entry, except at proof fields. *)
Definition sig_closed_gen (sig : fo_sig) : bool :=
  forallb (fun e => forallb (fun fc => forallb (fun J => (J == FoErased) || isSome (sig_lookup sig J))
    fc.(fc_args)) e.2) sig.

Fixpoint uniq_names (l : list String.t) : bool :=
  match l with
  | [] => true
  | s :: l => negb (existsb (eqb s) l) && uniq_names l
  end.

(** Constructor names are valid S-expression atoms, distinct within each inductive. *)
Definition names_ok (sig : fo_sig) : bool :=
  forallb (fun e => forallb (fun fc => valid_name fc.(fc_name)) e.2 && uniq_names (map fc_name e.2)) sig.

(** Every entry is an inductive of the erased environment [Σ], not coinductive, without
    parameters, with the same constructor names and arities. *)
Definition entry_declared (Σ : EAst.global_context) (e : fo_ty * list fo_ctor) : bool :=
  match EGlobalEnv.lookup_inductive Σ (key_ind e.1) with
  | Some (mdecl, idecl) =>
    (EAst.ind_npars mdecl =? 0) &&
    negb (EGlobalEnv.is_coind Σ (inductive_mind (key_ind e.1))) &&
    eqb (map EAst.cstr_name (EAst.ind_ctors idecl)) (map fc_name e.2) &&
    eqb (map EAst.cstr_nargs (EAst.ind_ctors idecl)) (map (fun fc => #|fc_args fc|) e.2)
  | None => false
  end.

Definition sig_declared (Σ : EAst.global_context) (sig : fo_sig) : bool :=
  forallb (entry_declared Σ) sig.

(** Whether [EUnboxing] unboxes constructor [c] of [ind], read off the table
    (see [is_unboxable_ctor_sig]). *)
Definition sig_unboxable (sig : fo_sig) (ind : fo_ty) (c : nat) : bool :=
  match c, sig_lookup sig ind with
  | 0, Some [fc] => #|fc_args fc| =? 1
  | _, _ => false
  end.

(** The table of the environment reordered by the inductive mapping [m]
    ([EReorderCstrs.reorder_env]): the constructors of the mapped inductives in their new
    order. *)
Definition reorder_ctors (m : EProgram.inductives_mapping) (k : fo_ty) (cs : list fo_ctor)
  : list fo_ctor :=
  match EReorderCstrs.lookup_inductive_assoc m (key_ind k) with
  | Some (_, tags) => EReorderCstrs.reorder_list tags cs
  | None => cs
  end.

Definition reorder_sig (m : EProgram.inductives_mapping) (sig : fo_sig) : fo_sig :=
  map (fun e => (e.1, reorder_ctors m e.1 e.2)) sig.

(** ** Values *)

(** Sorted trees: [t] is a value of [ind] following [sig] (before unboxing). *)
Inductive fo_sorted (sig : fo_sig) : fo_ty -> EAst.term -> Prop :=
| fo_sorted_con ind c args fc :
    sig_ctor sig ind c = Some fc ->
    Forall2 (fo_sorted sig) fc.(fc_args) args ->
    fo_sorted sig ind (EAst.tConstruct (key_ind ind) c args).

(** Sorted trees with proof fields, [tBox] at [FoErased] (as [compile_value_gen]). *)
Inductive fo_sorted_gen (sig : fo_sig) : fo_ty -> EAst.term -> Prop :=
| fo_sorted_gen_box : fo_sorted_gen sig FoErased EAst.tBox
| fo_sorted_gen_con ind c args fc :
    sig_ctor sig ind c = Some fc ->
    Forall2 (fo_sorted_gen sig) fc.(fc_args) args ->
    fo_sorted_gen sig ind (EAst.tConstruct (key_ind ind) c args).

Fixpoint forall2b {A B} (f : A -> B -> bool) (l : list A) (l' : list B) {struct l'} : bool :=
  match l, l' with
  | [], [] => true
  | a :: l, b :: l' => f a b && forall2b f l l'
  | _, _ => false
  end.

Fixpoint fo_sortedb (sig : fo_sig) (ind : fo_ty) (t : EAst.term) {struct t} : bool :=
  match t with
  | EAst.tConstruct J c args =>
    eqb J (key_ind ind) &&
    match sig_ctor sig ind c with
    | Some fc => forall2b (fo_sortedb sig) fc.(fc_args) args
    | None => false
    end
  | _ => false
  end.

(** The name of constructor [c] of [ind] in [Σ]; the empty (invalid) name if undeclared. *)
Definition ctor_name (Σ : EAst.global_context) (ind : inductive) (c : nat) : String.t :=
  match EGlobalEnv.lookup_constructor Σ ind c with
  | Some (_, _, cdecl) => EAst.cstr_name cdecl
  | None => ""
  end.

Definition is_box (t : EAst.term) : bool := match t with EAst.tBox => true | _ => false end.

(** The printed form of a tree of constructors (pre-unboxing, as [compile_value_box]);
    erased fields ([tBox]) are omitted. *)
Fixpoint fo_of_value (Σ : EAst.global_context) (t : EAst.term) : fo :=
  match t with
  | EAst.tConstruct ind c args =>
    Con (ctor_name Σ ind c) ((fix go args := match args with
      | [] => []
      | a :: args => if is_box a then go args else fo_of_value Σ a :: go args
      end) args)
  | _ => Con "" []
  end.

Definition fo_of_args Σ (args : list EAst.term) : list fo :=
  map (fo_of_value Σ) (filter (fun a => ~~ is_box a) args).

Lemma fo_of_value_tConstruct Σ ind c args :
  fo_of_value Σ (EAst.tConstruct ind c args) = Con (ctor_name Σ ind c) (fo_of_args Σ args).
Proof.
  cbn. f_equal. rewrite /fo_of_args. elim: args => //= a args ->. by case: is_box.
Qed.

Lemma fo_of_args_nobox Σ args : Forall (fun a => ~~ is_box a) args -> fo_of_args Σ args = map (fo_of_value Σ) args.
Proof. rewrite /fo_of_args. elim => //= a l -> _ /= <-. done. Qed.

Definition dummy_dcon : dcon := dcon_of_con (mkInd (MPfile [], "") 0) 0.

(** A tree of constructors as a value of [fuel_sem]. *)
Fixpoint fs_of_tree (t : EAst.term) : fuel_sem.value :=
  match t with
  | EAst.tConstruct ind c args => Con_v (dcon_of_con ind c) (map fs_of_tree args)
  | _ => Con_v dummy_dcon []
  end.

(** With erased fields: [tBox] is the value [bv]. *)
Fixpoint fs_of_btree (bv : fuel_sem.value) (t : EAst.term) : fuel_sem.value :=
  match t with
  | EAst.tConstruct ind c args => Con_v (dcon_of_con ind c) (map (fs_of_btree bv) args)
  | _ => bv
  end.

(** ** Lemmas: the table *)

Lemma existsb_eqb_In {A} {RA : ReflectEq A} (x : A) l : existsb (eqb x) l <-> In x l.
Proof.
  rewrite /is_true existsb_exists. split.
  - move=> [y [hy he]]. by rewrite (eqb_eq _ _ he).
  - move=> h. exists x. by rewrite eqb_refl.
Qed.

Lemma sig_lookup_In sig ind cs : sig_lookup sig ind = Some cs -> In (ind, cs) sig.
Proof.
  elim: sig => [|[J cs'] sig IH] //=.
  case: (eqb_specT J ind) => [-> [<-]|_ h]; [by left|by right; apply IH].
Qed.

Lemma sig_ctor_In sig ind c fc :
  sig_ctor sig ind c = Some fc -> exists cs, sig_lookup sig ind = Some cs /\ In (ind, cs) sig /\ In fc cs.
Proof.
  rewrite /sig_ctor. case h: sig_lookup => [cs|] // hc.
  exists cs. split => //. split; [exact: sig_lookup_In|exact: nth_error_In hc].
Qed.

Lemma sig_lookup_filter (p : fo_ty -> bool) sig J :
  sig_lookup (filter (fun e => p e.1) sig) J = if p J then sig_lookup sig J else None.
Proof.
  elim: sig => [|[K cs] sig IH] /=; first by case: (p J).
  destruct (eqb_specT K J) as [<-|hne].
  - case hp: (p K) => /=; rewrite ?hp /= ?eqb_refl ?IH ?hp //.
  - have he : eqb K J = false by case: (eqb_specT K J) => // /hne.
    case hp: (p K) => /=; rewrite ?hp /= ?he ?IH //; by case: (p J).
Qed.

Lemma add_new_incl acc l J : In J acc \/ In J l -> In J (add_new acc l).
Proof.
  rewrite /add_new. elim: l acc => [|K l IH] acc /=; first by case.
  move=> h. apply: IH. case: h => [h|[<-|h]]; auto.
  - left. case: existsb => //. apply in_or_app; by left.
  - left. case hK: existsb; first by apply/existsb_eqb_In.
    apply in_or_app; right; by left.
Qed.

Lemma reach_aux_incl sig n acc J : In J acc -> In J (reach_aux sig n acc).
Proof.
  elim: n acc => [|n IH] acc //= h. case: (_ =? _) => //. apply: IH. apply: add_new_incl. by left.
Qed.

Lemma sig_reach_roots sig roots J : In J roots -> In J (sig_reach sig roots).
Proof. move=> h. apply: reach_aux_incl. apply: add_new_incl. by right. Qed.

(** The restriction keeps the entries of the reachable inductives, the roots among them. *)
Lemma sig_lookup_restrict sig roots J :
  sig_lookup (sig_restrict sig roots) J =
    if existsb (eqb J) (sig_reach sig roots) then sig_lookup sig J else None.
Proof. exact: (sig_lookup_filter (fun K => existsb (eqb K) (sig_reach sig roots))). Qed.

Lemma sig_restrict_sub sig roots J cs :
  sig_lookup (sig_restrict sig roots) J = Some cs -> sig_lookup sig J = Some cs.
Proof. rewrite sig_lookup_restrict. by case: existsb. Qed.

Lemma sig_restrict_root sig roots ind :
  In ind roots -> sig_lookup (sig_restrict sig roots) ind = sig_lookup sig ind.
Proof.
  move=> h. rewrite sig_lookup_restrict.
  by move: (sig_reach_roots sig _ _ h) => /existsb_eqb_In ->.
Qed.

Lemma sig_closed_spec sig ind c fc J :
  sig_closed sig -> sig_ctor sig ind c = Some fc -> In J fc.(fc_args) ->
  exists cs, sig_lookup sig J = Some cs.
Proof.
  move=> /forallb_forall hcl /sig_ctor_In [cs [_ [hin hfc]]] hJ.
  move: (hcl _ hin) => /= /forallb_forall /(_ _ hfc) /forallb_forall /(_ _ hJ).
  case: sig_lookup => //. by eexists.
Qed.

Lemma sig_closed_gen_spec sig ind c fc J :
  sig_closed_gen sig -> sig_ctor sig ind c = Some fc -> In J fc.(fc_args) ->
  J = FoErased \/ exists cs, sig_lookup sig J = Some cs.
Proof.
  move=> /forallb_forall hcl /sig_ctor_In [cs [_ [hin hfc]]] hJ.
  move: (hcl _ hin) => /= /forallb_forall /(_ _ hfc) /forallb_forall /(_ _ hJ).
  case: (eqb_specT J FoErased) => [->|_] /=; first by left.
  case: sig_lookup => //. right. by eexists.
Qed.

Lemma sig_closed_sig_closed_gen sig : sig_closed sig -> sig_closed_gen sig.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => e /h /forallb_forall h'.
  apply/forallb_forall => fc /h' /forallb_forall h''. apply/forallb_forall => J /h'' ->.
  by rewrite orb_true_r.
Qed.

Lemma uniq_names_nth l c c' s :
  uniq_names l -> nth_error l c = Some s -> nth_error l c' = Some s -> c = c'.
Proof.
  elim: l c c' => [|x l IH] [|c] [|c'] //= /andP [hx hl].
  - move=> [hs] hn. subst s. move: hx. by rewrite (proj2 (existsb_eqb_In _ _) (nth_error_In _ _ hn)).
  - move=> hn [hs]. subst s. move: hx. by rewrite (proj2 (existsb_eqb_In _ _) (nth_error_In _ _ hn)).
  - move=> h h'. f_equal. exact: IH h h'.
Qed.

Lemma names_ok_valid sig ind c fc :
  names_ok sig -> sig_ctor sig ind c = Some fc -> valid_name fc.(fc_name).
Proof.
  move=> /forallb_forall hok /sig_ctor_In [cs [_ [hin hfc]]].
  move: (hok _ hin) => /andP [/forallb_forall h _]. exact: h.
Qed.

(** Constructor names determine constructors within an inductive. *)
Lemma names_ok_inj sig ind c c' fc fc' :
  names_ok sig -> sig_ctor sig ind c = Some fc -> sig_ctor sig ind c' = Some fc' ->
  fc.(fc_name) = fc'.(fc_name) -> c = c'.
Proof.
  move=> /forallb_forall hok. rewrite /sig_ctor.
  case h: sig_lookup => [cs|] // hc hc' heq.
  move: (hok _ (sig_lookup_In _ _ _ h)) => /andP [_ hu].
  apply: (uniq_names_nth _ _ _ (fc_name fc) hu); rewrite nth_error_map ?hc ?hc' //=.
  by rewrite heq.
Qed.

Lemma sig_lookup_app sig1 sig2 J :
  sig_lookup (List.app sig1 sig2) J =
    match sig_lookup sig1 J with Some cs => Some cs | None => sig_lookup sig2 J end.
Proof. elim: sig1 => [|[K cs] sig1 IH] //=. by case: eqb. Qed.

(** ** Lemmas: the erased environment *)

Lemma sig_declared_lookup Σ sig ind cs :
  sig_declared Σ sig -> sig_lookup sig ind = Some cs ->
  exists mdecl idecl, EGlobalEnv.lookup_inductive Σ (key_ind ind) = Some (mdecl, idecl) /\
    EAst.ind_npars mdecl = 0 /\ EGlobalEnv.is_coind Σ (inductive_mind (key_ind ind)) = false /\
    map EAst.cstr_name (EAst.ind_ctors idecl) = map fc_name cs /\
    map EAst.cstr_nargs (EAst.ind_ctors idecl) = map (fun fc => #|fc_args fc|) cs.
Proof.
  move=> /forallb_forall hd /sig_lookup_In hin.
  move: (hd _ hin). rewrite /entry_declared /=.
  case: EGlobalEnv.lookup_inductive => [[mdecl idecl]|] //.
  move=> /andP [/andP [/andP [e1 e2] e3] e4].
  exists mdecl, idecl. split => //. split; first exact: (proj1 (Nat.eqb_eq _ _) e1).
  split; first exact: negbTE e2. split; exact: eqb_eq.
Qed.

Lemma sig_declared_ctor Σ sig ind c fc :
  sig_declared Σ sig -> sig_ctor sig ind c = Some fc ->
  exists mdecl idecl cdecl,
    EGlobalEnv.lookup_constructor Σ (key_ind ind) c = Some (mdecl, idecl, cdecl) /\
    EAst.ind_npars mdecl = 0 /\ EGlobalEnv.is_coind Σ (inductive_mind (key_ind ind)) = false /\
    EAst.cstr_name cdecl = fc.(fc_name) /\ EAst.cstr_nargs cdecl = #|fc.(fc_args)|.
Proof.
  move=> hd. rewrite /sig_ctor. case hl: sig_lookup => [cs|] // hc.
  move: (sig_declared_lookup _ _ _ _ hd hl) => [mdecl [idecl [hi [h1 [h2 [h3 h4]]]]]].
  have hlen : #|EAst.ind_ctors idecl| = #|cs|.
  { by rewrite -(length_map EAst.cstr_name) h3 length_map. }
  case hcd: (nth_error (EAst.ind_ctors idecl) c) => [cdecl|]; last first.
  { move: hcd => /nth_error_None. move: (nth_error_Some_length hc). lia. }
  exists mdecl, idecl, cdecl.
  rewrite /EGlobalEnv.lookup_constructor hi; cbv beta iota delta [ExtLib.Structures.Monad.bind ExtLib.Structures.Monad.ret ExtLib.Data.Monads.OptionMonad.Monad_option]; rewrite hcd. do 3 (split => //). split.
  - move: (f_equal (fun l => nth_error l c) h3). by rewrite !nth_error_map hcd hc => -[].
  - move: (f_equal (fun l => nth_error l c) h4). by rewrite !nth_error_map hcd hc => -[].
Qed.

Lemma ctor_name_sig Σ sig ind c fc :
  sig_declared Σ sig -> sig_ctor sig ind c = Some fc -> ctor_name Σ (key_ind ind) c = fc.(fc_name).
Proof.
  move=> hd hc. case: (sig_declared_ctor _ _ _ _ _ hd hc) => [? [? [? [hl [_ [_ [hn _]]]]]]].
  by rewrite /ctor_name hl.
Qed.

Lemma fo_of_value_con_gen Σ sig ind c args fc :
  sig_declared Σ sig -> sig_ctor sig ind c = Some fc ->
  fo_of_value Σ (EAst.tConstruct (key_ind ind) c args) = Con fc.(fc_name) (fo_of_args Σ args).
Proof. move=> hd hc. by rewrite fo_of_value_tConstruct (ctor_name_sig _ _ _ _ _ hd hc). Qed.

Lemma fo_sorted_not_box sig ind t : fo_sorted sig ind t -> ~~ is_box t.
Proof. by case. Qed.

Lemma fo_of_value_con Σ sig ind c args fc :
  sig_declared Σ sig -> sig_ctor sig ind c = Some fc ->
  Forall2 (fun A a => fo_sorted sig A a) (fc_args fc) args ->
  fo_of_value Σ (EAst.tConstruct (key_ind ind) c args) = Con fc.(fc_name) (map (fo_of_value Σ) args).
Proof.
  move=> hd hc ha. rewrite (fo_of_value_con_gen _ _ _ _ _ _ hd hc) fo_of_args_nobox //.
  elim: ha => // A a As l h _ IH. constructor => //. exact: fo_sorted_not_box h.
Qed.

(** Unboxing can be decided on the table. *)
Lemma is_unboxable_ctor_sig Σ sig ind cs c :
  sig_declared Σ sig -> sig_lookup sig ind = Some cs ->
  ErasureFirstorder.is_unboxable_ctor Σ (key_ind ind) c = sig_unboxable sig ind c.
Proof.
  move=> hd hl. rewrite /sig_unboxable hl.
  move: (sig_declared_lookup _ _ _ _ hd hl) => [mdecl [idecl [hi [_ [_ [_ h4]]]]]].
  case: c => [|c] //=.
  rewrite /EGlobalEnv.lookup_constructor hi; cbv beta iota delta [ExtLib.Structures.Monad.bind ExtLib.Structures.Monad.ret ExtLib.Data.Monads.OptionMonad.Monad_option]; rewrite /EUnboxing.unboxable.
  destruct (EAst.ind_ctors idecl) as [|cd [|cd' ctors]] eqn:hcs; destruct cs as [|fc [|fc' cs]];
    cbn in h4 |- *; rewrite ?hcs /=; try discriminate; try reflexivity.
  injection h4 as ->. by case: (eqb_specT #|fc_args fc| 1); case: (Nat.eqb_spec #|fc_args fc| 1).
Qed.

(** ** Lemmas: sorted trees *)

Lemma fo_sorted_elim sig (P : fo_ty -> EAst.term -> Prop) :
  (forall ind c args fc, sig_ctor sig ind c = Some fc ->
     Forall2 (fo_sorted sig) fc.(fc_args) args -> Forall2 P fc.(fc_args) args ->
     P ind (EAst.tConstruct (key_ind ind) c args)) ->
  forall ind t, fo_sorted sig ind t -> P ind t.
Proof.
  intros hf. fix aux 3. intros ind t h. destruct h as [ind c args fc hc ha].
  apply (hf ind c args fc hc ha). clear hc.
  revert ha. generalize (fc_args fc). revert args.
  fix aux' 3. intros args l ha. destruct ha; constructor.
  - now apply aux.
  - now apply aux'.
Qed.

Lemma fo_sorted_gen_elim sig (P : fo_ty -> EAst.term -> Prop) :
  P FoErased EAst.tBox ->
  (forall ind c args fc, sig_ctor sig ind c = Some fc ->
     Forall2 (fo_sorted_gen sig) fc.(fc_args) args -> Forall2 P fc.(fc_args) args ->
     P ind (EAst.tConstruct (key_ind ind) c args)) ->
  forall ind t, fo_sorted_gen sig ind t -> P ind t.
Proof.
  intros hb hf. fix aux 3. intros ind t h. destruct h as [|ind c args fc hc ha]; first exact hb.
  apply (hf ind c args fc hc ha). clear hc.
  revert ha. generalize (fc_args fc). revert args.
  fix aux' 3. intros args l ha. destruct ha; constructor.
  - now apply aux.
  - now apply aux'.
Qed.

Lemma fo_sorted_fo_sorted_gen sig ind t : fo_sorted sig ind t -> fo_sorted_gen sig ind t.
Proof.
  apply: (fo_sorted_elim sig (fo_sorted_gen sig)) => {t} {}ind c args fc hc _ hP.
  by econstructor; tea.
Qed.

Lemma forall2b_Forall2_All {A B} (f : A -> B -> bool) (P : A -> B -> Prop) l l' :
  All (fun b => forall a, f a b <-> P a b) l' -> forall2b f l l' <-> Forall2 P l l'.
Proof.
  move=> X. elim: X l => [|b k hb X IH] [|a l] /=.
  - split => // _; constructor.
  - split => // h; inversion h.
  - split => // h; inversion h.
  - split.
    + move=> /andP [h1 h2]. constructor; [exact: (proj1 (hb a) h1)|exact: (proj1 (IH l) h2)].
    + move=> h; inversion h; subst. apply/andP; split; [exact: (proj2 (hb a))|exact: (proj2 (IH l))].
Qed.

Lemma fo_sortedb_spec sig ind t : fo_sortedb sig ind t <-> fo_sorted sig ind t.
Proof.
  revert ind. induction t using EInduction.term_forall_list_ind; intros ind'; cbn;
    try (split => // h; inversion h; fail).
  match goal with X : All _ _ |- _ => rename X into hX end.
  split.
  - move=> /andP [he h']. move: (eqb_eq _ _ he) => ?; subst.
    move: h'. case hc: sig_ctor => [fc|] // h'.
    econstructor; first exact hc. exact: (proj1 (forall2b_Forall2_All _ _ _ _ hX) h').
  - move=> h; inversion h as [ind0 c0 args0 fc hc ha]; subst.
    rewrite eqb_refl hc /=. exact: (proj2 (forall2b_Forall2_All _ _ _ _ hX) ha).
Qed.

Lemma fo_sorted_mono sig sig' ind t :
  (forall J cs, sig_lookup sig J = Some cs -> sig_lookup sig' J = Some cs) ->
  fo_sorted sig ind t -> fo_sorted sig' ind t.
Proof.
  move=> hs. apply: fo_sorted_elim => {t} {}ind c args fc hc _ hP.
  econstructor; last exact hP.
  move: hc. rewrite /sig_ctor. case h: sig_lookup => [cs|] //. by rewrite (hs _ _ h).
Qed.

Lemma fo_sorted_restrict_sub sig roots ind t :
  fo_sorted (sig_restrict sig roots) ind t -> fo_sorted sig ind t.
Proof. apply: fo_sorted_mono. exact: sig_restrict_sub. Qed.

(** Trees sorted in [sig] are sorted in a closed sub-table [sig'] containing their sort. *)
Lemma fo_sorted_restrict sig sig' ind t :
  sig_closed sig' -> (forall J cs, sig_lookup sig' J = Some cs -> sig_lookup sig J = Some cs) ->
  (exists cs, sig_lookup sig' ind = Some cs) -> fo_sorted sig ind t -> fo_sorted sig' ind t.
Proof.
  move=> hcl hs he h. move: h he.
  apply: (fo_sorted_elim sig (fun ind t => (exists cs, sig_lookup sig' ind = Some cs) -> fo_sorted sig' ind t))
    => {t} {}ind c args fc hc _ hP [cs' h'].
  have hc' : sig_ctor sig' ind c = Some fc.
  { move: hc. by rewrite /sig_ctor h' (hs _ _ h'). }
  econstructor; first exact hc'.
  have hin : forall J, In J (fc_args fc) -> exists cs, sig_lookup sig' J = Some cs.
  { move=> J. exact: sig_closed_spec hcl hc'. }
  move: hin. clear -hP. elim: hP => [|J a l args0 hJ _ IH] hin; constructor.
  - apply: hJ. apply: hin. by left.
  - apply: IH => K hK. apply: hin. by right.
Qed.

Lemma Forall2_Forall_r {A B} (Q : B -> Prop) (l : list A) l' :
  Forall2 (fun _ b => Q b) l l' -> Forall Q l'.
Proof. elim => // *; by constructor. Qed.

Lemma fo_sorted_evalue_block Σ sig ind t :
  sig_declared Σ sig -> fo_sorted sig ind t -> EFirstorder.firstorder_evalue_block Σ t.
Proof.
  move=> hd. apply: (fo_sorted_elim sig (fun _ t => EFirstorder.firstorder_evalue_block Σ t))
    => {t} {}ind c args fc hc ha hP.
  case: (sig_declared_ctor _ _ _ _ _ hd hc) => [mdecl [idecl [cdecl [hl [hn [_ [_ ha']]]]]]].
  constructor.
  - rewrite (EGlobalEnv.lookup_constructor_pars_args_cstr_arity _ _ _ _ _ _ hl) hn ha'.
    by rewrite (Forall2_length ha).
  - exact: Forall2_Forall_r hP.
Qed.

Lemma fo_sorted_wf_fo Σ sig ind t :
  names_ok sig -> sig_declared Σ sig -> fo_sorted sig ind t -> wf_fo (fo_of_value Σ t).
Proof.
  move=> hok hd. apply: (fo_sorted_elim sig (fun _ t => wf_fo (fo_of_value Σ t)))
    => {t} {}ind c args fc hc ha hP.
  rewrite (fo_of_value_con _ _ _ _ _ _ hd hc ha) /=.
  apply/andP; split; first exact: names_ok_valid hok hc.
  apply/forallb_forall => x hx. case/in_map_iff: hx => a [hxa hin]. subst x.
  move: (Forall2_Forall_r _ _ _ hP) => /Forall_forall. by apply.
Qed.

Lemma fo_sorted_gen_wf_fo Σ sig ind t :
  names_ok sig -> sig_declared Σ sig -> fo_sorted_gen sig ind t -> ~~ is_box t ->
  wf_fo (fo_of_value Σ t).
Proof.
  move=> hok hd h. apply: (fo_sorted_gen_elim sig (fun _ t => ~~ is_box t -> wf_fo (fo_of_value Σ t)))
    h => // {}ind c args fc hc _ hP _.
  rewrite (fo_of_value_con_gen _ _ _ _ _ _ hd hc) /=.
  apply/andP; split; first exact: names_ok_valid hok hc.
  apply/forallb_forall => x. rewrite /fo_of_args in_map_iff. case=> a [<-].
  case/filter_In => hin hnb.
  move: (Forall2_Forall_r _ _ _ hP) => /Forall_forall. by apply.
Qed.

Lemma fo_sorted_gen_not_box sig ind t :
  isSome (sig_lookup sig ind) -> ~~ isSome (sig_lookup sig FoErased) -> fo_sorted_gen sig ind t ->
  ~~ is_box t.
Proof. move=> h he hs. case: hs h he => [|*] //=. by move=> ->. Qed.

Lemma map_id_Forall {A} (f : A -> A) l : Forall (fun x => f x = x) l -> map f l = l.
Proof. elim => //= x l' hx _ ->. by rewrite hx. Qed.

(** [fs_of_tree] inverts [fs_value_to_term] on constructor trees. *)
Lemma fs_of_tree_evalue_block Σ t :
  EFirstorder.firstorder_evalue_block Σ t -> pipeline_defs.fs_value_to_term (fs_of_tree t) = t.
Proof.
  revert t. apply: (EFirstorder.firstorder_evalue_block_elim Σ (P := fun t => pipeline_defs.fs_value_to_term (fs_of_tree t) = t)) => i n args _ _ hP.
  rewrite /= /dcon_of_con /= Nat2N.id map_map. f_equal. exact: map_id_Forall hP.
Qed.

Lemma fs_of_tree_sorted sig ind t :
  fo_sorted sig ind t -> pipeline_defs.fs_value_to_term (fs_of_tree t) = t.
Proof.
  apply: (fo_sorted_elim sig (fun _ t => pipeline_defs.fs_value_to_term (fs_of_tree t) = t))
    => {t} {}ind c args fc _ _ hP.
  rewrite /= /dcon_of_con /= Nat2N.id map_map. f_equal. apply: map_id_Forall.
  exact: (Forall2_Forall_r (fun t => pipeline_defs.fs_value_to_term (fs_of_tree t) = t) _ _ hP).
Qed.
