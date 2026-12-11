(** * Translation to MetaRocq

    The translation of the kernel's values of Kernel.v to MetaRocq's Template AST: terms,
    contexts, universes, constants and inductive types, and the declarations of a
    library as a MetaRocq global environment.

    It follows MetaRocq's quotation of the kernel's values (template-rocq's quoter.ml and
    constr_quoter.ml), so that a library read from its .vo file is translated as
    MetaRocq quotes it from Rocq's environment:
    - names are quoted by their canonical names;
    - the binders of the return clause and branches of a match are reversed, into
      MetaRocq's context order;
    - the constructors of an inductive type are abstracted over the inductive types of
      their block, and split into their arguments and indices;
    - template polymorphic inductive types are declared as universe polymorphic ones,
      over their template universes, which are irrelevant;
    - sort qualities and relevance variables are not supported by MetaRocq: they are
      approximated as the quoter does ([Type], [Relevant]).

    The opaque proofs are discharged (kernel/cooking.ml) and substituted
    (kernel/mod_subst.ml) as Rocq does when it reads them; the private universes of
    those of universe polymorphic constants are replaced by their least solutions,
    as the quoter does.

    The universe instances of the occurrences of template polymorphic inductive
    types are not those of the kernel's terms (which have none): they are inferred
    by TemplateInst.v, as the quoter does. Library.v translates the libraries in
    their environment. *)

From Stdlib Require Import ZArith List Uint63 PrimString PrimFloat Lia.
From Stdlib Require Import Init.Byte.
From Stdlib Require Import Wf_nat.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames UnivConstraintType Levels Sorts Universes.
From MetaRocq.Template Require Import Ast.
From CertiRocq.VoReader Require Kernel Run IntMap.
Import ListNotations.

Module K := Kernel.

Local Open Scope list_scope.

(** ** Strings and integers *)

Definition byte_of_char (c : char63) : byte :=
  let bit k := PrimInt63.eqb (PrimInt63.land (PrimInt63.lsr c k) 1) 1 in
  Byte.of_bits (bit 0, (bit 1, (bit 2, (bit 3, (bit 4, (bit 5, (bit 6, bit 7)))))))%uint63.


(** The unary number of a primitive integer, built by a loop (rather than through
    [Z.to_nat], which adds unary numbers) *)
Definition nat_of_int_step (s : int * nat) : (int * nat) + nat :=
  let '(i, acc) := s in if PrimInt63.eqb i 0 then inr acc else inl (PrimInt63.sub i 1, S acc).

Lemma nat_of_int_step_decreases s s' :
  nat_of_int_step s = inl s' -> Z.to_nat (Uint63.to_Z (fst s')) < Z.to_nat (Uint63.to_Z (fst s)).
Proof.
  destruct s as [i acc]. unfold nat_of_int_step. simpl.
  destruct (PrimInt63.eqb i 0) eqn:E; [discriminate|]. intros [= <-]. simpl.
  apply Uint63.eqb_false_spec in E.
  assert (Uint63.to_Z i <> 0%Z) by (intros H; apply E, Uint63.to_Z_inj; exact H).
  rewrite Uint63Axioms.sub_spec, Uint63.to_Z_1, Z.mod_small by (generalize (Uint63.to_Z_bounded i); lia).
  generalize (Uint63.to_Z_bounded i). lia.
Qed.

Definition nat_of_int (i : int) : nat :=
  Run.run nat_of_int_step (fun s => Z.to_nat (Uint63.to_Z (fst s))) nat_of_int_step_decreases (i, O).

(** The bytes of [s] before the index [i], before [acc], by a loop on [i] *)
Definition bytes_of_step (s : PrimString.string) (st : int * String.t)
  : (int * String.t) + String.t :=
  let '(i, acc) := st in
  if PrimInt63.eqb i 0%uint63 then inr acc
  else let i := PrimInt63.sub i 1%uint63 in inl (i, String.String (byte_of_char (PrimString.get s i)) acc).

Lemma bytes_of_step_decreases s st st' :
  bytes_of_step s st = inl st' ->
  Z.to_nat (Uint63.to_Z (fst st')) < Z.to_nat (Uint63.to_Z (fst st)).
Proof.
  destruct st as [i acc]. unfold bytes_of_step. simpl.
  destruct (PrimInt63.eqb i 0) eqn:E; [discriminate|]. intros [= <-]. simpl.
  apply Uint63.eqb_false_spec in E.
  assert (Uint63.to_Z i <> 0%Z) by (intros H; apply E, Uint63.to_Z_inj; exact H).
  rewrite Uint63Axioms.sub_spec, Uint63.to_Z_1, Z.mod_small by (generalize (Uint63.to_Z_bounded i); lia).
  generalize (Uint63.to_Z_bounded i). lia.
Qed.

Definition ident (s : PrimString.string) : ident :=
  Run.run (bytes_of_step s) (fun st => Z.to_nat (Uint63.to_Z (fst st)))
    (bytes_of_step_decreases s) (PrimString.length s, String.EmptyString).

Definition pstring_eqb (s t : PrimString.string) : bool :=
  match PrimString.compare s t with Eq => true | _ => false end.

Fixpoint list_eqb {A} (eqb : A -> A -> bool) (l l' : list A) : bool :=
  match l, l' with
  | [], [] => true
  | x :: l, x' :: l' => eqb x x' && list_eqb eqb l l'
  | _, _ => false
  end.

(** ** Kernel names *)

Definition dirpath_eqb : K.dirpath -> K.dirpath -> bool := list_eqb pstring_eqb.

Fixpoint modpath_eqb (mp mp' : K.modpath) : bool :=
  match mp, mp' with
  | K.MPfile dp, K.MPfile dp' => dirpath_eqb dp dp'
  | K.MPbound u, K.MPbound u' =>
    PrimInt63.eqb (K.uid_int u) (K.uid_int u') && pstring_eqb (K.uid_id u) (K.uid_id u')
    && dirpath_eqb (K.uid_dp u) (K.uid_dp u')
  | K.MPdot mp l, K.MPdot mp' l' => pstring_eqb l l' && modpath_eqb mp mp'
  | _, _ => false
  end.

Definition kername_eqb (kn kn' : K.kername) : bool :=
  pstring_eqb (K.kn_label kn) (K.kn_label kn') && modpath_eqb (K.kn_modpath kn) (K.kn_modpath kn').

Definition canonical (c : K.kerpair) : K.kername :=
  match c with K.KSame kn => kn | K.KDual _ kn => kn end.

Definition user (c : K.kerpair) : K.kername :=
  match c with K.KSame kn => kn | K.KDual kn _ => kn end.

Definition dirpath (dp : K.dirpath) : dirpath := map ident dp.

Fixpoint modpath (mp : K.modpath) : modpath :=
  match mp with
  | K.MPfile dp => MPfile (dirpath dp)
  | K.MPbound u => MPbound (dirpath (K.uid_dp u)) (ident (K.uid_id u)) (nat_of_int (K.uid_int u))
  | K.MPdot mp l => MPdot (modpath mp) (ident l)
  end.

Definition kername (kn : K.kername) : kername :=
  (modpath (K.kn_modpath kn), ident (K.kn_label kn)).

Definition inductive (i : K.inductive) : inductive :=
  {| inductive_mind := kername (canonical (fst i)); inductive_ind := nat_of_int (snd i) |}.

(** *** A cache of translated kernel names

    The names of the declarations of an environment, translated once: the terms refer
    to them at each of their occurrences. By a hash of their label and of the last
    component of their module path, in buckets. *)

Definition hash_string (s : PrimString.string) (h : int) : int :=
  let n := PrimString.length s in
  let mix h c := PrimInt63.add (PrimInt63.mul h 31) c in
  if PrimInt63.eqb n 0 then mix h 0%uint63
  else mix (mix (mix (mix h n) (PrimString.get s 0%uint63))
                (PrimString.get s (PrimInt63.lsr n 1%uint63))) (PrimString.get s (PrimInt63.sub n 1%uint63)).

Definition hash_modpath (mp : K.modpath) (h : int) : int :=
  match mp with
  | K.MPfile (id :: _) => hash_string id h
  | K.MPfile [] => h
  | K.MPbound u => hash_string (K.uid_id u) h
  | K.MPdot _ l => hash_string l h
  end.

Definition hash_kername (kn : K.kername) : int :=
  PrimInt63.land (hash_modpath (K.kn_modpath kn) (hash_string (K.kn_label kn) 0%uint63)) 65535%uint63.

Definition names : Type := IntMap.tree (list (K.kername * Kernames.kername)).

Definition names_find (c : names) (kn : K.kername) : option Kernames.kername :=
  match IntMap.get c (hash_kername kn) with
  | Some l => option_map snd (find (fun p => kername_eqb (fst p) kn) l)
  | None => None
  end.

Definition names_add (c : names) (kn : K.kername) (kn' : Kernames.kername) : names :=
  let h := hash_kername kn in
  IntMap.set c h ((kn, kn') :: match IntMap.get c h with Some l => l | None => [] end).

(** The translation of [kn], from the cache [c] if it is there *)
Definition cached_kername (c : names) (kn : K.kername) : Kernames.kername :=
  match names_find c kn with Some kn' => kn' | None => kername kn end.

(** ** Universes *)

Definition level (l : K.level) : Level.t :=
  match l with
  | K.LSet => Level.lzero
  | K.LGlobal dp p u => Level.level (UGlobal.make dp (ident p) u)
  | K.LVar n => Level.lvar (nat_of_int n)
  end.

Definition ulvl (u : K.universe) : UnivLvl.t :=
  match u with
  | [] => UnivLvl.type0
  | (l, k) :: u =>
    UnivLvl.from_kernel_repr (level l, nat_of_int k)
      (map (fun lk => (level (fst lk), nat_of_int (snd lk))) u)
  end.

Definition sort (s : K.sort) : Universe.t :=
  match s with
  | K.SrtSProp => Universe.mk Sort.sSProp UnivLvl.type0
  | K.SrtProp => Universe.mk Sort.sProp UnivLvl.type0
  | K.SrtSet => Universe.mk Sort.sType UnivLvl.type0
  | K.SrtType u => Universe.mk Sort.sType (ulvl u)
  | K.SrtQSort _ u => Universe.mk Sort.sType (ulvl u)
  end.

(** The qualities of the instance are not translated. *)
Definition instance (u : K.instance) : Instance.t :=
  map (fun l => UnivLvl.of_level (level l)) (snd u).

Fixpoint oset_fold {A B} (f : A -> B -> B) (s : K.oset A) (acc : B) : B :=
  match s with
  | K.SEmpty => acc
  | K.SNode l v r => oset_fold f r (f v (oset_fold f l acc))
  end.

Fixpoint omap_fold {A V B} (f : A -> V -> B -> B) (m : K.omap A V) (acc : B) : B :=
  match m with
  | K.MEmpty => acc
  | K.MNode l k v r => omap_fold f r (f k v (omap_fold f l acc))
  end.

Definition univ_constraint (c : K.univ_constraint) : UnivConstraint.t :=
  let '(l, ct, l') := c in
  match ct with
  | K.Lt => UnivConstraint.make (UnivLvl.succ (UnivLvl.of_level (level l))) ConstraintType.Le
              (UnivLvl.of_level (level l'))
  | K.Le => UnivConstraint.make (UnivLvl.of_level (level l)) ConstraintType.Le
              (UnivLvl.of_level (level l'))
  | K.Eq => UnivConstraint.make (UnivLvl.of_level (level l)) ConstraintType.Eq
              (UnivLvl.of_level (level l'))
  end.

Definition constraints (cs : K.constraints) : UnivConstraintSet.t :=
  oset_fold (fun c s => UnivConstraintSet.add (univ_constraint c) s) cs UnivConstraintSet.empty.

Definition name (n : K.name) : name :=
  match n with K.Anonymous => nAnon | K.Name x => nNamed (ident x) end.

(** The quality variables are not translated. *)
Definition abstract_context (ctx : K.abstract_context) : AUContext.t :=
  AUContext.make (map name (snd (fst ctx))) (constraints (snd ctx)).

Definition ulvls_decl (u : K.universes) : ulvls_decl :=
  match u with
  | K.Monomorphic => Monomorphic_ctx
  | K.Polymorphic ctx => Polymorphic_ctx (abstract_context ctx)
  end.

Definition context_set (cs : K.context_set) : ContextSet.t :=
  (omap_fold (fun _ ls s => oset_fold (fun l s => LevelSet.add (level l) s) ls s)
     (fst cs) LevelSet.empty,
   constraints (snd cs)).

Definition variance (v : K.variance) : Variance.t :=
  match v with
  | K.VIrrelevant => Variance.Irrelevant
  | K.VCovariant => Variance.Covariant
  | K.VInvariant => Variance.Invariant
  end.

(** ** Terms *)

Definition relevance (r : K.relevance) : relevance :=
  match r with K.Irrelevant => Irrelevant | _ => Relevant end.

Definition aname (na : K.binder_annot K.name) : aname :=
  {| binder_name := name (fst na); binder_relevance := relevance (snd na) |}.

Definition cast_kind (k : K.cast_kind) : cast_kind :=
  match k with K.VMcast => VmCast | K.NATIVEcast => NativeCast | K.DEFAULTcast => Cast end.

(** The float of IEEE 754 binary64 [bits] *)
Definition float_of_bits (bits : Marshal.word64) : float :=
  let hi := Marshal.hi32 bits in
  let m := Z.lor (Z.shiftl (Z.land hi (Z.ones 20)) 32) (Marshal.lo32 bits) in
  let e := Z.land (Z.shiftr hi 20) (Z.ones 11) in
  let x :=
    if Z.eqb e 0 then ldshiftexp (of_uint63 (Uint63.of_Z m)) 1027
    else if Z.eqb e 2047 then (if Z.eqb m 0 then infinity else nan)
    else ldshiftexp (of_uint63 (Uint63.of_Z (Z.lor m (Z.shiftl 1 52)))) (Uint63.of_Z (e + 1026)) in
  if Z.testbit hi 31 then PrimFloat.opp x else x.

(** The number of assumptions of the products and let-ins in front of [t], as
    Term.decompose_prod_decls and Context.Rel.nhyps *)
Fixpoint prod_nhyps (t : K.constr) : nat :=
  match t with
  | K.Prod _ _ u => S (prod_nhyps u)
  | K.LetIn _ _ _ u => prod_nhyps u
  | K.Cast c _ _ => prod_nhyps c
  | _ => O
  end.

Fixpoint combine3 {A B C} (l : list A) (l' : list B) (l'' : list C) : list (A * B * C) :=
  match l, l', l'' with
  | x :: l, y :: l', z :: l'' => (x, y, z) :: combine3 l l' l''
  | _, _, _ => []
  end.

Definition mfixpoint (ras : list nat) (nas : list (K.binder_annot K.name)) (tys bds : list term)
  : mfixpoint term :=
  map (fun '(na, ty, bd, ra) => {| dname := aname na; dtype := ty; dbody := bd; rarg := ra |})
    (combine (combine3 nas tys bds) ras).

Section Terms.

  (** The translation of the kernel names, as [kername] (from a cache) *)
  Context (kname : K.kername -> Kernames.kername).

  (** The universe instance of an inductive type of the block [mind], instantiated as
      [u], applied to [args] *)
  Context (ind_instance : K.mutind -> K.instance -> list K.constr -> Instance.t).

  Let ind (i : K.inductive) : Kernames.inductive :=
    {| inductive_mind := kname (canonical (fst i)); inductive_ind := nat_of_int (snd i) |}.

  Fixpoint term (c : K.constr) : term :=
    match c with
    | K.Rel n => tRel (nat_of_int n - 1)
    | K.Var x => tVar (ident x)
    | K.Sort s => tUniv (sort s)
    | K.Cast c k t => tCast (term c) (cast_kind k) (term t)
    | K.Prod na t u => tProd (aname na) (term t) (term u)
    | K.Lambda na t c => tLambda (aname na) (term t) (term c)
    | K.LetIn na b t c => tLetIn (aname na) (term b) (term t) (term c)
    | K.App f args =>
      let f' :=
        match f with
        | K.Ind i u => tInd (ind i) (ind_instance (fst i) u args)
        | K.Construct (i, k) u =>
          tConstruct (ind i) (nat_of_int k - 1) (ind_instance (fst i) u args)
        | f => term f
        end in
      tApp f' (map term args)
    | K.Const c u => tConst (kname (canonical c)) (instance u)
    | K.Ind i u => tInd (ind i) (ind_instance (fst i) u [])
    | K.Construct (i, k) u => tConstruct (ind i) (nat_of_int k - 1) (ind_instance (fst i) u [])
    | K.Case ci u params (nas, p) r _ c brs =>
      tCase {| ci_ind := ind (K.ci_ind ci); ci_npar := nat_of_int (K.ci_npar ci);
               ci_relevance := relevance r |}
        {| puinst := ind_instance (fst (K.ci_ind ci)) u params; pparams := map term params;
           pcontext := rev (map aname nas); preturn := term p |}
        (term c)
        (map (fun br => {| bcontext := rev (map aname (fst br)); bbody := term (snd br) |}) brs)
    | K.Fix ras i nas tys bds =>
      tFix (mfixpoint (map nat_of_int ras) nas (map term tys) (map term bds)) (nat_of_int i)
    | K.CoFix i nas tys bds =>
      tCoFix (mfixpoint (map prod_nhyps tys) nas (map term tys) (map term bds)) (nat_of_int i)
    | K.Proj (p, _) _ c =>
      tProj {| proj_ind := ind (K.proj_ind p); proj_npars := nat_of_int (K.proj_npars p);
               proj_arg := nat_of_int (K.proj_arg p) |} (term c)
    | K.Int i => tInt i
    | K.Float bits => tFloat (float_of_bits bits)
    | K.String s => tString s
    | K.Array u elems def ty =>
      let l := match snd u with [l] => UnivLvl.of_level (level l) | _ => UnivLvl.type0 end in
      tArray l (map term elems) (term def) (term ty)
    end.

  Definition context_decl (d : K.rel_declaration) : context_decl :=
    match d with
    | K.LocalAssum na t => {| decl_name := aname na; decl_body := None; decl_type := term t |}
    | K.LocalDef na b t => {| decl_name := aname na; decl_body := Some (term b); decl_type := term t |}
    end.

  Definition context (ctx : K.rel_context) : context := map context_decl ctx.

End Terms.

(** ** Kernel terms *)

(** Constr.mkApp, which flattens the applications *)
Definition mkApp (f : K.constr) (args : list K.constr) : K.constr :=
  match args with
  | [] => f
  | _ => match f with K.App g args' => K.App g (args' ++ args) | _ => K.App f args end
  end.

(** Constr.map_with_binders *)
Definition map_with_binders {A} (g : A -> A) (f : A -> K.constr -> K.constr) (l : A) (c : K.constr)
  : K.constr :=
  let fix iter n l := match n with O => l | S n => iter n (g l) end in
  let under {B} (nas : list B) := iter (List.length nas) l in
  match c with
  | K.Cast c k t => K.Cast (f l c) k (f l t)
  | K.Prod na t u => K.Prod na (f l t) (f (g l) u)
  | K.Lambda na t u => K.Lambda na (f l t) (f (g l) u)
  | K.LetIn na b t u => K.LetIn na (f l b) (f l t) (f (g l) u)
  | K.App h args => mkApp (f l h) (map (f l) args)
  | K.Proj p r t => K.Proj p r (f l t)
  | K.Case ci u params (nas, p) r iv c brs =>
    K.Case ci u (map (f l) params) (nas, f (under nas) p) r (option_map (map (f l)) iv) (f l c)
      (map (fun br => (fst br, f (under (fst br)) (snd br))) brs)
  | K.Fix ras i nas tys bds => K.Fix ras i nas (map (f l) tys) (map (f (under tys)) bds)
  | K.CoFix i nas tys bds => K.CoFix i nas (map (f l) tys) (map (f (under tys)) bds)
  | K.Array u elems def ty => K.Array u (map (f l) elems) (f l def) (f l ty)
  | c => c
  end.

(** The depth of a term, the subterms of [map_with_binders] one level below it: it
    bounds the depth of the recursions on it. It is computed on machine integers, then
    made a unary number once ([size]): the depths are much smaller than the sizes
    (up to 33000 in Rocq's libraries). *)
Definition int_max (i j : int) : int := if PrimInt63.ltb i j then j else i.

Fixpoint depth (c : K.constr) : int :=
  let depths := fold_right (fun c d => int_max (depth c) d) 0%uint63 in
  let succ d := PrimInt63.add d 1%uint63 in
  match c with
  | K.Cast c _ t => succ (int_max (depth c) (depth t))
  | K.Prod _ t u | K.Lambda _ t u => succ (int_max (depth t) (depth u))
  | K.LetIn _ b t u => succ (int_max (depth b) (int_max (depth t) (depth u)))
  | K.App h args => succ (int_max (depth h) (depths args))
  | K.Proj _ _ t => succ (depth t)
  | K.Case _ _ params (_, p) _ iv c brs =>
    succ (int_max (depths params)
           (int_max (depth p)
              (int_max (match iv with Some iv => depths iv | None => 0%uint63 end)
                 (int_max (depth c) (fold_right (fun br d => int_max (depth (snd br)) d) 0%uint63 brs)))))
  | K.Fix _ _ _ tys bds | K.CoFix _ _ tys bds => succ (int_max (depths tys) (depths bds))
  | K.Array _ elems def ty => succ (int_max (depths elems) (int_max (depth def) (depth ty)))
  | _ => 1%uint63
  end.

(** The fuel of the recursions on [c] *)
Definition size (c : K.constr) : nat := nat_of_int (depth c).

(** Inductive.abstract_constructor_type_relatively_to_inductive_types_context: the
    inductive types of the block [mind], of [ntyps] types, are replaced by the
    variables of its context of inductive types. *)
Definition abstract_inds (ntyps : int) (mind : K.kername) (t : K.constr) : K.constr :=
  let is_mind m := kername_eqb (canonical m) mind in
  let fix replace (fuel : nat) (k : int) (c : K.constr) : K.constr :=
    match fuel with
    | O => c
    | S fuel =>
      match c with
      | K.Ind (m, i) _ =>
        if is_mind m then K.Rel (PrimInt63.sub (PrimInt63.add ntyps k) i) else c
      | K.App (K.Ind (m, i) _) args =>
        if is_mind m then
          K.App (K.Rel (PrimInt63.sub (PrimInt63.add ntyps k) i)) (map (replace fuel k) args)
        else map_with_binders (fun k => PrimInt63.add k 1) (replace fuel) k c
      | _ => map_with_binders (fun k => PrimInt63.add k 1) (replace fuel) k c
      end
    end in
  replace (size t) 0%uint63 t.

Definition it_mkProd_or_LetIn (t : K.constr) (ctx : K.rel_context) : K.constr :=
  fold_left (fun t d => match d with
                     | K.LocalAssum na u => K.Prod na u t
                     | K.LocalDef na b u => K.LetIn na b u t
                     end) ctx t.

(** Term.decompose_prod_decls *)
Fixpoint decompose_prod_decls_aux (ctx : K.rel_context) (t : K.constr) : K.rel_context * K.constr :=
  match t with
  | K.Prod na u t => decompose_prod_decls_aux (K.LocalAssum na u :: ctx) t
  | K.LetIn na b u t => decompose_prod_decls_aux (K.LocalDef na b u :: ctx) t
  | K.Cast t _ _ => decompose_prod_decls_aux ctx t
  | _ => (ctx, t)
  end.

Definition decompose_prod_decls := decompose_prod_decls_aux [].

(** The context of Term.destArity *)
Definition arity_ctxt (t : K.constr) : K.rel_context := fst (decompose_prod_decls t).

Definition decompose_app (c : K.constr) : K.constr * list K.constr :=
  match c with K.App f args => (f, args) | _ => (c, []) end.

(** ** Declarations *)

(** The parameters of a template polymorphic inductive type, abstracted over its
    template universes (quoter.ml's template_params_ctxt) *)
Definition template_params_ctxt (templ : K.template_universes) (params : K.rel_context)
  : K.rel_context :=
  let fix aux accu ctx (ss : list (option K.sort)) :=
    match ctx, ss with
    | [], _ => accu
    | (K.LocalDef _ _ _ as d) :: ctx, ss => aux (d :: accu) ctx ss
    | K.LocalAssum na t :: ctx, Some s :: ss =>
      aux (K.LocalAssum na (it_mkProd_or_LetIn (K.Sort s) (arity_ctxt t)) :: accu) ctx ss
    | d :: ctx, _ :: ss => aux (d :: accu) ctx ss
    | d :: ctx, [] => aux (d :: accu) ctx []
    end in
  aux [] (rev params) (K.template_param_arguments templ).

Definition template_univ_context (templ : K.template_universes) : AUContext.t :=
  abstract_context (K.template_context templ).

Definition template_nunivs (templ : K.template_universes) : nat :=
  List.length (snd (fst (K.template_context templ))).

(** The default universes of a template polymorphic inductive type *)
Definition template_default_instance (templ : K.template_universes) : Instance.t :=
  instance (K.template_defaults templ).

Definition finite (r : K.recursivity_kind) : recursivity_kind :=
  match r with K.Finite => Finite | K.CoFinite => CoFinite | K.BiFinite => BiFinite end.

(** The eliminations allowed, approximated as the quoter does from the sort *)
Definition kelim (oib : K.one_inductive_body) : allowed_eliminations :=
  match K.mind_squashed oib with
  | None => IntoAny
  | Some _ =>
    match K.mind_sort oib with
    | K.SrtSProp => IntoSProp
    | K.SrtProp => IntoPropSProp
    | K.SrtSet => IntoSetPropSProp
    | _ => IntoAny
    end
  end.

(** ** Universe substitutions in kernel terms *)

Definition level_eqb (l l' : K.level) : bool :=
  match l, l' with
  | K.LSet, K.LSet => true
  | K.LGlobal dp p u, K.LGlobal dp' p' u' =>
    PrimInt63.eqb u u' && pstring_eqb p p' && dirpath_eqb dp dp'
  | K.LVar n, K.LVar n' => PrimInt63.eqb n n'
  | _, _ => false
  end.

Definition subst_instance_levels (f : K.level -> K.level) (u : K.instance) : K.instance :=
  (fst u, map f (snd u)).

Definition subst_universe (f : K.level -> K.level) (u : K.universe) : K.universe :=
  map (fun lk => (f (fst lk), snd lk)) u.

Definition subst_sort (f : K.level -> K.level) (s : K.sort) : K.sort :=
  match s with
  | K.SrtType u => K.SrtType (subst_universe f u)
  | K.SrtQSort q u => K.SrtQSort q (subst_universe f u)
  | s => s
  end.

(** Vars.subst_univs_level_constr, on the levels (sort qualities are not supported) *)
Definition subst_univs_level (f : K.level -> K.level) (c : K.constr) : K.constr :=
  let fix subst (fuel : nat) (u : unit) (c : K.constr) :=
    match fuel with
    | O => c
    | S fuel =>
      let sub := subst_instance_levels f in
      match c with
      | K.Sort s => K.Sort (subst_sort f s)
      | K.Const c u => K.Const c (sub u)
      | K.Ind i u => K.Ind i (sub u)
      | K.Construct c u => K.Construct c (sub u)
      | K.Case ci u params p r iv c brs =>
        map_with_binders id (subst fuel) tt (K.Case ci (sub u) params p r iv c brs)
      | K.Array u elems def ty => map_with_binders id (subst fuel) tt (K.Array (sub u) elems def ty)
      | c => map_with_binders id (subst fuel) tt c
      end
    end in
  subst (size c) tt c.

(** ** Private universes of opaque proofs

    The opaque proof of a universe polymorphic constant can have private universes
    (Opaqueproof.PrivatePolymorphic): named levels that are neither universes of the
    constant nor global ones, with constraints that can mention the universes of the
    constant, global levels and [Set]. MetaRocq has no such local universes: as its
    quoter does, each private level [p] is replaced by the least solution of the
    constraints, the universe [max { l + n | l + n <= p }] of its lower bounds that
    are not private (through the private ones), or [Set] if there is none. The
    constraints with [p] on the right then hold, and the ones with [p] on the left
    are consequences of the constraints of the constant and the global ones, which
    Rocq keeps when it restricts the constraints of the proof to the universes of
    its type: the proof is typed in the universes of the constant alone. *)

(** The private levels and their universes, [Set] for [[]] *)
Definition private_univs : Type := list (K.level * K.universe).

Definition level_assoc {A} (l : K.level) (m : list (K.level * A)) : option A :=
  option_map snd (find (fun la => level_eqb l (fst la)) m).

(** The universe [s] with the level [l + n] (whether it changes) *)
Fixpoint universe_join (l : K.level) (n : int) (s : K.universe) : bool * K.universe :=
  match s with
  | [] => (true, [(l, n)])
  | (l', n') :: s' =>
    if level_eqb l l' then
      if PrimInt63.leb n n' then (false, s) else (true, (l, n) :: s')
    else let '(b, s'') := universe_join l n s' in (b, (l', n') :: s'')
  end.

(** The lower bounds [(l, n)], [l + n <= p], of each private level [p] *)
Definition private_bounds (privs : list K.level) (cs : K.constraints)
  : list (K.level * list (K.level * int)) :=
  map (fun p =>
         (p, oset_fold (fun '(l, d, r) bs =>
                          let bs := if level_eqb r p then
                                      (l, match d with K.Lt => 1%uint63 | _ => 0%uint63 end) :: bs
                                    else bs in
                          match d with
                          | K.Eq => if level_eqb l p then (r, 0%uint63) :: bs else bs
                          | _ => bs
                          end) cs [])) privs.

(** A step of the Bellman-Ford iteration: the universes of the private levels from
    their bounds, in the solution [sol] (whether it changes) *)
Definition private_step (bounds : list (K.level * list (K.level * int))) (sol : private_univs)
  : bool * private_univs :=
  let get p := match level_assoc p sol with Some u => u | None => [] end in
  let add '(b, s) l n := let '(b', s) := universe_join l n s in (orb b b', s) in
  let res :=
    map (fun '(p, bs) =>
           (p, fold_left (fun acc '(l, n) =>
                            match level_assoc l bounds with
                            | Some _ =>
                              fold_left (fun acc '(l', n') => add acc l' (PrimInt63.add n n'))
                                (get l) acc
                            | None => add acc l n
                            end) bs (false, get p))) bounds in
  (existsb (fun r => fst (snd r)) res, map (fun r => (fst r, snd (snd r))) res).

Fixpoint private_iterate (fuel : nat) (bounds : list (K.level * list (K.level * int)))
  (sol : private_univs) : option private_univs :=
  match fuel with
  | O => None
  | S fuel =>
    let '(changed, sol) := private_step bounds sol in
    if changed then private_iterate fuel bounds sol else Some sol
  end.

(** The least solution of the private universes [cs], none if their constraints have
    a cycle with a strict one (which Rocq rules out): then the proof keeps them (and
    the checker rejects it) *)
Definition private_solution (cs : K.context_set) : private_univs :=
  let privs := omap_fold (fun _ ls acc => oset_fold cons ls acc) (fst cs) [] in
  match privs with
  | [] => []
  | _ =>
    let bounds := private_bounds privs (snd cs) in
    match private_iterate (S (S (List.length privs))) bounds (map (fun p => (p, [])) privs) with
    | Some sol => sol
    | None => []
    end
  end.

Definition delayed_private (d : K.delayed_universes) : private_univs :=
  match d with
  | K.PrivateMonomorphic => []
  | K.PrivatePolymorphic cs => private_solution cs
  end.

(** The private level [l] as a universe variable, after the [n] universes of the
    constant *)
Definition private_var (n : nat) (σ : private_univs) (l : K.level) : K.level :=
  let fix find j (σ : private_univs) :=
    match σ with
    | [] => l
    | (p, _) :: σ => if level_eqb l p then K.LVar (Uint63.of_Z (Z.of_nat (n + j))) else find (S j) σ
    end in
  find O σ.


Section Declarations.

  Context (kname : K.kername -> Kernames.kername).
  Context (ind_instance : K.mutind -> K.instance -> list K.constr -> Instance.t).

  Notation term := (term kname ind_instance).
  Notation context := (context kname ind_instance).

  (** The mutual inductive type [mib] of canonical name [mind] *)
  Definition mutual_inductive_body (mind : K.kername) (mib : K.mutual_inductive_body)
    : Env.mutual_inductive_body :=
    let params := match K.mind_template mib with
                  | None => K.mind_params_ctxt mib
                  | Some templ => template_params_ctxt templ (K.mind_params_ctxt mib)
                  end in
    let np := List.length params in
    let nparams := nat_of_int (K.mind_nparams mib) in
    let with_params (ctx : K.rel_context) := firstn (List.length ctx - np) ctx ++ params in
    let ntyps := Uint63.of_Z (Z.of_nat (List.length (K.mind_packets mib))) in
    let projs := match K.mind_record mib with
                 | K.PrimRecord [(_, csts, rs, tys)] =>
                   map (fun '(cst, r, ty) =>
                          {| Env.proj_name := ident cst; Env.proj_relevance := relevance r;
                             Env.proj_type := term ty |})
                     (combine3 csts rs tys)
                 | _ => []
                 end in
    let one_body (oib : K.one_inductive_body) :=
      let indty := match K.mind_template mib with
                   | None => K.mind_user_arity oib
                   | Some templ =>
                     it_mkProd_or_LetIn (K.Sort (K.template_concl templ))
                       (with_params (K.mind_arity_ctxt oib))
                   end in
      let indsort := match K.mind_template mib with
                     | None => K.mind_sort oib
                     | Some templ => K.template_concl templ
                     end in
      let arctx := with_params (K.mind_arity_ctxt oib) in
      let indices := firstn (List.length arctx - np) arctx in
      let ctor '(nm, (ctx, ty), ar) :=
        let ty := abstract_inds ntyps mind (it_mkProd_or_LetIn ty (with_params ctx)) in
        let '(ctx, concl) := decompose_prod_decls ty in
        let argctx := firstn (List.length ctx - np) ctx in
        {| Env.cstr_name := ident nm;
           Env.cstr_args := context argctx;
           Env.cstr_indices := map term (skipn nparams (snd (decompose_app concl)));
           Env.cstr_type := term ty;
           Env.cstr_arity := nat_of_int ar |} in
      {| Env.ind_name := ident (K.mind_typename oib);
         Env.ind_indices := context indices;
         Env.ind_univ := sort indsort;
         Env.ind_type := term indty;
         Env.ind_kelim := kelim oib;
         Env.ind_ctors := map ctor (combine3 (K.mind_consnames oib) (K.mind_nf_lc oib)
                                      (K.mind_consnrealargs oib));
         Env.ind_projs := projs;
         Env.ind_relevance := relevance (K.mind_relevance oib) |} in
    {| Env.ind_finite := finite (K.mind_finite mib);
       Env.ind_npars := nparams;
       Env.ind_params := context params;
       Env.ind_bodies := map one_body (K.mind_packets mib);
       Env.ind_ulvls := match K.mind_template mib with
                        | Some templ => Polymorphic_ctx (template_univ_context templ)
                        | None => ulvls_decl (K.mind_universes mib)
                        end;
       Env.ind_variance := match K.mind_template mib with
                           | Some templ => Some (repeat Variance.Irrelevant (template_nunivs templ))
                           | None => option_map (map variance) (K.mind_variance mib)
                           end |}.

  (** The opaque proof [c] of a constant of [n] universes, with the private universes
      [σ]: they become the variables after those of the constant, which the
      substitution of the translation replaces by their universes *)
  Definition opaque_term (n : nat) (c : K.constr) (σ : private_univs) : Ast.term :=
    match σ with
    | [] => term c
    | _ =>
      subst_instance_constr
        (map (fun i => UnivLvl.of_level (Level.lvar i)) (seq 0 n) ++ map (fun pu => ulvl (snd pu)) σ)
        (term (subst_univs_level (private_var n σ) c))
    end.

  Definition nunivs (u : K.universes) : nat :=
    match u with K.Monomorphic => O | K.Polymorphic ctx => List.length (snd (fst ctx)) end.

  (** The constant [cb], whose opaque proof and its private universes, if any, are
      [opaque] *)
  Definition constant_body (opaque : K.opaque -> option (K.constr * private_univs))
    (cb : K.constant_body) : Env.constant_body :=
    {| Env.cst_type := term (K.const_type cb);
       Env.cst_body := match K.const_body cb with
                       | K.Def c => Some (term c)
                       | K.OpaqueDef o =>
                         option_map (fun cσ => opaque_term (nunivs (K.const_universes cb)) (fst cσ) (snd cσ))
                           (opaque o)
                       | _ => None
                       end;
       Env.cst_ulvls := ulvls_decl (K.const_universes cb);
       Env.cst_relevance := relevance (K.const_relevance cb) |}.

End Declarations.

(** ** Modules *)

(** The resolution of names by delta resolvers (kernel/mod_subst.ml) *)

(** *** Lookups in Rocq's maps

    The maps of the kernel's values are those of Rocq: the maps of module paths
    (MPmap) are binary search trees ordered by [ModPath.compare], and the hash maps
    of kernel names (KNmap, Cmap_env, Mindmap_env) map the hashes of the names
    ([KerName.hash]) to maps of the names that have them. A name is looked up as Rocq
    does: by its order in a map of module paths, and in the bucket of its hash in a
    hash map. The hashes are those of Rocq's [Names] (clib/cString.ml, clib/hashset.ml,
    kernel/names.ml), computed in the same arithmetic modulo 2^63. *)

(** [CString.hash]: [h * 19 + c] for each character [c], from the first one, i.e. the
    hash [H k] of the first [k] characters of [s] is [H (k - 1) * 19 + s.[k - 1]]. It is
    a well-founded recursion on [k], whose proof of decrease is erased. The programs
    compiled by CertiRocq inline [Fix] and [Fix_F] (CertiRocq Extract Inline): the
    recursion is then a direct one, which allocates nothing (its depth is the length
    of the string, that of a name). *)
Lemma string_hash_decreases (k : int) :
  PrimInt63.eqb k 0%uint63 = false ->
  Z.to_nat (Uint63.to_Z (PrimInt63.sub k 1%uint63)) < Z.to_nat (Uint63.to_Z k).
Proof.
  intros E. apply Uint63.eqb_false_spec in E.
  assert (Uint63.to_Z k <> 0%Z) by (intros H; apply E, Uint63.to_Z_inj; exact H).
  rewrite Uint63Axioms.sub_spec, Uint63.to_Z_1, Z.mod_small by (generalize (Uint63.to_Z_bounded k); lia).
  generalize (Uint63.to_Z_bounded k). lia.
Qed.

Definition string_hash_body (s : PrimString.string) (k : int)
  (rec : forall k', ltof int (fun k => Z.to_nat (Uint63.to_Z k)) k' k -> int) : int :=
  match PrimInt63.eqb k 0%uint63 as b return PrimInt63.eqb k 0%uint63 = b -> int with
  | true => fun _ => 0%uint63
  | false => fun E =>
    let k' := PrimInt63.sub k 1%uint63 in
    PrimInt63.add (PrimInt63.mul (rec k' (string_hash_decreases k E)) 19%uint63)
      (PrimString.get s k')
  end eq_refl.

Definition string_hash (s : PrimString.string) : int :=
  Fix (well_founded_ltof int (fun k => Z.to_nat (Uint63.to_Z k))) (fun _ => int)
    (string_hash_body s) (PrimString.length s).

(** [Hashset.Combine.combine] and [combinesmall] *)
Definition hash_combine (x y : int) : int := PrimInt63.add (PrimInt63.mul x 65599%uint63) y.
Definition hash_combinesmall (x y : int) : int := PrimInt63.add (PrimInt63.mul 7%uint63 x) y.

(** [DirPath.hash]: from the innermost identifier *)
Fixpoint dirpath_hash_aux (dp : K.dirpath) (h : int) : int :=
  match dp with
  | [] => h
  | id :: dp => dirpath_hash_aux dp (hash_combine (string_hash id) h)
  end.

(** [MBId.hash], where [Int.hash i] is [i land 0x3FFFFFFF] *)
Definition uid_hash (u : K.uid) : int :=
  hash_combine (PrimInt63.land (K.uid_int u) 1073741823%uint63)
    (hash_combine (string_hash (K.uid_id u)) (dirpath_hash_aux (K.uid_dp u) 0%uint63)).

Fixpoint modpath_hash (mp : K.modpath) : int :=
  match mp with
  | K.MPfile dp => hash_combinesmall 1%uint63 (dirpath_hash_aux dp 0%uint63)
  | K.MPbound u => hash_combinesmall 2%uint63 (uid_hash u)
  | K.MPdot mp l => hash_combinesmall 3%uint63 (hash_combine (modpath_hash mp) (string_hash l))
  end.

(** [KerName.hash], the hash that [KerName.make] caches in the name *)
Definition kername_hash (kn : K.kername) : int :=
  PrimInt63.land (hash_combine (modpath_hash (K.kn_modpath kn)) (string_hash (K.kn_label kn)))
    1073741823%uint63.

(** [String.compare], [DirPath.compare], [MBId.compare] and [ModPath.compare]. The
    integers of bound module identifiers are counters, nonnegative: [Int.compare]
    orders them as the unsigned comparison does. *)
Fixpoint dirpath_compare (dp dp' : K.dirpath) : comparison :=
  match dp, dp' with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | id :: dp, id' :: dp' =>
    match PrimString.compare id id' with Eq => dirpath_compare dp dp' | c => c end
  end.

Definition uid_compare (u u' : K.uid) : comparison :=
  match PrimInt63.compare (K.uid_int u) (K.uid_int u') with
  | Eq =>
    match PrimString.compare (K.uid_id u) (K.uid_id u') with
    | Eq => dirpath_compare (K.uid_dp u) (K.uid_dp u')
    | c => c
    end
  | c => c
  end.

Fixpoint modpath_compare (mp mp' : K.modpath) : comparison :=
  match mp, mp' with
  | K.MPfile dp, K.MPfile dp' => dirpath_compare dp dp'
  | K.MPbound u, K.MPbound u' => uid_compare u u'
  | K.MPdot mp l, K.MPdot mp' l' =>
    match PrimString.compare l l' with Eq => modpath_compare mp mp' | c => c end
  | K.MPfile _, _ => Lt
  | K.MPbound _, K.MPfile _ => Gt
  | K.MPbound _, K.MPdot _ _ => Lt
  | K.MPdot _ _, _ => Gt
  end.

(** [MPmap.find] *)
Fixpoint mpmap_find {V} (mp : K.modpath) (m : K.omap K.modpath V) : option V :=
  match m with
  | K.MEmpty => None
  | K.MNode l mp' v r =>
    match modpath_compare mp mp' with
    | Eq => Some v
    | Lt => mpmap_find mp l
    | Gt => mpmap_find mp r
    end
  end.

(** The bucket of the hash [h] in a hash map ([Int.Map.find]): the hashes are
    nonnegative, ordered as the unsigned comparison does *)
Fixpoint hmap_bucket {K V} (h : int) (m : K.hmap K V) : K.omap K V :=
  match m with
  | K.MEmpty => K.MEmpty
  | K.MNode l h' b r =>
    if PrimInt63.ltb h h' then hmap_bucket h l
    else if PrimInt63.ltb h' h then hmap_bucket h r
    else b
  end.

(** A key of a bucket, all of whose keys have the same hash: few of them *)
Fixpoint omap_find {K V} (eqb : K -> K -> bool) (k : K) (m : K.omap K V) : option V :=
  match m with
  | K.MEmpty => None
  | K.MNode l k' v r =>
    if eqb k k' then Some v
    else match omap_find eqb k l with Some v => Some v | None => omap_find eqb k r end
  end.

(** [HMap.find], for the hash [h] of [k] *)
Definition hmap_find {K V} (eqb : K -> K -> bool) (h : int) (k : K) (m : K.hmap K V)
  : option V :=
  omap_find eqb k (hmap_bucket h m).

Definition knmap_find {V} (kn : K.kername) (m : K.hmap K.kername V) : option V :=
  hmap_find kername_eqb (kername_hash kn) kn m.

Definition find_mp (mp : K.modpath) (reso : K.delta_resolver) : option K.modpath :=
  mpmap_find mp (K.dr_mps reso).

Fixpoint find_prefix_aux (reso : K.delta_resolver) (mp : K.modpath) : option K.modpath :=
  match find_mp mp reso with
  | Some mp' => Some mp'
  | None =>
    match mp with
    | K.MPdot mp l => option_map (fun mp => K.MPdot mp l) (find_prefix_aux reso mp)
    | _ => None
    end
  end.

Definition find_prefix (reso : K.delta_resolver) (mp : K.modpath) : K.modpath :=
  match find_prefix_aux reso mp with Some mp' => mp' | None => mp end.

(** Mod_subst.kn_of_delta *)
Definition kn_of_delta (reso : K.delta_resolver) (kn : K.kername) : K.kername :=
  match knmap_find kn (K.dr_kns reso) with
  | Some (K.Equiv kn') => kn'
  | Some (K.Inline _ (Some _)) => kn
  | _ => {| K.kn_modpath := find_prefix reso (K.kn_modpath kn); K.kn_label := K.kn_label kn |}
  end.

(** The declarations of a module are those of its signature, which are found by
    their canonical names (Modops.add_module): each declaration whose name is
    canonical is translated. *)

(** Register_type actions: the primitive types *)
Definition retro_action (r : K.retro_action) (rk : Environment.Retroknowledge.t)
  : Environment.Retroknowledge.t :=
  match r with
  | K.Register_type p c =>
    let kn := Some (kername (canonical c)) in
    let '(Environment.Retroknowledge.mk_retroknowledge i f s a) := rk in
    if PrimInt63.eqb p 0 then Environment.Retroknowledge.mk_retroknowledge kn f s a
    else if PrimInt63.eqb p 1 then Environment.Retroknowledge.mk_retroknowledge i kn s a
    else if PrimInt63.eqb p 2 then Environment.Retroknowledge.mk_retroknowledge i f kn a
    else if PrimInt63.eqb p 3 then Environment.Retroknowledge.mk_retroknowledge i f s kn
    else rk
  | K.Register_ind _ _ => rk
  end.

Section Fold.

  Context {E : Type}.
  (** The constants and inductive types, by their canonical kernel names *)
  Context (add_const : K.kername -> K.constant_body -> E -> E).
  Context (add_mind : K.kername -> K.mutual_inductive_body -> E -> E).
  Context (add_retro : K.retro_action -> E -> E).

  (** The declarations of the module [mb] of path [mp], in their order (as
      Modops.add_module) *)
  Fixpoint module_fold (mp : K.modpath) (mb : K.module_body) (e : E) {struct mb} : E :=
    match mb with
    | K.ModBody _ (K.NoFunctor s) _ delta retro =>
      let fix fields (s : list (K.id * K.structure_field_body)) e :=
        match s with
        | [] => e
        | (l, f) :: s =>
          let kn := {| K.kn_modpath := mp; K.kn_label := l |} in
          let canon := kername_eqb (kn_of_delta delta kn) kn in
          fields s
            match f with
            | K.SFBconst cb => if canon then add_const kn cb e else e
            | K.SFBmind mib => if canon then add_mind kn mib e else e
            | K.SFBmodule mb => module_fold (K.MPdot mp l) mb e
            | _ => e
            end
        end in
      fold_left (fun e r => add_retro r e) retro (fields s e)
    | K.ModBody _ (K.MoreFunctor _ _ _) _ _ _ => e
    end.

  Definition library_fold (c : K.compiled_library) (e : E) : E :=
    module_fold (K.MPfile (K.comp_name c)) (K.comp_mod c) e.

End Fold.

(** The universes a library declares *)
Definition library_universes (c : K.compiled_library) : ContextSet.t :=
  context_set (snd (K.comp_univs c)).

(** ** Discharge (kernel/cooking.ml)

    The opaque proofs of the constants of sections are kept as they are in the
    section, with the information to discharge them ([K.cooking_info]): their
    abstraction over the variables and universes of the section, and the application
    of the constants and inductive types of the section to the variables they are
    abstracted over. *)

(** UVars.make_instance_subst: the levels of [inst] are replaced by the variables *)
Definition instance_subst (inst : list K.level) (l : K.level) : K.level :=
  let fix find i ls :=
    match ls with
    | [] => l
    | l' :: ls => if level_eqb l l' then K.LVar i else find (PrimInt63.add i 1) ls
    end in
  find 0%uint63 inst.

Definition named_id (d : K.named_declaration) : K.id :=
  match d with K.NLocalAssum na _ | K.NLocalDef na _ _ => fst na end.

(** Cooking.discharge_inst: the positions, in the context [ctx] of the section, of the
    variables [rev_inst] (innermost first) a declaration is to be applied to,
    outermost first *)
Definition discharge_inst (ctx : K.named_context) (rev_inst : list K.id) : list int :=
  let fix aux k relargs ctx ri :=
    match ctx, ri with
    | d :: ctx, id :: ri' =>
      if pstring_eqb (named_id d) id then aux (PrimInt63.add k 1) (k :: relargs) ctx ri'
      else aux (PrimInt63.add k 1) relargs ctx ri
    | _, _ => relargs
    end in
  aux 1%uint63 [] ctx rev_inst.

(** Cooking.find_var *)
Definition find_var (ctx : K.named_context) (x : K.id) : option int :=
  let fix aux k ctx :=
    match ctx with
    | [] => None
    | d :: ctx => if pstring_eqb (named_id d) x then Some (PrimInt63.add k 1) else aux (PrimInt63.add k 1) ctx
    end in
  aux 0%uint63 ctx.

Definition kerpair_user_eqb (c c' : K.kerpair) : bool := kername_eqb (user c) (user c').

Definition append_instance (u u' : K.instance) : K.instance := (fst u ++ fst u', snd u ++ snd u').

(** Cooking.expand_constr: the constants and inductive types of the section are
    applied to the variables of the section [ctx] they are abstracted over, and the
    variables of [ctx] are replaced by de Bruijn indices *)
Definition expand_constr (ei : K.expand_info) (ctx : K.named_context) (c : K.constr) : K.constr :=
  let find_const c := hmap_find kerpair_user_eqb (kername_hash (user c)) c (fst ei) in
  let find_mind m := hmap_find kerpair_user_eqb (kername_hash (user m)) m (snd ei) in
  let make_inst k (ri : list K.id) := map (fun n => K.Rel (PrimInt63.add k n)) (discharge_inst ctx ri) in
  let nri (ri : list K.id) := Uint63.of_Z (Z.of_nat (List.length ri)) in
  let succ k := PrimInt63.add k 1 in
  let fix substrec (fuel : nat) (k : int) (c : K.constr) :=
    match fuel with
    | O => c
    | S fuel =>
      match c with
      | K.Case ci u pms p r iv t brs =>
        match find_mind (fst (K.ci_ind ci)) with
        | Some (ri, au) =>
          let ci := {| K.ci_ind := K.ci_ind ci; K.ci_npar := PrimInt63.add (K.ci_npar ci) (nri ri);
                       K.ci_cstr_ndecls := K.ci_cstr_ndecls ci; K.ci_cstr_nargs := K.ci_cstr_nargs ci |} in
          map_with_binders succ (substrec fuel) k
            (K.Case ci (append_instance au u) (make_inst k ri ++ pms) p r iv t brs)
        | None => map_with_binders succ (substrec fuel) k c
        end
      | K.Ind (m, i) u =>
        match find_mind m with
        | Some (ri, au) => mkApp (K.Ind (m, i) (append_instance au u)) (make_inst k ri)
        | None => c
        end
      | K.Construct ((m, i), j) u =>
        match find_mind m with
        | Some (ri, au) => mkApp (K.Construct ((m, i), j) (append_instance au u)) (make_inst k ri)
        | None => c
        end
      | K.Const cst u =>
        match find_const cst with
        | Some (ri, au) => mkApp (K.Const cst (append_instance au u)) (make_inst k ri)
        | None => c
        end
      | K.Proj (p, b) r c' =>
        let p := match find_mind (fst (K.proj_ind p)) with
                 | Some (ri, _) =>
                   {| K.proj_ind := K.proj_ind p; K.proj_npars := PrimInt63.add (K.proj_npars p) (nri ri);
                      K.proj_arg := K.proj_arg p; K.proj_name := K.proj_name p |}
                 | None => p
                 end in
        K.Proj (p, b) r (substrec fuel k c')
      | K.Var x =>
        match find_var ctx x with Some n => K.Rel (PrimInt63.add k n) | None => c end
      | _ => map_with_binders succ (substrec fuel) k c
      end
    end in
  match fst ei, snd ei, ctx with
  | K.MEmpty, K.MEmpty, [] => c
  | _, _, _ => substrec (size c) 0%uint63 c
  end.

Definition expand_subst (ei : K.expand_info) (ctx : K.named_context) (ausubst : K.instance)
  (c : K.constr) : K.constr :=
  subst_univs_level (instance_subst (snd ausubst)) (expand_constr ei ctx c).

(** Cooking.abstract_named_context: the context of the section, each declaration
    expanded in the context of the ones before it *)
Fixpoint abstract_named_context (ei : K.expand_info) (ausubst : K.instance) (ctx : K.named_context)
  : K.rel_context :=
  match ctx with
  | [] => []
  | d :: ctx' =>
    let d := match d with
             | K.NLocalAssum (x, r) t => K.LocalAssum (K.Name x, r) (expand_subst ei ctx' ausubst t)
             | K.NLocalDef (x, r) b t =>
               K.LocalDef (K.Name x, r) (expand_subst ei ctx' ausubst b) (expand_subst ei ctx' ausubst t)
             end in
    d :: abstract_named_context ei ausubst ctx'
  end.

Definition it_mkLambda_or_LetIn (t : K.constr) (ctx : K.rel_context) : K.constr :=
  fold_left (fun t d => match d with
                     | K.LocalAssum na u => K.Lambda na u t
                     | K.LocalDef na b u => K.LetIn na b u t
                     end) ctx t.

(** Cooking.abstract_as_body *)
Definition abstract_as_body (info : K.cooking_info) (c : K.constr) : K.constr :=
  let '(ei, ai) := info in
  it_mkLambda_or_LetIn (expand_subst ei (K.abstr_ctx ai) (K.abstr_ausubst ai) c)
    (abstract_named_context ei (K.abstr_ausubst ai) (K.abstr_ctx ai)).

(** Discharge.cook_opaque_proofterm: the innermost section first *)
Definition cook_opaque (infos : list K.cooking_info) (c : K.constr) : K.constr :=
  fold_right abstract_as_body c infos.

(** ** Substitution (kernel/mod_subst.ml)

    The opaque proofs of the constants of the applications of functors are those of
    the functors, with the substitutions of their parameters by the arguments. *)

(** Mod_subst.subst_mp_opt: the substitution of the longest prefix of [mp] that is
    substituted, and its delta resolver *)
Fixpoint subst_mp_opt (s : K.substitution) (mp : K.modpath) : option (K.modpath * K.delta_resolver) :=
  match mpmap_find mp s with
  | Some r => Some (K.dr_root r, r)
  | None =>
    match mp with
    | K.MPdot mp1 l => option_map (fun '(mp1', r) => (K.MPdot mp1' l, r)) (subst_mp_opt s mp1)
    | _ => None
    end
  end.

Definition mk_kn (mp : K.modpath) (l : K.id) : K.kername := {| K.kn_modpath := mp; K.kn_label := l |}.

(** Mod_subst.subst_con0 and subst_mind: the substituted names, and the term the
    constant is to be inlined as, if any *)
Definition subst_kerpair (s : K.substitution) (c : K.kerpair)
  : option (K.kerpair * option (K.univ_abstracted K.constr)) :=
  let mpu := K.kn_modpath (user c) in
  let mpc := K.kn_modpath (canonical c) in
  let l := K.kn_label (user c) in
  let o1 := subst_mp_opt s mpu in
  (* The names of [KSame] are the same: their module paths need no comparison *)
  let o2 := match c with
            | K.KSame _ => o1
            | K.KDual _ _ => if modpath_eqb mpu mpc then o1 else subst_mp_opt s mpc
            end in
  let dual :=
    match o1, o2 with
    | None, None => None
    | Some (mp1, r), None => Some (mp1, mpc, r, true)
    | None, Some (mp2, r) => Some (mpu, mp2, r, false)
    | Some (mp1, _), Some (mp2, r) => Some (mp1, mp2, r, false)
    end in
  match dual with
  | None => None
  | Some (mpu, mpc, r, isuser) =>
    let knu := mk_kn mpu l in
    let knc := mk_kn mpc l in
    let x := if isuser then knu else knc in
    let y := kn_of_delta r x in
    let knc' := if kername_eqb y x then knc else y in
    let find kn := match knmap_find kn (K.dr_kns r) with
                   | Some (K.Inline _ o) => Some o
                   | _ => None
                   end in
    let inline := match find knu with
                  | Some o => o
                  | None => if kername_eqb knu knc then None
                            else match find knc with Some o => o | None => None end
                  end in
    Some (if kername_eqb knu knc' then K.KSame knu else K.KDual knu knc', inline)
  end.

(** Vars.univ_instantiate_constr: the universe variables instantiated by [u] *)
Definition univ_instantiate (u : K.instance) (c : K.constr) : K.constr :=
  subst_univs_level (fun l => match l with
                              | K.LVar i => match nth_error (snd u) (nat_of_int i) with
                                            | Some l => l | None => l end
                              | l => l
                              end) c.

(** Mod_subst.map_kn: the names of the inductive types and constants are mapped *)
Definition map_kn (fmind : K.mutind -> K.mutind) (fconst : K.constant -> K.instance -> K.constr)
  (c : K.constr) : K.constr :=
  let fix map (fuel : nat) (u : unit) (c : K.constr) :=
    match fuel with
    | O => c
    | S fuel =>
      match c with
      | K.Const cst u => fconst cst u
      | K.Ind (m, i) u => K.Ind (fmind m, i) u
      | K.Construct ((m, i), j) u => K.Construct ((fmind m, i), j) u
      | K.Proj (p, b) r t =>
        let p := {| K.proj_ind := (fmind (fst (K.proj_ind p)), snd (K.proj_ind p));
                    K.proj_npars := K.proj_npars p; K.proj_arg := K.proj_arg p;
                    K.proj_name := K.proj_name p |} in
        K.Proj (p, b) r (map fuel tt t)
      | K.Case ci u pms p r iv t brs =>
        let ci := {| K.ci_ind := (fmind (fst (K.ci_ind ci)), snd (K.ci_ind ci)); K.ci_npar := K.ci_npar ci;
                     K.ci_cstr_ndecls := K.ci_cstr_ndecls ci; K.ci_cstr_nargs := K.ci_cstr_nargs ci |} in
        map_with_binders id (map fuel) tt (K.Case ci u pms p r iv t brs)
      | c => map_with_binders id (map fuel) tt c
      end
    end in
  map (size c) tt c.

Definition subst_mind (s : K.substitution) (m : K.mutind) : K.mutind :=
  match subst_kerpair s m with Some (m', _) => m' | None => m end.

(** Mod_subst.subst_mps *)
Definition subst_mps (s : K.substitution) (c : K.constr) : K.constr :=
  map_kn (subst_mind s)
    (fun cst u => match subst_kerpair s cst with
                  | Some (cst', None) => K.Const cst' u
                  | Some (_, Some (t, _)) => univ_instantiate u t
                  | None => K.Const cst u
                  end) c.

(** Mod_subst.subst_mps_list: the last substitution of [substs] first *)
Definition subst_mps_list (substs : list K.substitution) (c : K.constr) : K.constr :=
  match substs with
  | [] => c
  | _ =>
    map_kn (fun m => fold_right subst_mind m substs)
      (fun cst u =>
         let r := fold_right (fun s (r : K.constant + K.constr) =>
                                match r with
                                | inl cst =>
                                  match subst_kerpair s cst with
                                  | Some (cst', None) => inl cst'
                                  | Some (_, Some (t, _)) => inr (univ_instantiate u t)
                                  | None => inl cst
                                  end
                                | inr t => inr (subst_mps s t)
                                end) (inl cst) substs in
         match r with inl cst => K.Const cst u | inr t => t end) c
  end.

(** The opaque proofs of the table [t] of the library [dp], discharged and
    substituted (Library.access_opaque_table) *)
(** The table of opaque proofs [t], by their indices *)
Definition opaque_map (t : K.opaque_table) : IntMap.tree (K.constr * K.delayed_universes) :=
  fst (fold_left (fun '(m, i) p =>
                    (match p with Some cu => IntMap.set m i cu | None => m end,
                     PrimInt63.add i 1)) t (IntMap.Leaf, 0%uint63)).

(** The universes of the private levels [σ] of an opaque proof, discharged as it is
    (their bounds can be universes of the sections) *)
Definition cook_private (infos : list K.cooking_info) (σ : private_univs) : private_univs :=
  match σ with
  | [] => []
  | _ =>
    fold_right (fun (info : K.cooking_info) σ =>
                  let f := instance_subst (snd (K.abstr_ausubst (snd info))) in
                  map (fun pu => (fst pu, subst_universe f (snd pu))) σ) σ infos
  end.

Definition table_opaque (dp : K.dirpath) (t : IntMap.tree (K.constr * K.delayed_universes))
  (o : K.opaque) : option (K.constr * private_univs) :=
  if dirpath_eqb (K.op_library o) dp then
    match IntMap.get t (K.op_index o) with
    | Some (c, d) =>
      Some (subst_mps_list (K.op_substs o) (cook_opaque (K.op_discharge o) c),
            cook_private (K.op_discharge o) (delayed_private d))
    | None => None
    end
  else None.

(** The instances of inductive types as they are in the kernel's terms: those of the
    template polymorphic ones are given by TemplateInst.v *)
Definition kernel_ind_instance (_ : K.mutind) (u : K.instance) (_ : list K.constr) : Instance.t :=
  instance u.
