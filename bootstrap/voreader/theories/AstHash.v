(* Hashes of MetaRocq's declarations, to compare the translation of the declarations of a
   library read from its .vo file (voreader.v) with MetaRocq's quotation of them
   (ref/quoteref.sh). The sets of universes are hashed by their elements, as their
   trees depend on the order of insertion. *)

From Stdlib Require Import ZArith List Uint63 PrimString PrimFloat SpecFloat FloatOps.
From Stdlib Require Init.Byte.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames UnivConstraintType Levels Sorts Universes.
From MetaRocq.Template Require Import Ast.
Import ListNotations.

Local Open Scope uint63_scope.

Definition mix (h x : int) : int := h * 31 + x.

Definition int_of_nat (n : nat) : int := Nat.iter n (fun i => i + 1) 0.

Definition hnat (h : int) (n : nat) : int := mix h (int_of_nat n).

Definition hbool (h : int) (b : bool) : int := mix h (if b then 1 else 0).

Fixpoint hlist {A} (f : int -> A -> int) (h : int) (l : list A) : int :=
  match l with [] => mix h 0 | x :: l => hlist f (f (mix h 1) x) l end.

Definition hopt {A} (f : int -> A -> int) (h : int) (o : option A) : int :=
  match o with None => mix h 0 | Some x => f (mix h 1) x end.

Fixpoint hbs (h : int) (s : String.t) : int :=
  match s with
  | String.EmptyString => mix h 0
  | String.String b s => hbs (mix h (Uint63.of_Z (Z.of_N (Byte.to_N b)))) s
  end.

Definition hps (h : int) (s : PrimString.string) : int :=
  let n := PrimString.length s in
  let fix go (fuel : nat) (i : int) (h : int) :=
    match fuel with
    | O => h
    | S fuel => if i <? n then go fuel (i + 1) (mix h (PrimString.get s i)) else h
    end in
  go (Z.to_nat (Uint63.to_Z n)) 0 (mix h n).

Fixpoint hmp (h : int) (mp : modpath) : int :=
  match mp with
  | MPfile dp => hlist hbs (mix h 0) dp
  | MPbound dp id n => hnat (hbs (hlist hbs (mix h 1) dp) id) n
  | MPdot mp id => hbs (hmp (mix h 2) mp) id
  end.

Definition hkn (h : int) (kn : kername) : int := hbs (hmp h (fst kn)) (snd kn).

Definition hind (h : int) (i : inductive) : int := hnat (hkn h (inductive_mind i)) (inductive_ind i).

Definition hlevel (h : int) (l : Level.t) : int :=
  match l with
  | Level.lzero => mix h 0
  | Level.level g =>
    mix (hbs (hlist hps (mix h 1) (UGlobal.library g)) (UGlobal.process g)) (UGlobal.uid g)
  | Level.lvar n => hnat (mix h 2) n
  end.

Definition hulvl (h : int) (u : UnivLvl.t) : int :=
  hlist (fun h '(l, n) => hnat (hlevel h l) n) h (LevelExprSet.elements u).

Definition hsort (h : int) (s : Universe.t) : int :=
  hulvl (mix h (match Universe.s s with Sort.sProp => 0 | Sort.sSProp => 1 | Sort.sType => 2 end))
    (Universe.l s).

Definition hinst : int -> Instance.t -> int := hlist hulvl.

Definition hcstrs (h : int) (cs : UnivConstraintSet.t) : int :=
  hlist (fun h '(l, ct, l') =>
           hulvl (mix (hulvl h l) (match ct with ConstraintType.Le => 0 | ConstraintType.Eq => 1 end)) l')
    h (UnivConstraintSet.elements cs).

Definition hname (h : int) (n : name) : int :=
  match n with nAnon => mix h 0 | nNamed id => hbs (mix h 1) id end.

Definition hrel (h : int) (r : relevance) : int :=
  mix h (match r with Relevant => 0 | Irrelevant => 1 end).

Definition hfloat (h : int) (f : float) : int :=
  match Prim2SF f with
  | S754_zero s => hbool (mix h 0) s
  | S754_infinity s => hbool (mix h 1) s
  | S754_nan => mix h 2
  | S754_finite s m e => mix (mix (hbool (mix h 3) s) (Uint63.of_Z (Zpos m))) (Uint63.of_Z e)
  end.

Section Hash.

(* Whether the instances of inductive types, and the names of binders, are hashed *)
Context (hind_inst hnames : bool).

Definition haname (h : int) (na : aname) : int :=
  hrel (if hnames then hname h (binder_name na) else h) (binder_relevance na).

Definition hiinst (h : int) (u : Instance.t) : int := if hind_inst then hinst h u else h.

Fixpoint hterm (h : int) (t : term) : int :=
  match t with
  | tRel n => hnat (mix h 0) n
  | tVar id => hbs (mix h 1) id
  | tEvar n args => hlist hterm (hnat (mix h 2) n) args
  | tUniv s => hsort (mix h 3) s
  | tCast c k t =>
    hterm (mix (hterm (mix h 4) c) (match k with VmCast => 0 | NativeCast => 1 | Cast => 2 end)) t
  | tProd na t u => hterm (hterm (haname (mix h 5) na) t) u
  | tLambda na t u => hterm (hterm (haname (mix h 6) na) t) u
  | tLetIn na b t u => hterm (hterm (hterm (haname (mix h 7) na) b) t) u
  | tApp f args => hlist hterm (hterm (mix h 8) f) args
  | tConst kn u => hinst (hkn (mix h 9) kn) u
  | tInd i u => hiinst (hind (mix h 10) i) u
  | tConstruct i k u => hiinst (hnat (hind (mix h 11) i) k) u
  | tCase ci p c brs =>
    let h := hrel (hnat (hind (mix h 12) (ci_ind ci)) (ci_npar ci)) (ci_relevance ci) in
    let h := hterm (hlist haname (hlist hterm (hiinst h (puinst p)) (pparams p)) (pcontext p))
               (preturn p) in
    hlist (fun h br => hterm (hlist haname h (bcontext br)) (bbody br)) (hterm h c) brs
  | tProj p c =>
    hterm (hnat (hnat (hind (mix h 13) (proj_ind p)) (proj_npars p)) (proj_arg p)) c
  | tFix mfix i =>
    hnat (hlist (fun h d => hnat (hterm (hterm (haname h (dname d)) (dtype d)) (dbody d)) (rarg d))
            (mix h 14) mfix) i
  | tCoFix mfix i =>
    hnat (hlist (fun h d => hnat (hterm (hterm (haname h (dname d)) (dtype d)) (dbody d)) (rarg d))
            (mix h 15) mfix) i
  | tInt i => mix (mix h 16) i
  | tFloat f => hfloat (mix h 17) f
  | tString s => hps (mix h 18) s
  | tArray u elems def ty => hterm (hterm (hlist hterm (hulvl (mix h 19) u) elems) def) ty
  end.

Definition hdecl (h : int) (d : context_decl) : int :=
  hterm (hopt hterm (haname h (decl_name d)) (decl_body d)) (decl_type d).

Definition hctx : int -> context -> int := hlist hdecl.

Definition hulvls (h : int) (u : ulvls_decl) : int :=
  match u with
  | Monomorphic_ctx => mix h 0
  | Polymorphic_ctx (names, cs) => hcstrs (hlist hname (mix h 1) names) cs
  end.

Definition hcb (h : int) (cb : Env.constant_body) : int :=
  hrel (hulvls (hopt hterm (hterm h (Env.cst_type cb)) (Env.cst_body cb)) (Env.cst_ulvls cb))
    (Env.cst_relevance cb).

Definition hctor (h : int) (c : Env.constructor_body) : int :=
  hnat (hterm (hlist hterm (hctx (hbs h (Env.cstr_name c)) (Env.cstr_args c)) (Env.cstr_indices c))
          (Env.cstr_type c)) (Env.cstr_arity c).

Definition hproj (h : int) (p : Env.projection_body) : int :=
  hterm (hrel (hbs h (Env.proj_name p)) (Env.proj_relevance p)) (Env.proj_type p).

Definition hone (h : int) (o : Env.one_inductive_body) : int :=
  let h := hterm (hsort (hctx (hbs h (Env.ind_name o)) (Env.ind_indices o)) (Env.ind_univ o))
             (Env.ind_type o) in
  let h := mix h (match Env.ind_kelim o with
                  | IntoSProp => 0 | IntoPropSProp => 1 | IntoSetPropSProp => 2 | IntoAny => 3
                  end) in
  hrel (hlist hproj (hlist hctor h (Env.ind_ctors o)) (Env.ind_projs o)) (Env.ind_relevance o).

Definition hmib (h : int) (m : Env.mutual_inductive_body) : int :=
  let h := mix h (match Env.ind_finite m with Finite => 0 | CoFinite => 1 | BiFinite => 2 end) in
  let h := hlist hone (hctx (hnat h (Env.ind_npars m)) (Env.ind_params m)) (Env.ind_bodies m) in
  hopt (hlist (fun h v => mix h (match v with
                                 | Variance.Irrelevant => 0 | Variance.Covariant => 1
                                 | Variance.Invariant => 2 end)))
    (hulvls h (Env.ind_ulvls m)) (Env.ind_variance m).

Definition hglobal_decl (d : Env.global_decl) : int :=
  match d with
  | Env.ConstantDecl cb => hcb 0 cb
  | Env.InductiveDecl m => hmib 1 m
  end.

End Hash.

(* The lines "name hash" of the declarations *)
Fixpoint hex_aux (fuel : nat) (i : int) (acc : String.t) : String.t :=
  match fuel with
  | O => acc
  | S fuel =>
    let d := PrimInt63.mod i 16 in
    let c := if d <? 10 then 48 + d else 87 + d in
    let acc := String.String (match Byte.of_N (Z.to_N (Uint63.to_Z c)) with
                              | Some b => b | None => Byte.x00 end) acc in
    let i := i / 16 in
    if i =? 0 then acc else hex_aux fuel i acc
  end.

Definition hex (i : int) : String.t := hex_aux 16 i String.EmptyString.

(* The hash, the hash without the instances of inductive types and the hash without
   the names of binders *)
Definition decl_line (kn : kername) (d : Env.global_decl) : String.t :=
  String.append (string_of_kername kn)
    (String.append " " (String.append (hex (hglobal_decl true true d))
       (String.append " " (String.append (hex (hglobal_decl false true d))
          (String.append " " (hex (hglobal_decl true false d))))))).
