(* The hashes of the values that the reader decodes from a .vo file (Decode.v): of its
   opaque proofs ([hopaques]) and of its library ([hlibrary]), to compare with those of
   the kernel's values, as read by OCaml (ref/refterms.ml, which computes the same
   hashes on Rocq's own types). The reports of the reader print them (Reports.v). *)

From Stdlib Require Import ZArith List Uint63 PrimString.
From CertiRocq.VoReader Require Import IntMap Kernel Decode.
Import ListNotations.

Local Open Scope uint63_scope.
Local Open Scope pstring_scope.

(** The terms and the opaque proofs *)

Definition mix (h x : int) : int := h * 31 + x.

Definition len_int {A} (l : list A) : int := fold_left (fun n _ => n + 1) l 0.

Definition hstr (h : int) (s : string) : int :=
  let n := length s in
  let fix go (fuel : nat) (i : int) (h : int) :=
    match fuel with
    | O => h
    | S fuel => if i <? n then go fuel (i + 1) (mix h (PrimString.get s i)) else h
    end in
  go (heap_fuel n) 0 (mix h n).

Definition hlist {A} (f : int -> A -> int) (h : int) (l : list A) : int :=
  fold_left f l (mix h (len_int l)).

Definition hdp := hlist hstr.

Definition hname (h : int) (n : name) : int :=
  match n with Anonymous => mix h 0 | Name x => hstr (mix h 1) x end.

Definition huid (h : int) (u : uid) : int := hdp (hstr (mix h (uid_int u)) (uid_id u)) (uid_dp u).

Fixpoint hmp (h : int) (mp : modpath) : int :=
  match mp with
  | MPfile dp => hdp (mix h 0) dp
  | MPbound u => huid (mix h 1) u
  | MPdot mp l => hstr (hmp (mix h 2) mp) l
  end.

Definition hkn (h : int) (kn : kername) : int := hstr (hmp h (kn_modpath kn)) (kn_label kn).

Definition hkp (h : int) (c : kerpair) : int :=
  match c with KSame kn => hkn (mix h 0) kn | KDual u c => hkn (hkn (mix h 1) u) c end.

Definition hind (h : int) (i : inductive) : int := mix (hkp h (fst i)) (snd i).
Definition hcons (h : int) (c : constructor) : int := mix (hind h (fst c)) (snd c).

Definition hlevel (h : int) (l : level) : int :=
  match l with
  | LSet => mix h 0
  | LGlobal dp s n => mix (hstr (hdp (mix h 1) dp) s) n
  | LVar n => mix (mix h 2) n
  end.

Definition huniv := hlist (fun h (e : level * int) => mix (hlevel h (fst e)) (snd e)).

Definition hqvar (h : int) (q : qvar) : int :=
  match q with
  | QVar n => mix (mix h 0) n
  | QUnif s n => mix (hstr (mix h 1) s) n
  | QGlobal dp x => hstr (hdp (mix h 2) dp) x
  end.

Definition hquality (h : int) (q : quality) : int :=
  match q with
  | QVarQ q => hqvar (mix h 0) q
  | QConstant q => mix (mix h 1) (match q with QProp => 0 | QSProp => 1 | QType => 2 end)
  end.

Definition hinst (h : int) (u : instance) : int := hlist hlevel (hlist hquality h (fst u)) (snd u).

Definition hsort (h : int) (s : sort) : int :=
  match s with
  | SrtSProp => mix h 0
  | SrtProp => mix h 1
  | SrtSet => mix h 2
  | SrtType u => huniv (mix h 3) u
  | SrtQSort q u => huniv (hqvar (mix h 4) q) u
  end.

Definition hrel (h : int) (r : relevance) : int :=
  match r with
  | Relevant => mix h 0
  | Irrelevant => mix h 1
  | RelevanceVar q => hqvar (mix h 2) q
  end.

Definition hannot (h : int) (a : binder_annot name) : int := hrel (hname h (fst a)) (snd a).

Definition hck (h : int) (k : cast_kind) : int :=
  mix h (match k with VMcast => 0 | NATIVEcast => 1 | DEFAULTcast => 2 end).

Definition hints := hlist mix.

Fixpoint hc (h : int) (c : constr) : int :=
  match c with
  | Rel n => mix (mix h 0) n
  | Var x => hstr (mix h 1) x
  | Sort s => hsort (mix h 4) s
  | Cast c k t => hc (hck (hc (mix h 5) c) k) t
  | Prod na t u => hc (hc (hannot (mix h 6) na) t) u
  | Lambda na t u => hc (hc (hannot (mix h 7) na) t) u
  | LetIn na b t u => hc (hc (hc (hannot (mix h 8) na) b) t) u
  | App f args => fold_left hc args (mix (hc (mix h 9) f) (len_int args))
  | Const c u => hinst (hkp (mix h 10) c) u
  | Ind i u => hinst (hind (mix h 11) i) u
  | Construct c u => hinst (hcons (mix h 12) c) u
  | Case ci u pms (nas, p) r iv c brs =>
    let h := mix h 13 in
    let h := hints (hints (mix (hind h (ci_ind ci)) (ci_npar ci)) (ci_cstr_ndecls ci))
                   (ci_cstr_nargs ci) in
    let h := hinst h u in
    let h := fold_left hc pms (mix h (len_int pms)) in
    let h := hrel (hc (hlist hannot h nas) p) r in
    let h := match iv with
             | None => mix h 0
             | Some l => fold_left hc l (mix (mix h 1) (len_int l))
             end in
    let h := hc h c in
    fold_left (fun h br => hc (hlist hannot h (fst br)) (snd br)) brs (mix h (len_int brs))
  | Fix ra i nas tys bds =>
    let h := hlist hannot (mix (hints (mix h 14) ra) i) nas in
    let h := fold_left hc tys (mix h (len_int tys)) in
    fold_left hc bds (mix h (len_int bds))
  | CoFix i nas tys bds =>
    let h := hlist hannot (mix (mix h 15) i) nas in
    let h := fold_left hc tys (mix h (len_int tys)) in
    fold_left hc bds (mix h (len_int bds))
  | Proj (pr, b) r c =>
    let h := hkp (mix (mix (hind (mix h 16) (proj_ind pr)) (proj_npars pr)) (proj_arg pr))
                 (proj_name pr) in
    hc (hrel (mix h (if b then 1 else 0)) r) c
  | Int i => mix (mix h 17) i
  (* the bits modulo 2^63, as Int64.to_int in the reference *)
  | Float w =>
    mix (mix h 18) (PrimInt63.lor (PrimInt63.lsl (of_Z (Marshal.hi32 w)) 32) (of_Z (Marshal.lo32 w)))
  | String s => hstr (mix h 19) s
  | Array u es d t =>
    let h := hinst (mix h 20) u in
    hc (hc (fold_left hc es (mix h (len_int es))) d) t
  end.

Fixpoint hset {A} (f : int -> A -> int) (h : int) (s : oset A) : int :=
  match s with SEmpty => h | SNode l v r => hset f (f (hset f h l) v) r end.

Fixpoint hmapv {K V} (g : int -> V -> int) (h : int) (m : omap K V) : int :=
  match m with MEmpty => h | MNode l _ v r => hmapv g (g (hmapv g h l) v) r end.

Definition hcstr (h : int) (c : univ_constraint) : int :=
  let '(l, k, r) := c in
  hlevel (mix (hlevel h l) (match k with Lt => 0 | Le => 1 | Eq => 2 end)) r.

Definition hcontext_set (h : int) (c : context_set) : int :=
  hset hcstr (hmapv (hset hlevel) h (fst c)) (snd c).

Definition hdelayed (h : int) (u : delayed_universes) : int :=
  match u with
  | PrivateMonomorphic => mix h 0
  | PrivatePolymorphic c => hcontext_set (mix h 1) c
  end.

Definition hopaques (t : opaque_table) : int :=
  hlist (fun h o => match o with
                    | None => mix h 0
                    | Some (c, u) => hdelayed (hc (mix h 1) c) u
                    end) 0 t.

(** The library *)

Definition hbool (h : int) (b : bool) : int := mix h (if b then 1 else 0).

Definition hopt {A} (f : int -> A -> int) (h : int) (o : option A) : int :=
  match o with None => mix h 0 | Some x => f (mix h 1) x end.

Fixpoint hmapkv {K V} (f : int -> K -> int) (g : int -> V -> int) (h : int) (m : omap K V) :
  int :=
  match m with MEmpty => h | MNode l k v r => hmapkv f g (g (f (hmapkv f g h l) k) v) r end.

(* The buckets of hash maps are not hashed *)
Definition hhmap {K V} (f : int -> K -> int) (g : int -> V -> int) : int -> hmap K V -> int :=
  hmapv (hmapkv f g).

Definition habs (h : int) (c : abstract_context) : int :=
  let '((qs, us), cs) := c in hset hcstr (hlist hname (hlist hname h qs) us) cs.

Definition hrdecl (h : int) (d : rel_declaration) : int :=
  match d with
  | LocalAssum na t => hc (hannot (mix h 0) na) t
  | LocalDef na b t => hc (hc (hannot (mix h 1) na) b) t
  end.

Definition hrctx := hlist hrdecl.

Definition hndecl (h : int) (d : named_declaration) : int :=
  match d with
  | NLocalAssum (x, r) t => hc (hrel (hstr (mix h 0) x) r) t
  | NLocalDef (x, r) b t => hc (hc (hrel (hstr (mix h 1) x) r) b) t
  end.

Definition hdelta_hint (h : int) (d : delta_hint) : int :=
  match d with
  | Inline l b => hopt (fun h '(c, u) => habs (hc h c) u) (mix (mix h 0) l) b
  | Equiv kn => hkn (mix h 1) kn
  end.

Definition hresolver (h : int) (r : delta_resolver) : int :=
  hhmap hkn hdelta_hint (hmapkv hmp hmp (hmp h (dr_root r)) (dr_mps r)) (dr_kns r).

Definition hsubst := hmapkv hmp hresolver.

Definition habstr_inst (h : int) (a : abstr_inst_info) : int := hinst (hlist hstr h (fst a)) (snd a).

Definition hcooking (h : int) (c : cooking_info) : int :=
  let '((ce, me), a) := c in
  let h := hhmap hkp habstr_inst (hhmap hkp habstr_inst h ce) me in
  hinst (habs (hlist hndecl h (abstr_ctx a)) (abstr_auctx a)) (abstr_ausubst a).

Definition hopaque (h : int) (o : opaque) : int :=
  mix (hdp (hlist hcooking (hlist hsubst h (op_substs o)) (op_discharge o)) (op_library o))
    (op_index o).

Definition hcdef (h : int) (d : constant_def) : int :=
  match d with
  | Undef i => hopt mix (mix h 0) i
  | Def c => hc (mix h 1) c
  | OpaqueDef o => hopaque (mix h 2) o
  | Primitive p => mix (mix h 3) p
  | Symbol b => hbool (mix h 4) b
  end.

Definition huniverses (h : int) (u : universes) : int :=
  match u with Monomorphic => mix h 0 | Polymorphic c => habs (mix h 1) c end.

Definition hflags (h : int) (f : typing_flags) : int :=
  hlist hbool h [check_guarded f; check_positive f; check_universes f; share_reduction f;
                 enable_VM f; enable_native_compiler f; indices_matter f;
                 impredicative_set f; sprop_allowed f; allow_uip f].

Definition hcb (h : int) (cb : constant_body) : int :=
  let h := hcdef (hinst h (const_univ_hyps cb)) (const_body cb) in
  let h := hrel (hc h (const_type cb)) (const_relevance cb) in
  hflags (hbool (huniverses h (const_universes cb)) (const_inline_code cb))
    (const_typing_flags cb).

Definition hsquash (h : int) (s : squash_info) : int :=
  match s with AlwaysSquashed => mix h 0 | SometimesSquashed qs => hset hquality (mix h 1) qs end.

Definition hone (h : int) (o : one_inductive_body) : int :=
  let h := hc (hsort (hrctx (hstr h (mind_typename o)) (mind_arity_ctxt o)) (mind_sort o))
             (mind_user_arity o) in
  let h := hlist hc (hlist hstr h (mind_consnames o)) (mind_user_lc o) in
  let h := hopt hsquash (mix (mix h (mind_nrealargs o)) (mind_nrealdecls o)) (mind_squashed o) in
  let h := hlist (fun h '(ctx, c) => hc (hrctx h ctx) c) h (mind_nf_lc o) in
  let h := hints (hints h (mind_consnrealargs o)) (mind_consnrealdecls o) in
  mix (mix (hrel h (mind_relevance o)) (mind_nb_constant o)) (mind_nb_args o).

Definition hrecord (h : int) (r : record_info) : int :=
  match r with
  | NotRecord => mix h 0
  | FakeRecord => mix h 1
  | PrimRecord rs =>
    hlist (fun h '(x, ls, rs, ts) => hlist hc (hlist hrel (hlist hstr (hstr h x) ls) rs) ts)
      (mix h 2) rs
  end.

Definition hvariance (h : int) (v : variance) : int :=
  mix h (match v with VIrrelevant => 0 | VCovariant => 1 | VInvariant => 2 end).

Definition htemplate (h : int) (t : template_universes) : int :=
  hinst (habs (hsort (hlist (hopt hsort) h (template_param_arguments t)) (template_concl t))
           (template_context t)) (template_defaults t).

Definition hmib (h : int) (mib : mutual_inductive_body) : int :=
  let h := hrecord (hlist hone h (mind_packets mib)) (mind_record mib) in
  let h := mix (mix h (match mind_finite mib with Finite => 0 | CoFinite => 1 | BiFinite => 2 end))
             (mind_ntypes mib) in
  let h := mix (mix (hinst h (mind_univ_hyps mib)) (mind_nparams mib)) (mind_nparams_rec mib) in
  let h := huniverses (hrctx h (mind_params_ctxt mib)) (mind_universes mib) in
  let h := hopt htemplate h (mind_template mib) in
  let h := hopt (hlist hvariance) (hopt (hlist hvariance) h (mind_variance mib))
             (mind_sec_variance mib) in
  hflags (hopt hbool h (mind_private mib)) (mind_typing_flags mib).

Definition hretro (h : int) (a : retro_action) : int :=
  match a with
  | Register_ind p i => hind (mix (mix h 0) p) i
  | Register_type p c => hkp (mix (mix h 1) p) c
  end.

Definition hwith (h : int) (w : with_declaration) : int :=
  match w with
  | WithMod l mp => hmp (hlist hstr (mix h 0) l) mp
  | WithDef l (c, u) => hopt habs (hc (hlist hstr (mix h 1) l) c) u
  end.

Fixpoint halg (h : int) (e : module_alg_expr) : int :=
  match e with
  | MEident mp => hmp (mix h 0) mp
  | MEapply e mp => hmp (halg (mix h 1) e) mp
  | MEwith e w => hwith (halg (mix h 2) e) w
  end.

Fixpoint hmexpr (h : int) (e : module_expression) : int :=
  match e with
  | MENoFunctor e => halg (mix h 0) e
  | MEMoreFunctor e => hmexpr (mix h 1) e
  end.

Fixpoint hsfb (h : int) (b : structure_field_body) : int :=
  match b with
  | SFBconst cb => hcb (mix h 0) cb
  | SFBmind mib => hmib (mix h 1) mib
  | SFBrules => mix h 2
  | SFBmodule mb => hmb (mix h 3) mb
  | SFBmodtype mtb => hmtb (mix h 4) mtb
  end
with hsign (h : int) (s : module_signature) : int :=
  match s with
  | NoFunctor s =>
    fold_left (fun h '(l, b) => hsfb (hstr h l) b) s (mix (mix h 0) (len_int s))
  | MoreFunctor u mtb s => hsign (hmtb (huid (mix h 1) u) mtb) s
  end
with himpl (h : int) (i : module_implementation) : int :=
  match i with
  | Abstract => mix h 0
  | Algebraic e => hmexpr (mix h 1) e
  | Struct s => fold_left (fun h '(l, b) => hsfb (hstr h l) b) s (mix (mix h 2) (len_int s))
  | FullStruct => mix h 3
  end
with hmb (h : int) (mb : module_body) : int :=
  match mb with
  | ModBody impl ty alg delta retro =>
    hlist hretro (hresolver (hopt hmexpr (hsign (himpl h impl) ty) alg) delta) retro
  end
with hmtb (h : int) (mtb : module_type_body) : int :=
  match mtb with
  | ModType ty alg delta => hresolver (hopt hmexpr (hsign h ty) alg) delta
  end.

Definition hdigest : int -> vodigest -> int := hstr.

Definition hlibrary (c : compiled_library) : int :=
  let h := hmb (hdp 0 (comp_name c)) (comp_mod c) in
  let h := hcontext_set (hset hqvar h (fst (comp_univs c))) (snd (comp_univs c)) in
  hbool (hlist (fun h '(dp, d) => hdigest (hdp h dp) d) h (comp_deps c)) (comp_rewrite_rules c).
