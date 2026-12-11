(** * The kernel's values in .vo files

    Gallina types for the values of Rocq's kernel (9.1) that .vo files contain, and
    their representation as OCaml values ([enc_*], see OValue.v), as in the sources of
    the kernel and checker/values.ml. Only what the checking of a library needs is
    kept: the other fields (caches of hashes, printing information, ...) are
    represented by [VAny].

    The names of the types and constructors are those of the kernel. *)

From Stdlib Require Import ZArith List Uint63 PrimString.
From CertiRocq.VoReader Require Import OValue.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** OCaml's sets and maps (balanced trees, whose heights are not kept) *)

Inductive oset (A : Type) : Type :=
| SEmpty
| SNode (l : oset A) (v : A) (r : oset A).
Arguments SEmpty {A}. Arguments SNode {A}.

Inductive omap (K V : Type) : Type :=
| MEmpty
| MNode (l : omap K V) (k : K) (v : V) (r : omap K V).
Arguments MEmpty {K V}. Arguments MNode {K V}.

Fixpoint enc_set {A} (f : A -> oval) (s : oset A) : oval :=
  match s with
  | SEmpty => VInt 0
  | SNode l v r => VBlock 0 [enc_set f l; f v; enc_set f r; VAny]
  end.

Fixpoint enc_map {K V} (f : K -> oval) (g : V -> oval) (m : omap K V) : oval :=
  match m with
  | MEmpty => VInt 0
  | MNode l k v r => VBlock 0 [enc_map f g l; f k; g v; enc_map f g r; VAny]
  end.

(** ** Names (kernel/names.ml) *)

Definition id := string.
Definition enc_id : id -> oval := enc_string.

(** The identifiers of a directory path, innermost first *)
Definition dirpath := list id.
Definition enc_dirpath : dirpath -> oval := enc_list enc_id.

Inductive name := Anonymous | Name (x : id).

Definition enc_name (n : name) : oval :=
  match n with Anonymous => VInt 0 | Name x => VBlock 0 [enc_id x] end.

(** The bound module identifiers (MBId.t) *)
Record uid := { uid_int : int; uid_id : id; uid_dp : dirpath }.

Definition enc_uid (u : uid) : oval :=
  VBlock 0 [enc_int (uid_int u); enc_id (uid_id u); enc_dirpath (uid_dp u)].

Inductive modpath :=
| MPfile (dp : dirpath)
| MPbound (u : uid)
| MPdot (mp : modpath) (l : id).

Fixpoint enc_modpath (mp : modpath) : oval :=
  match mp with
  | MPfile dp => VBlock 0 [enc_dirpath dp]
  | MPbound u => VBlock 1 [enc_uid u]
  | MPdot mp l => VBlock 2 [enc_modpath mp; enc_id l]
  end.

(** The hash cached in kernel names is not kept. *)
Record kername := { kn_modpath : modpath; kn_label : id }.

Definition enc_kername (kn : kername) : oval :=
  VBlock 0 [enc_modpath (kn_modpath kn); enc_id (kn_label kn); VAny].

(** The names of constants and of mutual inductive types: a user name and a canonical
    name, which are the same in [KSame]. *)
Inductive kerpair :=
| KSame (kn : kername)
| KDual (user canonical : kername).

Definition enc_kerpair (c : kerpair) : oval :=
  match c with
  | KSame kn => VBlock 0 [enc_kername kn]
  | KDual u c => VBlock 1 [enc_kername u; enc_kername c]
  end.

Definition constant := kerpair.
Definition mutind := kerpair.
Definition inductive : Type := mutind * int.
Definition constructor : Type := inductive * int.

Definition enc_inductive : inductive -> oval := enc_pair enc_kerpair enc_int.
Definition enc_constructor : constructor -> oval := enc_pair enc_inductive enc_int.

(** ** Universes and sorts (kernel/univ.ml, kernel/sorts.ml) *)

(** The hash cached in levels is not kept. *)
Inductive level :=
| LSet
| LGlobal (library : dirpath) (process : string) (uid : int)
| LVar (n : int).

Definition enc_level (l : level) : oval :=
  VBlock 0 [VAny;
    match l with
    | LSet => VInt 0
    | LGlobal dp s n => VBlock 0 [VBlock 0 [enc_dirpath dp; enc_string s; enc_int n]]
    | LVar n => VBlock 1 [enc_int n]
    end].

(** The maximum of the levels plus the integers *)
Definition universe := list (level * int).
Definition enc_universe : universe -> oval := enc_list (enc_pair enc_level enc_int).

Inductive qvar :=
| QVar (n : int)
| QUnif (s : string) (n : int)
| QGlobal (dp : dirpath) (x : id).

Definition enc_qvar (q : qvar) : oval :=
  match q with
  | QVar n => VBlock 0 [enc_int n]
  | QUnif s n => VBlock 1 [enc_string s; enc_int n]
  | QGlobal dp x => VBlock 2 [enc_pair enc_dirpath enc_id (dp, x)]
  end.

Inductive constant_quality := QProp | QSProp | QType.

Definition enc_constant_quality (q : constant_quality) : oval :=
  VInt (match q with QProp => 0 | QSProp => 1 | QType => 2 end).

Inductive quality :=
| QVarQ (q : qvar)
| QConstant (q : constant_quality).

Definition enc_quality (q : quality) : oval :=
  match q with
  | QVarQ q => VBlock 0 [enc_qvar q]
  | QConstant q => VBlock 1 [enc_constant_quality q]
  end.

Definition instance : Type := list quality * list level.
Definition enc_instance : instance -> oval :=
  enc_pair (enc_array enc_quality) (enc_array enc_level).

Inductive constraint_type := Lt | Le | Eq.

Definition enc_constraint_type (c : constraint_type) : oval :=
  VInt (match c with Lt => 0 | Le => 1 | Eq => 2 end).

Definition univ_constraint : Type := level * constraint_type * level.

Definition enc_univ_constraint (c : univ_constraint) : oval :=
  let '(l, k, r) := c in VBlock 0 [enc_level l; enc_constraint_type k; enc_level r].

Definition constraints := oset univ_constraint.
Definition enc_constraints : constraints -> oval := enc_set enc_univ_constraint.

(** The names of the quality and universe variables, and the constraints *)
Definition abstract_context : Type := (list name * list name) * constraints.

Definition enc_abstract_context (c : abstract_context) : oval :=
  VBlock 0 [enc_pair (enc_array enc_name) (enc_array enc_name) (fst c);
            enc_constraints (snd c)].

(** Sets of levels are hash sets: maps from hashes to sets. *)
Definition context_set : Type := omap int (oset level) * constraints.

Definition enc_context_set (c : context_set) : oval :=
  VBlock 0 [enc_map enc_int (enc_set enc_level) (fst c); enc_constraints (snd c)].

Inductive sort :=
| SrtSProp | SrtProp | SrtSet
| SrtType (u : universe)
| SrtQSort (q : qvar) (u : universe).

Definition enc_sort (s : sort) : oval :=
  match s with
  | SrtSProp => VInt 0
  | SrtProp => VInt 1
  | SrtSet => VInt 2
  | SrtType u => VBlock 0 [enc_universe u]
  | SrtQSort q u => VBlock 1 [enc_qvar q; enc_universe u]
  end.

Inductive relevance := Relevant | Irrelevant | RelevanceVar (q : qvar).

Definition enc_relevance (r : relevance) : oval :=
  match r with
  | Relevant => VInt 0
  | Irrelevant => VInt 1
  | RelevanceVar q => VBlock 0 [enc_qvar q]
  end.

Definition binder_annot (A : Type) : Type := A * relevance.

Definition enc_binder_annot {A} (f : A -> oval) : binder_annot A -> oval :=
  enc_pair f enc_relevance.

(** ** Terms (kernel/constr.ml) *)

Inductive cast_kind := VMcast | NATIVEcast | DEFAULTcast.

Definition enc_cast_kind (k : cast_kind) : oval :=
  VInt (match k with VMcast => 0 | NATIVEcast => 1 | DEFAULTcast => 2 end).

(** The printing information is not kept. *)
Record case_info := {
  ci_ind : inductive;
  ci_npar : int;
  ci_cstr_ndecls : list int;
  ci_cstr_nargs : list int }.

Definition enc_case_info (ci : case_info) : oval :=
  VBlock 0 [enc_inductive (ci_ind ci); enc_int (ci_npar ci);
            enc_array enc_int (ci_cstr_ndecls ci); enc_array enc_int (ci_cstr_nargs ci);
            VAny].

Record projection_repr := {
  proj_ind : inductive;
  proj_npars : int;
  proj_arg : int;
  proj_name : constant }.

Definition enc_projection_repr (p : projection_repr) : oval :=
  VBlock 0 [enc_inductive (proj_ind p); enc_int (proj_npars p); enc_int (proj_arg p);
            enc_kerpair (proj_name p)].

(** A projection, and whether it is unfolded *)
Definition projection : Type := projection_repr * bool.
Definition enc_projection : projection -> oval := enc_pair enc_projection_repr enc_bool.

Inductive constr :=
| Rel (n : int)
| Var (x : id)
| Sort (s : sort)
| Cast (c : constr) (k : cast_kind) (t : constr)
| Prod (na : binder_annot name) (t u : constr)
| Lambda (na : binder_annot name) (t c : constr)
| LetIn (na : binder_annot name) (b t c : constr)
| App (f : constr) (args : list constr)
| Const (c : constant) (u : instance)
| Ind (i : inductive) (u : instance)
| Construct (c : constructor) (u : instance)
| Case (ci : case_info) (u : instance) (params : list constr)
    (ret : list (binder_annot name) * constr) (ret_relevance : relevance)
    (invert : option (list constr)) (c : constr)
    (branches : list (list (binder_annot name) * constr))
| Fix (rec_args : list int) (i : int) (names : list (binder_annot name))
    (types bodies : list constr)
| CoFix (i : int) (names : list (binder_annot name)) (types bodies : list constr)
| Proj (p : projection) (r : relevance) (c : constr)
| Int (i : int)
| Float (bits : Marshal.word64)
| String (s : string)
| Array (u : instance) (elems : list constr) (default ty : constr).

Definition enc_annots : list (binder_annot name) -> oval :=
  enc_array (enc_binder_annot enc_name).

Fixpoint enc_constr (c : constr) : oval :=
  let encs := enc_array enc_constr in
  match c with
  | Rel n => VBlock 0 [enc_int n]
  | Var x => VBlock 1 [enc_id x]
  | Sort s => VBlock 4 [enc_sort s]
  | Cast c k t => VBlock 5 [enc_constr c; enc_cast_kind k; enc_constr t]
  | Prod na t u => VBlock 6 [enc_binder_annot enc_name na; enc_constr t; enc_constr u]
  | Lambda na t c => VBlock 7 [enc_binder_annot enc_name na; enc_constr t; enc_constr c]
  | LetIn na b t c =>
    VBlock 8 [enc_binder_annot enc_name na; enc_constr b; enc_constr t; enc_constr c]
  | App f args => VBlock 9 [enc_constr f; encs args]
  | Const c u => VBlock 10 [VBlock 0 [enc_kerpair c; enc_instance u]]
  | Ind i u => VBlock 11 [VBlock 0 [enc_inductive i; enc_instance u]]
  | Construct c u => VBlock 12 [VBlock 0 [enc_constructor c; enc_instance u]]
  | Case ci u params (nas, p) r iv c brs =>
    VBlock 13 [enc_case_info ci; enc_instance u; encs params;
               VBlock 0 [VBlock 0 [enc_annots nas; enc_constr p]; enc_relevance r];
               enc_option encs iv;
               enc_constr c;
               enc_array (fun br => VBlock 0 [enc_annots (fst br); enc_constr (snd br)]) brs]
  | Fix ra i nas tys bds =>
    VBlock 14 [VBlock 0 [VBlock 0 [enc_array enc_int ra; enc_int i];
                         VBlock 0 [enc_annots nas; encs tys; encs bds]]]
  | CoFix i nas tys bds =>
    VBlock 15 [VBlock 0 [enc_int i; VBlock 0 [enc_annots nas; encs tys; encs bds]]]
  | Proj p r c => VBlock 16 [enc_projection p; enc_relevance r; enc_constr c]
  | Int i => VBlock 17 [enc_int i]
  | Float bits => VBlock 18 [VDouble bits]
  | String s => VBlock 19 [enc_string s]
  | Array u elems def ty => VBlock 20 [enc_instance u; encs elems; enc_constr def; enc_constr ty]
  end.

(** ** Contexts *)

Inductive rel_declaration :=
| LocalAssum (na : binder_annot name) (t : constr)
| LocalDef (na : binder_annot name) (b t : constr).

Definition enc_rel_declaration (d : rel_declaration) : oval :=
  match d with
  | LocalAssum na t => VBlock 0 [enc_binder_annot enc_name na; enc_constr t]
  | LocalDef na b t => VBlock 1 [enc_binder_annot enc_name na; enc_constr b; enc_constr t]
  end.

(** Innermost declaration first *)
Definition rel_context := list rel_declaration.
Definition enc_rel_context : rel_context -> oval := enc_list enc_rel_declaration.

(** ** Opaque proofs (kernel/opaqueproof.ml) *)

Inductive delayed_universes :=
| PrivateMonomorphic
| PrivatePolymorphic (c : context_set).

Definition enc_delayed_universes (u : delayed_universes) : oval :=
  match u with
  | PrivateMonomorphic => VBlock 0 [enc_unit]
  | PrivatePolymorphic c => VBlock 1 [enc_context_set c]
  end.

(** The table of the opaque proofs of a library, which their constants refer to by
    their index *)
Definition opaque_table := list (option (constr * delayed_universes)).

Definition enc_opaque_table : opaque_table -> oval :=
  enc_array (enc_option (enc_pair enc_constr enc_delayed_universes)).

(** ** Named contexts *)

Inductive named_declaration :=
| NLocalAssum (na : binder_annot id) (t : constr)
| NLocalDef (na : binder_annot id) (b t : constr).

Definition enc_named_declaration (d : named_declaration) : oval :=
  match d with
  | NLocalAssum na t => VBlock 0 [enc_binder_annot enc_id na; enc_constr t]
  | NLocalDef na b t => VBlock 1 [enc_binder_annot enc_id na; enc_constr b; enc_constr t]
  end.

Definition named_context := list named_declaration.
Definition enc_named_context : named_context -> oval := enc_list enc_named_declaration.

(** ** Substitutions (kernel/mod_subst.ml) *)

(** A body and its universes *)
Definition univ_abstracted (A : Type) : Type := A * abstract_context.

Definition enc_univ_abstracted {A} (f : A -> oval) (x : univ_abstracted A) : oval :=
  VBlock 0 [f (fst x); enc_abstract_context (snd x)].

Inductive delta_hint :=
| Inline (level : int) (body : option (univ_abstracted constr))
| Equiv (kn : kername).

Definition enc_delta_hint (h : delta_hint) : oval :=
  match h with
  | Inline l b => VBlock 0 [enc_int l; enc_option (enc_univ_abstracted enc_constr) b]
  | Equiv kn => VBlock 1 [enc_kername kn]
  end.

(** Hash maps are maps from hashes to maps. *)
Definition hmap (K V : Type) : Type := omap int (omap K V).

Definition enc_hmap {K V} (f : K -> oval) (g : V -> oval) : hmap K V -> oval :=
  enc_map enc_int (enc_map f g).

Record delta_resolver := {
  dr_root : modpath;
  dr_mps : omap modpath modpath;
  dr_kns : hmap kername delta_hint }.

Definition enc_delta_resolver (r : delta_resolver) : oval :=
  VBlock 0 [enc_modpath (dr_root r); enc_map enc_modpath enc_modpath (dr_mps r);
            enc_hmap enc_kername enc_delta_hint (dr_kns r)].

Definition substitution := omap modpath delta_resolver.
Definition enc_substitution : substitution -> oval := enc_map enc_modpath enc_delta_resolver.

(** ** Discharge (kernel/cooking.ml) *)

Definition abstr_inst_info : Type := list id * instance.

Definition enc_abstr_inst_info (a : abstr_inst_info) : oval :=
  VBlock 0 [enc_list enc_id (fst a); enc_instance (snd a)].

(** For the constants and the inductive types *)
Definition expand_info : Type :=
  hmap constant abstr_inst_info * hmap mutind abstr_inst_info.

Definition enc_expand_info (e : expand_info) : oval :=
  VBlock 0 [enc_hmap enc_kerpair enc_abstr_inst_info (fst e);
            enc_hmap enc_kerpair enc_abstr_inst_info (snd e)].

Record abstr_info := {
  abstr_ctx : named_context;
  abstr_auctx : abstract_context;
  abstr_ausubst : instance }.

Definition enc_abstr_info (a : abstr_info) : oval :=
  VBlock 0 [enc_named_context (abstr_ctx a); enc_abstract_context (abstr_auctx a);
            enc_instance (abstr_ausubst a)].

Definition cooking_info : Type := expand_info * abstr_info.

Definition enc_cooking_info (c : cooking_info) : oval :=
  VBlock 0 [enc_expand_info (fst c); enc_abstr_info (snd c)].

(** ** Declarations (kernel/declarations.ml) *)

(** An opaque proof: its index in the table of the library [op_library], and how
    the proof there is to be discharged and substituted *)
Record opaque := {
  op_substs : list substitution;
  op_discharge : list cooking_info;
  op_library : dirpath;
  op_index : int }.

Definition enc_opaque (o : opaque) : oval :=
  VBlock 0 [enc_list enc_substitution (op_substs o); enc_list enc_cooking_info (op_discharge o);
            enc_dirpath (op_library o); enc_int (op_index o)].

(** The primitives ([Primitive]) are numbered as the constructors of CPrimitives.t. *)
Inductive constant_def :=
| Undef (inline : option int)
| Def (c : constr)
| OpaqueDef (o : opaque)
| Primitive (p : int)
| Symbol (unfold_fix : bool).

Definition enc_constant_def (d : constant_def) : oval :=
  match d with
  | Undef i => VBlock 0 [enc_option enc_int i]
  | Def c => VBlock 1 [enc_constr c]
  | OpaqueDef o => VBlock 2 [enc_opaque o]
  | Primitive p => VBlock 3 [enc_int p]
  | Symbol b => VBlock 4 [enc_bool b]
  end.

Inductive universes := Monomorphic | Polymorphic (ctx : abstract_context).

Definition enc_universes (u : universes) : oval :=
  match u with Monomorphic => VInt 0 | Polymorphic c => VBlock 0 [enc_abstract_context c] end.

(** The oracle of conversion is not kept. *)
Record typing_flags := {
  check_guarded : bool;
  check_positive : bool;
  check_universes : bool;
  share_reduction : bool;
  enable_VM : bool;
  enable_native_compiler : bool;
  indices_matter : bool;
  impredicative_set : bool;
  sprop_allowed : bool;
  allow_uip : bool }.

Definition enc_typing_flags (f : typing_flags) : oval :=
  VBlock 0 [enc_bool (check_guarded f); enc_bool (check_positive f);
            enc_bool (check_universes f); VAny; enc_bool (share_reduction f);
            enc_bool (enable_VM f); enc_bool (enable_native_compiler f);
            enc_bool (indices_matter f); enc_bool (impredicative_set f);
            enc_bool (sprop_allowed f); enc_bool (allow_uip f)].

(** The section hypotheses of the declarations of libraries are empty; their bytecode
    is not kept. *)
Record constant_body := {
  const_univ_hyps : instance;
  const_body : constant_def;
  const_type : constr;
  const_relevance : relevance;
  const_universes : universes;
  const_inline_code : bool;
  const_typing_flags : typing_flags }.

Definition enc_constant_body (cb : constant_body) : oval :=
  VBlock 0 [VInt 0; enc_instance (const_univ_hyps cb); enc_constant_def (const_body cb);
            enc_constr (const_type cb); enc_relevance (const_relevance cb); VAny;
            enc_universes (const_universes cb); enc_bool (const_inline_code cb);
            enc_typing_flags (const_typing_flags cb)].

Inductive squash_info := AlwaysSquashed | SometimesSquashed (qs : oset quality).

Definition enc_squash_info (s : squash_info) : oval :=
  match s with
  | AlwaysSquashed => VInt 0
  | SometimesSquashed qs => VBlock 0 [enc_set enc_quality qs]
  end.

(** The recursive arguments and the relocation table of the VM are not kept. *)
Record one_inductive_body := {
  mind_typename : id;
  mind_arity_ctxt : rel_context;
  mind_sort : sort;
  mind_user_arity : constr;
  mind_consnames : list id;
  mind_user_lc : list constr;
  mind_nrealargs : int;
  mind_nrealdecls : int;
  mind_squashed : option squash_info;
  mind_nf_lc : list (rel_context * constr);
  mind_consnrealargs : list int;
  mind_consnrealdecls : list int;
  mind_relevance : relevance;
  mind_nb_constant : int;
  mind_nb_args : int }.

Definition enc_one_inductive_body (o : one_inductive_body) : oval :=
  VBlock 0 [enc_id (mind_typename o); enc_rel_context (mind_arity_ctxt o);
            enc_sort (mind_sort o); enc_constr (mind_user_arity o);
            enc_array enc_id (mind_consnames o); enc_array enc_constr (mind_user_lc o);
            enc_int (mind_nrealargs o); enc_int (mind_nrealdecls o);
            enc_option enc_squash_info (mind_squashed o);
            enc_array (enc_pair enc_rel_context enc_constr) (mind_nf_lc o);
            enc_array enc_int (mind_consnrealargs o); enc_array enc_int (mind_consnrealdecls o);
            VAny; enc_relevance (mind_relevance o); enc_int (mind_nb_constant o);
            enc_int (mind_nb_args o); VAny].

(** For each type of a primitive record: the name of its binder, and the names, the
    relevances and the types of its projections *)
Definition prim_record_info : Type := id * list id * list relevance * list constr.

Definition enc_prim_record_info (r : prim_record_info) : oval :=
  let '(x, ls, rs, ts) := r in
  VBlock 0 [enc_id x; enc_array enc_id ls; enc_array enc_relevance rs; enc_array enc_constr ts].

Inductive record_info := NotRecord | FakeRecord | PrimRecord (rs : list prim_record_info).

Definition enc_record_info (r : record_info) : oval :=
  match r with
  | NotRecord => VInt 0
  | FakeRecord => VInt 1
  | PrimRecord rs => VBlock 0 [enc_array enc_prim_record_info rs]
  end.

Inductive recursivity_kind := Finite | CoFinite | BiFinite.

Definition enc_recursivity_kind (k : recursivity_kind) : oval :=
  VInt (match k with Finite => 0 | CoFinite => 1 | BiFinite => 2 end).

(** The variances of universes (UVars.Variance.t) *)
Inductive variance := VIrrelevant | VCovariant | VInvariant.

Definition enc_variance (v : variance) : oval :=
  VInt (match v with VIrrelevant => 0 | VCovariant => 1 | VInvariant => 2 end).

Record template_universes := {
  template_param_arguments : list (option sort);
  template_concl : sort;
  template_context : abstract_context;
  template_defaults : instance }.

Definition enc_template_universes (t : template_universes) : oval :=
  VBlock 0 [enc_list (enc_option enc_sort) (template_param_arguments t);
            enc_sort (template_concl t); enc_abstract_context (template_context t);
            enc_instance (template_defaults t)].

Record mutual_inductive_body := {
  mind_packets : list one_inductive_body;
  mind_record : record_info;
  mind_finite : recursivity_kind;
  mind_ntypes : int;
  mind_univ_hyps : instance;
  mind_nparams : int;
  mind_nparams_rec : int;
  mind_params_ctxt : rel_context;
  mind_universes : universes;
  mind_template : option template_universes;
  mind_variance : option (list variance);
  mind_sec_variance : option (list variance);
  mind_private : option bool;
  mind_typing_flags : typing_flags }.

Definition enc_mutual_inductive_body (mib : mutual_inductive_body) : oval :=
  VBlock 0 [enc_array enc_one_inductive_body (mind_packets mib);
            enc_record_info (mind_record mib); enc_recursivity_kind (mind_finite mib);
            enc_int (mind_ntypes mib); VInt 0; enc_instance (mind_univ_hyps mib);
            enc_int (mind_nparams mib); enc_int (mind_nparams_rec mib);
            enc_rel_context (mind_params_ctxt mib); enc_universes (mind_universes mib);
            enc_option enc_template_universes (mind_template mib);
            enc_option (enc_array enc_variance) (mind_variance mib);
            enc_option (enc_array enc_variance) (mind_sec_variance mib);
            enc_option enc_bool (mind_private mib);
            enc_typing_flags (mind_typing_flags mib)].

(** ** Modules (kernel/declarations.ml, kernel/mod_declarations.ml) *)

(** The primitive types and inductive types registered by a module, numbered as the
    constructors of CPrimitives.prim_ind and prim_type *)
Inductive retro_action :=
| Register_ind (p : int) (i : inductive)
| Register_type (p : int) (c : constant).

Definition enc_retro_action (a : retro_action) : oval :=
  match a with
  | Register_ind p i => VBlock 0 [enc_int p; enc_inductive i]
  | Register_type p c => VBlock 1 [enc_int p; enc_kerpair c]
  end.

Inductive with_declaration :=
| WithMod (l : list id) (mp : modpath)
| WithDef (l : list id) (c : constr * option abstract_context).

Definition enc_with_declaration (w : with_declaration) : oval :=
  match w with
  | WithMod l mp => VBlock 0 [enc_list enc_id l; enc_modpath mp]
  | WithDef l c =>
    VBlock 1 [enc_list enc_id l; enc_pair enc_constr (enc_option enc_abstract_context) c]
  end.

Inductive module_alg_expr :=
| MEident (mp : modpath)
| MEapply (e : module_alg_expr) (mp : modpath)
| MEwith (e : module_alg_expr) (w : with_declaration).

Fixpoint enc_module_alg_expr (e : module_alg_expr) : oval :=
  match e with
  | MEident mp => VBlock 0 [enc_modpath mp]
  | MEapply e mp => VBlock 1 [enc_module_alg_expr e; enc_modpath mp]
  | MEwith e w => VBlock 2 [enc_module_alg_expr e; enc_with_declaration w]
  end.

Inductive module_expression :=
| MENoFunctor (e : module_alg_expr)
| MEMoreFunctor (e : module_expression).

Fixpoint enc_module_expression (e : module_expression) : oval :=
  match e with
  | MENoFunctor e => VBlock 0 [enc_module_alg_expr e]
  | MEMoreFunctor e => VBlock 1 [enc_module_expression e]
  end.

(** The bodies of rewrite rules ([SFBrules]) are not kept. A structure is a list of
    labelled fields. *)
Inductive structure_field_body :=
| SFBconst (cb : constant_body)
| SFBmind (mib : mutual_inductive_body)
| SFBrules
| SFBmodule (mb : module_body)
| SFBmodtype (mtb : module_type_body)
with module_signature :=
| NoFunctor (s : list (id * structure_field_body))
| MoreFunctor (u : uid) (mtb : module_type_body) (s : module_signature)
with module_implementation :=
| Abstract
| Algebraic (e : module_expression)
| Struct (s : list (id * structure_field_body))
| FullStruct
with module_body :=
| ModBody (impl : module_implementation) (ty : module_signature)
    (alg : option module_expression) (delta : delta_resolver) (retro : list retro_action)
with module_type_body :=
| ModType (ty : module_signature) (alg : option module_expression) (delta : delta_resolver).

Definition structure_body : Type := list (id * structure_field_body).

Fixpoint enc_structure_field_body (b : structure_field_body) : oval :=
  match b with
  | SFBconst cb => VBlock 0 [enc_constant_body cb]
  | SFBmind mib => VBlock 1 [enc_mutual_inductive_body mib]
  | SFBrules => VBlock 2 [VAny]
  | SFBmodule mb => VBlock 3 [enc_module_body mb]
  | SFBmodtype mtb => VBlock 4 [enc_module_type_body mtb]
  end
with enc_module_signature (s : module_signature) : oval :=
  match s with
  | NoFunctor s =>
    VBlock 0 [enc_list (enc_pair enc_id enc_structure_field_body) s]
  | MoreFunctor u mtb s =>
    VBlock 1 [enc_uid u; enc_module_type_body mtb; enc_module_signature s]
  end
with enc_module_implementation (i : module_implementation) : oval :=
  match i with
  | Abstract => VInt 0
  | Algebraic e => VBlock 0 [enc_module_expression e]
  | Struct s =>
    VBlock 1 [enc_list (enc_pair enc_id enc_structure_field_body) s]
  | FullStruct => VInt 1
  end
with enc_module_body (mb : module_body) : oval :=
  match mb with
  | ModBody impl ty alg delta retro =>
    VBlock 0 [VBlock 0 [enc_module_implementation impl]; enc_module_signature ty;
              enc_option enc_module_expression alg; enc_delta_resolver delta;
              VBlock 0 [enc_list enc_retro_action retro]]
  end
with enc_module_type_body (mtb : module_type_body) : oval :=
  match mtb with
  | ModType ty alg delta =>
    VBlock 0 [VInt 0; enc_module_signature ty; enc_option enc_module_expression alg;
              enc_delta_resolver delta; VInt 0]
  end.

Definition enc_structure_body : structure_body -> oval :=
  enc_list (enc_pair enc_id enc_structure_field_body).

(** ** Libraries (kernel/safe_typing.ml, vernac/library.ml) *)

(** The digests of the dependencies (Safe_typing.vodigest: [Dvo_or_vi d]; values.ml
    lists a second constructor, which the kernel no longer has) *)
Definition vodigest := string.
Definition enc_vodigest (d : vodigest) : oval := VBlock 0 [enc_string d].

Definition deps := list (dirpath * vodigest).
Definition enc_deps : deps -> oval := enc_array (enc_pair enc_dirpath enc_vodigest).

Record compiled_library := {
  comp_name : dirpath;
  comp_mod : module_body;
  comp_univs : oset qvar * context_set;
  comp_deps : deps;
  comp_rewrite_rules : bool }.

Definition enc_compiled_library (c : compiled_library) : oval :=
  VBlock 0 [enc_dirpath (comp_name c); enc_module_body (comp_mod c);
            enc_pair (enc_set enc_qvar) enc_context_set (comp_univs c);
            enc_deps (comp_deps c); VBlock 0 [enc_bool (comp_rewrite_rules c)]].

(** The "library" segment: the objects of the library are not kept. *)
Definition enc_library (c : compiled_library) : oval :=
  VBlock 0 [enc_compiled_library c; VAny; VAny].
