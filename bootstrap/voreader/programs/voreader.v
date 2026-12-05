(* The .vo reader, as a program: [voreader FILE.vo] prints the segments of the file,
   and for each the number of objects of its marshalled value, a digest of it and the
   segments whose schema it is valid for, to compare with analyze.ml and validate.ml of
   Rocq (see run.sh).

   The C primitives are in voreader_ffi.{h,c}, next to this file. *)

From Stdlib Require Import ZArith List Uint63 PrimString.
From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
From CertiRocq.VoReader Require Import IntMap Cursor Marshal VoFile Schema Schemas Kernel Decode.
From CertiRocq.VoReader Require Translate Library.
From MetaRocq.Utils Require bytestring.
Require asthash.
Import ListNotations.

Axiom read_file : PrimString.string -> list PrimString.string.
Axiom argv : unit -> list PrimString.string.
Axiom print : PrimString.string -> unit.

CertiRocq Register [
  read_file => "voreader_read_file" with tinfo,
  argv => "voreader_argv" with tinfo,
  print => "voreader_print" ]
Include [ Absolute "runtime/voreader_ffi.h" ].

Local Open Scope uint63_scope.
Local Open Scope pstring_scope.

Fixpoint digits_aux (base : int) (fuel : nat) (i : int) (acc : string) : string :=
  match fuel with
  | O => acc
  | S fuel =>
    let d := PrimInt63.mod i base in
    let c := if d <? 10 then 48 + d else 87 + d in
    let acc := cat (make 1 c) acc in
    let i := i / base in
    if i =? 0 then acc else digits_aux base fuel i acc
  end.

Definition dec (i : int) : string := digits_aux 10 20 i "".
Definition hex (i : int) : string := digits_aux 16 16 i "".

Notation "a ++ b" := (cat a b) : pstring_scope.

(* The segments whose schema the value is valid for: validating against the schemas of
   the other segments tests the rejection of invalid values. *)
Fixpoint validity (root : data) (h : heap) (n : int) (l : list (string * int)) : string :=
  match l with
  | [] => ""
  | (name, v) :: l =>
    let rest := validity root h n l in
    match validate (get schema_table) nschemas (get h) n v root with
    | Valid => " " ++ name ++ rest
    | Invalid _ _ => rest
    end
  end.

Definition report_segment (file : cursor) (s : segment) : unit :=
  match read_segment file s with
  | None => print (seg_name s ++ ": cannot be parsed")
  | Some (root, h, n) =>
    print (seg_name s ++ ": " ++ dec n ++ " objects, digest " ++ hex (digest root h n)
           ++ ", valid as" ++ validity root h n segment_schemas)
  end.

Fixpoint report_segments (file : cursor) (l : list segment) : unit :=
  match l with
  | [] => tt
  | s :: l => match report_segment file s with tt => report_segments file l end
  end.

(* A hash of the decoded terms, to compare with that of the kernel's values, as read
   by OCaml (see ref/refterms.ml) *)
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
  | Float z => mix (mix h 18) (of_Z z)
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

(* The hash of each opaque proof (with an option -v) *)
Fixpoint report_opaques (i : int) (t : opaque_table) : unit :=
  match t with
  | [] => tt
  | o :: t =>
    let hh := match o with None => 0 | Some (c, u) => hdelayed (hc 1 c) u end in
    match print (dec i ++ ": " ++ hex hh) with tt => report_opaques (i + 1) t end
  end.

Definition report_terms (verbose : bool) (file : cursor) (segs : list segment) : unit :=
  match find_segment "opaques" segs with
  | None => print "opaques terms: no segment"
  | Some s =>
    match read_segment file s with
    | None => print "opaques terms: cannot be parsed"
    | Some (root, h, n) =>
      match dec_opaque_table h (heap_fuel n) root empty_memo with
      | None => print "opaques terms: cannot be decoded"
      | Some (t, _) =>
        match (if verbose then report_opaques 0 t else tt) with
        | tt => print ("opaques terms: " ++ hex (hopaques t))
        end
      end
    end
  end.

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

(* The hash of each field of the structure of the library (with an option -v) *)
Fixpoint report_fields (s : structure_body) : unit :=
  match s with
  | [] => tt
  | (l, b) :: s => match print (l ++ ": " ++ hex (hsfb 0 b)) with tt => report_fields s end
  end.

Definition report_library (verbose : bool) (file : cursor) (segs : list segment) : unit :=
  match find_segment "library" segs with
  | None => print "library: no segment"
  | Some s =>
    match read_segment file s with
    | None => print "library: cannot be parsed"
    | Some (root, h, n) =>
      match dec_library h (heap_fuel n) root empty_memo with
      | None => print "library: cannot be decoded"
      | Some (c, _) =>
        let fields :=
          match comp_mod c with
          | ModBody _ (NoFunctor s) _ _ _ => if verbose then report_fields s else tt
          | _ => tt
          end in
        match fields with tt => print ("library: " ++ hex (hlibrary c)) end
      end
    end
  end.

(** The translation to MetaRocq: the hash of each declaration of the library (with an
    option -t), to compare with MetaRocq's quotation (see ref/quoteref.sh) *)

Fixpoint ps_of_bs (s : bytestring.String.t) : string :=
  match s with
  | bytestring.String.EmptyString => ""
  | bytestring.String.String b s =>
    make 1 (Uint63.of_Z (Z.of_N (Byte.to_N b))) ++ ps_of_bs s
  end.

Fixpoint print_lines (l : list string) : unit :=
  match l with [] => tt | s :: l => match print s with tt => print_lines l end end.

(* The library and the table of opaque proofs of a .vo file *)
Definition read_library (path : string) : option (compiled_library * opaque_table) :=
  let file := of_chunks (read_file path) in
  match read_vo file with
  | None => None
  | Some (_, segs) =>
    let opaques :=
      match find_segment "opaques" segs with
      | None => Some []
      | Some s =>
        match read_segment file s with
        | None => None
        | Some (root, h, n) => option_map fst (dec_opaque_table h (heap_fuel n) root empty_memo)
        end
      end in
    match find_segment "library" segs, opaques with
    | Some s, Some t =>
      match read_segment file s with
      | None => None
      | Some (root, h, n) =>
        match dec_library h (heap_fuel n) root empty_memo with
        | None => None
        | Some (c, _) => Some (c, t)
        end
      end
    | _, _ => None
    end
  end.

(* The translation of the libraries of the files [paths], each in the environment of
   those before it: the hash of each declaration of the last one *)
Fixpoint report_translation (e : Library.env) (paths : list string) : unit :=
  match paths with
  | [] => tt
  | path :: paths =>
    match read_library path with
    | None => print (path ++ ": cannot be read")
    | Some (c, t) =>
      let e' := Library.add_library c t e in
      match paths with
      | [] =>
        let n := List.length (Library.env_declarations e) in
        let decls := Library.env_declarations e' in
        print_lines (map (fun '(kn, d) => ps_of_bs (asthash.decl_line kn d))
                       (firstn (List.length decls - n) decls))
      | _ => report_translation e' paths
      end
    end
  end.

Definition is_option (o s : string) : bool :=
  match PrimString.compare o s with Datatypes.Eq => true | _ => false end.

(* The logical names of the dependencies of a library *)
Definition logical_name (dp : dirpath) : string :=
  match rev dp with
  | [] => ""
  | x :: dp => fold_left (fun s x => s ++ "." ++ x) dp x
  end.

Definition report_deps (path : string) : unit :=
  match read_library path with
  | None => print (path ++ ": cannot be read")
  | Some (c, _) => print_lines (map (fun '(dp, _) => logical_name dp) (comp_deps c))
  end.

Definition main : unit :=
  match argv tt with
  | _ :: o :: paths =>
    if is_option o "-t" then report_translation Library.empty_env paths else
    if is_option o "-d" then match paths with [path] => report_deps path | _ => tt end else
    let path := o in
    let opts := paths in
    let file := of_chunks (read_file path) in
    match read_vo file with
    | None => print (path ++ ": not a .vo file")
    | Some (version, segs) =>
        let verbose := match opts with [] => false | _ => true end in
        match print ("version " ++ dec version) with
        | tt =>
          match report_segments file segs with
          | tt => match report_terms verbose file segs with tt => report_library verbose file segs end
          end
        end
    end
  | _ => print "usage: voreader FILE.vo [-v] | voreader -t FILE.vo ... | voreader -d FILE.vo"
  end.
