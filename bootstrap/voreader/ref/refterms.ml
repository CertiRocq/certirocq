(* The hash of the terms of the opaque proofs of a .vo file, as computed by voreader.v
   on its decoded terms, but on the values of the kernel of Rocq read by OCaml: it is
   built against the kernel of the version of Rocq whose .vo files are read. *)
open Names

let mix h x = h * 31 + x

let hstr h s =
  let h = ref (mix h (String.length s)) in
  String.iter (fun c -> h := mix !h (Char.code c)) s; !h

let hlist f h l = List.fold_left f (mix h (List.length l)) l
let harray f h a = Array.fold_left f (mix h (Array.length a)) a

let hid h x = hstr h (Id.to_string x)
let hdp h dp = hlist hid h (DirPath.repr dp)

let hname h = function Name.Anonymous -> mix h 0 | Name.Name x -> hid (mix h 1) x

let huid h u = let (i, x, dp) = MBId.repr u in hdp (hid (mix h i) x) dp

let rec hmp h = function
  | ModPath.MPfile dp -> hdp (mix h 0) dp
  | ModPath.MPbound u -> huid (mix h 1) u
  | ModPath.MPdot (mp, l) -> hid (hmp (mix h 2) mp) (Label.to_id l)

let hkn h kn = let (mp, l) = KerName.repr kn in hid (hmp h mp) (Label.to_id l)

(* Same or Dual, as represented *)
let hkp user canonical h c =
  if Obj.tag (Obj.repr c) = 0 then hkn (mix h 0) (user c)
  else hkn (hkn (mix h 1) (user c)) (canonical c)

let hcst = hkp Constant.user Constant.canonical
let hmind = hkp MutInd.user MutInd.canonical
let hind h (mi, i) = mix (hmind h mi) i
let hconstructor h (ind, j) = mix (hind h ind) j

let hlevel h l =
  let open Univ in
  if Level.is_set l then mix h 0
  else match Level.var_index l with
    | Some n -> mix (mix h 2) n
    | None ->
      match Level.name l with
      | Some g -> let (dp, s, n) = UGlobal.repr g in mix (hstr (hdp (mix h 1) dp) s) n
      | None -> assert false

let huniv h u = hlist (fun h (l, k) -> mix (hlevel h l) k) h (Univ.Universe.repr u)

let hqvar h q =
  let open Sorts in
  match QVar.repr q with
  | QVar.Var n -> mix (mix h 0) n
  | QVar.Unif (s, n) -> mix (hstr (mix h 1) s) n
  | QVar.Global g -> let (dp, x) = QGlobal.repr g in hid (hdp (mix h 2) dp) x

let hquality h q =
  let open Sorts.Quality in
  match q with
  | QVar q -> hqvar (mix h 0) q
  | QConstant c -> mix (mix h 1) (match c with QProp -> 0 | QSProp -> 1 | QType -> 2)

let hinst h u =
  let (qs, ls) = UVars.Instance.to_array u in
  harray hlevel (harray hquality h qs) ls

let hsort h s =
  let open Sorts in
  match s with
  | SProp -> mix h 0
  | Prop -> mix h 1
  | Set -> mix h 2
  | Type u -> huniv (mix h 3) u
  | QSort (q, u) -> huniv (hqvar (mix h 4) q) u

let hrel h = function
  | Sorts.Relevant -> mix h 0
  | Sorts.Irrelevant -> mix h 1
  | Sorts.RelevanceVar q -> hqvar (mix h 2) q

let hannot h (a : (Name.t, Sorts.relevance) Context.pbinder_annot) =
  hrel (hname h a.Context.binder_name) a.Context.binder_relevance

let hck h k = mix h (match k with Constr.VMcast -> 0 | Constr.NATIVEcast -> 1 | Constr.DEFAULTcast -> 2)

let hints = harray mix

let rec hc h c =
  let open Constr in
  match kind c with
  | Rel n -> mix (mix h 0) n
  | Var x -> hid (mix h 1) x
  | Meta _ | Evar _ -> assert false
  | Sort s -> hsort (mix h 4) s
  | Cast (c, k, t) -> hc (hck (hc (mix h 5) c) k) t
  | Prod (na, t, u) -> hc (hc (hannot (mix h 6) na) t) u
  | Lambda (na, t, u) -> hc (hc (hannot (mix h 7) na) t) u
  | LetIn (na, b, t, u) -> hc (hc (hc (hannot (mix h 8) na) b) t) u
  | App (f, args) -> harray hc (hc (mix h 9) f) args
  | Const (c, u) -> hinst (hcst (mix h 10) c) u
  | Ind (i, u) -> hinst (hind (mix h 11) i) u
  | Construct (c, u) -> hinst (hconstructor (mix h 12) c) u
  | Case (ci, u, pms, ((nas, p), r), iv, c, brs) ->
    let h = mix h 13 in
    let h = hints (hints (mix (hind h ci.ci_ind) ci.ci_npar) ci.ci_cstr_ndecls) ci.ci_cstr_nargs in
    let h = hinst h u in
    let h = harray hc h pms in
    let h = hrel (hc (harray hannot h nas) p) r in
    let h = match iv with NoInvert -> mix h 0 | CaseInvert { indices } -> harray hc (mix h 1) indices in
    let h = hc h c in
    harray (fun h (nas, b) -> hc (harray hannot h nas) b) h brs
  | Fix ((ra, i), (nas, tys, bds)) ->
    let h = harray hannot (mix (hints (mix h 14) ra) i) nas in
    harray hc (harray hc h tys) bds
  | CoFix (i, (nas, tys, bds)) ->
    let h = harray hannot (mix (mix h 15) i) nas in
    harray hc (harray hc h tys) bds
  | Proj (p, r, c) ->
    let pr = Projection.repr p in
    let h = hcst (mix (mix (hind (mix h 16) (Projection.Repr.inductive pr))
                          (Projection.Repr.npars pr)) (Projection.Repr.arg pr))
        (Projection.Repr.constant pr) in
    hc (hrel (mix h (if Projection.unfolded p then 1 else 0)) r) c
  | Int i -> mix (mix h 17) (Obj.magic i : int)
  (* the bits as stored: Float64.to_float would replace NaNs by OCaml's nan *)
  | Float f -> mix (mix h 18) (Int64.to_int (Int64.bits_of_float (Obj.magic f : float)))
  | String s -> hstr (mix h 19) (Pstring.to_string s)
  | Array (u, es, d, t) -> hc (hc (harray hc (hinst (mix h 20) u) es) d) t

let hcstr h (l, k, r) =
  hlevel (mix (hlevel h l) (match k with Univ.Lt -> 0 | Univ.Le -> 1 | Univ.Eq -> 2)) r

let hcontext_set h (ls, cs) =
  Univ.Constraints.fold (fun c h -> hcstr h c) cs
    (Univ.Level.Set.fold (fun l h -> hlevel h l) ls h)

let hdelayed h = function
  | Opaqueproof.PrivateMonomorphic () -> mix h 0
  | Opaqueproof.PrivatePolymorphic c -> hcontext_set (mix h 1) c

let hopaques (t : Opaqueproof.opaque_proofterm option array) =
  harray (fun h -> function None -> mix h 0 | Some (c, u) -> hdelayed (hc (mix h 1) c) u) 0 t

(* The library. The abstract types of the kernel are mirrored as in its sources. *)

type delta_hint =
  | Inline of int * Constr.t UVars.univ_abstracted option
  | Equiv of KerName.t

type delta_resolver = { root : ModPath.t; mmap : ModPath.t MPmap.t; kmap : delta_hint KNmap.t }

type abstr_info = {
  abstr_ctx : Constr.named_context;
  abstr_auctx : UVars.AbstractContext.t;
  abstr_ausubst : UVars.Instance.t }

type abstr_inst_info = { abstr_rev_inst : Id.t list; abstr_uinst : UVars.Instance.t }

type cooking_info = {
  expand_info : abstr_inst_info Cmap_env.t * abstr_inst_info Mindmap_env.t;
  abstr_info : abstr_info }

type permanent_flags = { rewrite_rules_allowed : bool }

type compiled_library = {
  comp_name : DirPath.t;
  comp_mod : Mod_declarations.module_body;
  comp_univs : Sorts.QVar.Set.t * Univ.ContextSet.t;
  comp_deps : (DirPath.t * Safe_typing.vodigest) array;
  comp_flags : permanent_flags }

let hbool h b = mix h (if b then 1 else 0)
let hopt f h = function None -> mix h 0 | Some x -> f (mix h 1) x
let hlabel h l = hid h (Label.to_id l)

let habs h ctx =
  let { UVars.quals = qs; univs = us } = UVars.AbstractContext.names ctx in
  let cs = UVars.UContext.constraints (UVars.AbstractContext.repr ctx) in
  Univ.Constraints.fold (fun c h -> hcstr h c) cs (harray hname (harray hname h qs) us)

let hrdecl h = function
  | Context.Rel.Declaration.LocalAssum (na, t) -> hc (hannot (mix h 0) na) t
  | Context.Rel.Declaration.LocalDef (na, b, t) -> hc (hc (hannot (mix h 1) na) b) t

let hrctx = hlist hrdecl

let hnannot h (a : (Id.t, Sorts.relevance) Context.pbinder_annot) =
  hrel (hid h a.Context.binder_name) a.Context.binder_relevance

let hndecl h = function
  | Context.Named.Declaration.LocalAssum (na, t) -> hc (hnannot (mix h 0) na) t
  | Context.Named.Declaration.LocalDef (na, b, t) -> hc (hc (hnannot (mix h 1) na) b) t

let hdelta_hint h = function
  | Inline (l, b) ->
    hopt (fun h { UVars.univ_abstracted_value = c; univ_abstracted_binder = u } -> habs (hc h c) u)
      (mix (mix h 0) l) b
  | Equiv kn -> hkn (mix h 1) kn

let hresolver h r =
  let h = MPmap.fold (fun k v h -> hmp (hmp h k) v) r.mmap (hmp h r.root) in
  KNmap.fold (fun k v h -> hdelta_hint (hkn h k) v) r.kmap h

let hsubst h (s : delta_resolver MPmap.t) = MPmap.fold (fun k v h -> hresolver (hmp h k) v) s h

let habstr_inst h a = hinst (hlist hid h a.abstr_rev_inst) a.abstr_uinst

let hcooking h c =
  let (ce, me) = c.expand_info in
  let h = Cmap_env.fold (fun k v h -> habstr_inst (hcst h k) v) ce h in
  let h = Mindmap_env.fold (fun k v h -> habstr_inst (hmind h k) v) me h in
  let a = c.abstr_info in
  hinst (habs (hlist hndecl h a.abstr_ctx) a.abstr_auctx) a.abstr_ausubst

let hopaque h o =
  let (ss, cs, dp, i) = Opaqueproof.repr o in
  mix (hdp (hlist hcooking (hlist hsubst h (Obj.magic ss)) (Obj.magic cs)) dp)
    (Opaqueproof.repr_handle i)

let hcdef h =
  let open Declarations in function
  | Undef i -> hopt mix (mix h 0) i
  | Def c -> hc (mix h 1) c
  | OpaqueDef o -> hopaque (mix h 2) o
  | Primitive p -> mix (mix h 3) (Obj.magic p : int)
  | Symbol b -> hbool (mix h 4) b

let huniverses h = function
  | Declarations.Monomorphic -> mix h 0
  | Declarations.Polymorphic c -> habs (mix h 1) c

let hflags h (f : Declarations.typing_flags) =
  let open Declarations in
  hlist hbool h [f.check_guarded; f.check_positive; f.check_universes; f.share_reduction;
                 f.enable_VM; f.enable_native_compiler; f.indices_matter;
                 f.impredicative_set; f.sprop_allowed; f.allow_uip]

let hcb h (cb : Declarations.constant_body) =
  let open Declarations in
  let h = hcdef (hinst h cb.const_univ_hyps) cb.const_body in
  let h = hrel (hc h cb.const_type) cb.const_relevance in
  hflags (hbool (huniverses h cb.const_universes) cb.const_inline_code) cb.const_typing_flags

let hsquash h = function
  | Declarations.AlwaysSquashed -> mix h 0
  | Declarations.SometimesSquashed qs ->
    Sorts.Quality.Set.fold (fun q h -> hquality h q) qs (mix h 1)

let hone h (o : Declarations.one_inductive_body) =
  let open Declarations in
  let h = hc (hsort (hrctx (hid h o.mind_typename) o.mind_arity_ctxt) o.mind_sort)
      o.mind_user_arity in
  let h = harray hc (harray hid h o.mind_consnames) o.mind_user_lc in
  let h = hopt hsquash (mix (mix h o.mind_nrealargs) o.mind_nrealdecls) o.mind_squashed in
  let h = harray (fun h (ctx, c) -> hc (hrctx h ctx) c) h o.mind_nf_lc in
  let h = hints (hints h o.mind_consnrealargs) o.mind_consnrealdecls in
  mix (mix (hrel h o.mind_relevance) o.mind_nb_constant) o.mind_nb_args

let hrecord h = function
  | Declarations.NotRecord -> mix h 0
  | Declarations.FakeRecord -> mix h 1
  | Declarations.PrimRecord rs ->
    harray (fun h (x, ls, rs, ts) -> harray hc (harray hrel (harray hlabel (hid h x) ls) rs) ts)
      (mix h 2) rs

let hvariance h v =
  mix h (match v with UVars.Variance.Irrelevant -> 0 | Covariant -> 1 | Invariant -> 2)

let htemplate h (t : Declarations.template_universes) =
  let open Declarations in
  hinst (habs (hsort (hlist (hopt hsort) h t.template_param_arguments) t.template_concl)
           t.template_context) t.template_defaults

let hmib h (mib : Declarations.mutual_inductive_body) =
  let open Declarations in
  let h = hrecord (harray hone h mib.mind_packets) mib.mind_record in
  let h = mix (mix h (match mib.mind_finite with Finite -> 0 | CoFinite -> 1 | BiFinite -> 2))
      mib.mind_ntypes in
  let h = mix (mix (hinst h mib.mind_univ_hyps) mib.mind_nparams) mib.mind_nparams_rec in
  let h = huniverses (hrctx h mib.mind_params_ctxt) mib.mind_universes in
  let h = hopt htemplate h mib.mind_template in
  let h = hopt (harray hvariance) (hopt (harray hvariance) h mib.mind_variance)
      mib.mind_sec_variance in
  hflags (hopt hbool h mib.mind_private) mib.mind_typing_flags

let hretro h = function
  | Retroknowledge.Register_ind (p, i) -> hind (mix (mix h 0) (Obj.magic p : int)) i
  | Retroknowledge.Register_type (p, c) -> hcst (mix (mix h 1) (Obj.magic p : int)) c

let hwith h = function
  | Declarations.WithMod (l, mp) -> hmp (hlist hid (mix h 0) l) mp
  | Declarations.WithDef (l, (c, u)) -> hopt habs (hc (hlist hid (mix h 1) l) c) u

let rec halg h = function
  | Declarations.MEident mp -> hmp (mix h 0) mp
  | Declarations.MEapply (e, mp) -> hmp (halg (mix h 1) e) mp
  | Declarations.MEwith (e, w) -> hwith (halg (mix h 2) e) w

let rec hmexpr h = function
  | Declarations.MENoFunctor e -> halg (mix h 0) e
  | Declarations.MEMoreFunctor e -> hmexpr (mix h 1) e

let rec hsfb h = function
  | Declarations.SFBconst cb -> hcb (mix h 0) cb
  | Declarations.SFBmind mib -> hmib (mix h 1) mib
  | Declarations.SFBrules _ -> mix h 2
  | Declarations.SFBmodule mb -> hmb (mix h 3) mb
  | Declarations.SFBmodtype mtb -> hmtb (mix h 4) mtb
and hstruct h s = List.fold_left (fun h (l, b) -> hsfb (hlabel h l) b) h s
and hsign h = function
  | Declarations.NoFunctor s -> hstruct (mix (mix h 0) (List.length s)) s
  | Declarations.MoreFunctor (u, mtb, s) -> hsign (hmtb (huid (mix h 1) u) mtb) s
and himpl h = function
  | Mod_declarations.Abstract -> mix h 0
  | Mod_declarations.Algebraic e -> hmexpr (mix h 1) e
  | Mod_declarations.Struct s -> hstruct (mix (mix h 2) (List.length s)) s
  | Mod_declarations.FullStruct -> mix h 3
and hmb h mb =
  let open Mod_declarations in
  let h = hopt hmexpr (hsign (himpl h (mod_expr mb)) (mod_type mb)) (mod_type_alg mb) in
  hlist hretro (hresolver h (Obj.magic (mod_delta mb))) (mod_retroknowledge mb)
and hmtb h mtb =
  let open Mod_declarations in
  hresolver (hopt hmexpr (hsign h (mod_type mtb)) (mod_type_alg mtb)) (Obj.magic (mod_delta mtb))

let hdigest h (Safe_typing.Dvo_or_vi d) = hstr h d

let hlibrary c =
  let h = hmb (hdp 0 c.comp_name) c.comp_mod in
  let (qs, cs) = c.comp_univs in
  let h = hcontext_set (Sorts.QVar.Set.fold (fun q h -> hqvar h q) qs h) cs in
  hbool (harray (fun h (dp, d) -> hdigest (hdp h dp) d) h c.comp_deps)
    c.comp_flags.rewrite_rules_allowed

let input_int32 ch =
  let r = ref 0 in for _ = 1 to 4 do r := (!r lsl 8) lor input_byte ch done; !r
let input_int64 ch =
  let r = ref 0 in for _ = 1 to 8 do r := (!r lsl 8) lor input_byte ch done; !r

let () =
  let ch = open_in_bin Sys.argv.(1) in
  let _magic = input_int32 ch in
  let _version = input_int32 ch in
  let spos = input_int64 ch in
  seek_in ch spos;
  let n = input_int32 ch in
  let segs = List.init n (fun _ ->
    let nlen = input_int32 ch in
    let name = really_input_string ch nlen in
    let pos = input_int64 ch in
    let _len = input_int64 ch in
    let _hash = really_input_string ch 16 in
    (name, pos)) in
  let verbose = Array.length Sys.argv > 2 in
  (match List.assoc_opt "opaques" segs with
   | None -> print_endline "opaques terms: no segment"
   | Some pos ->
     seek_in ch pos;
     let t : Opaqueproof.opaque_proofterm option array = Obj.magic (input_value ch) in
     if verbose then
       Array.iteri (fun i o -> Printf.printf "%d: %x\n" i
         (match o with None -> 0 | Some (c, u) -> hdelayed (hc 1 c) u)) t;
     Printf.printf "opaques terms: %x\n" (hopaques t));
  match List.assoc_opt "library" segs with
  | None -> print_endline "library: no segment"
  | Some pos ->
    seek_in ch pos;
    let lib : Obj.t = input_value ch in
    let c : compiled_library = Obj.obj (Obj.field lib 0) in
    (if verbose then
       match Mod_declarations.mod_type c.comp_mod with
       | Declarations.NoFunctor s ->
         List.iter (fun (l, b) -> Printf.printf "%s: %x\n" (Label.to_string l) (hsfb 0 b)) s
       | Declarations.MoreFunctor _ -> ());
    Printf.printf "library: %x\n" (hlibrary c)
