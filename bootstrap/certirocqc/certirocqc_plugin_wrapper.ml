open Tm_util
open Pp
open Universes0
open BasicAst
open Ast0
open Toplevel0
open Pipeline_utils

external certirocq_pipeline : coq_Options -> Ast0.Env.program -> coq_Cprogram CompM.error * Bytestring.String.t = "certirocq_pipeline_wrapper"
external certirocq_wasm_pipeline : coq_Options -> Ast0.Env.program -> Bytestring.String.t CompM.error * Bytestring.String.t = "certirocq_wasm_pipeline_wrapper"
let info s = Feedback.msg_info (Pp.str s)

let msg_info s =
  let s = Caml_bytestring.caml_string_of_bytestring s in
  Feedback.msg_info (str s)
  
let _ = Callback.register "rocq_msg_info" msg_info
(* The compiled code calls it on a thread of its own, where an exception would not be
   caught: the error is raised once the code has returned *)
let error = ref None

let user_error s =
  if !error = None then error := Some (Caml_bytestring.caml_string_of_bytestring s)

let _ = Callback.register "rocq_user_error" user_error

let raise_error () =
  match !error with
  | None -> ()
  | Some s -> error := None; CErrors.user_err (str s)

let msg_debug s = 
  Feedback.msg_debug (str (Caml_bytestring.caml_string_of_bytestring s))
  
let _ = Callback.register "rocq_msg_debug" msg_debug

(** The ML value representation of an erased quoted program does not directly match 
  the one expected by CertiRocq erase function as singleton inductive types are unboxed,
  we use Obj.t surgery to transform the value. 
  
  This involves the transformation of universes sets, constraints sets and the representation
  of universe values.
  *)

let fix_set u =
  (* The representation of a proof object *)
  let proof_obj = Obj.magic 1 in
  let block = Obj.new_block 0 2 in
  Obj.set_field block 0 (Obj.magic u);
  Obj.set_field block 1 proof_obj;
  block

(* A universe is a non-empty set of level expressions *)
let fix_neues neues : Obj.t =
  let proof_obj = Obj.magic 1 in
  let block = Obj.new_block 0 2 in
  Obj.set_field block 0 (fix_set neues);
  Obj.set_field block 1 proof_obj;
  block

let fix_univ u =
  let open Universes0.Universe in
  (* Universe.t is the record {s : Sort.t; l : UnivLvl.t}: only the
     level set [l] needs its representation fixed. *)
  { u with l = Obj.magic (fix_neues u.l) }

(* Instances are lists of universes *)
let fix_instance u =
  Obj.magic (List.map fix_neues (Obj.magic u))

(* Raw AVL trees: Leaf | Node of height * tree * elt * tree *)
let rec fix_tree fix_elt (t : Obj.t) : Obj.t =
  if Obj.is_int t then t
  else begin
    let block = Obj.new_block (Obj.tag t) 4 in
    Obj.set_field block 0 (Obj.field t 0);
    Obj.set_field block 1 (fix_tree fix_elt (Obj.field t 1));
    Obj.set_field block 2 (fix_elt (Obj.field t 2));
    Obj.set_field block 3 (fix_tree fix_elt (Obj.field t 3));
    block
  end

(* Constraints relate two universes: ((l, d), r) *)
let fix_constraint (c : Obj.t) : Obj.t =
  let ld = Obj.field c 0 in
  Obj.repr ((fix_neues (Obj.field ld 0), Obj.field ld 1), fix_neues (Obj.field c 1))

let fix_constraint_set cstrs =
  fix_set (fix_tree fix_constraint (Obj.repr cstrs))

(** Sharing of names. MetaRocq's quotation shares the names that it quotes (with
    [MetaRocq Quotation Sharing Strings], on by default): equal names are one value. The
    verified variants take them as they are. The unverified-remap variants convert the
    identifiers to primitive strings (Repr.bytestring): the tables below convert each
    identifier once and rebuild each module path and kernel name once, so that the
    converted names stay shared. The comparisons of bytestrings in C (runtime/prim_bytes.h,
    plugins/plugin/PrimBytes.v), which stop at the tails that two strings share, then
    compare equal names in constant time. The tables compare identifiers by their
    contents, so they also share the names that the quotation did not. *)

module Bs = Bytestring.String

module BsHash = struct
  type t = Bs.t
  let rec hash_aux h = function
    | Bs.EmptyString -> h
    | Bs.String (b, s) -> hash_aux ((h * 31 + (Obj.magic b : int)) land max_int) s  (* a byte is a constant constructor *)
  let hash s = hash_aux 0 s
  let rec equal s s' =
    s == s' ||
    match s, s' with
    | Bs.String (b, s), Bs.String (b', s') -> b = b' && equal s s'
    | _, _ -> false
end

module BsTbl = Hashtbl.Make (BsHash)

(* The shared identifiers, with their hashes *)
let idents : (Bs.t * int) BsTbl.t = BsTbl.create 4096

let share_ident_h (s : Bs.t) : Bs.t * int =
  match BsTbl.find_opt idents s with
  | Some p -> p
  | None -> let p = (Repr.bytestring s, BsHash.hash s) in BsTbl.add idents s p; p

let share_ident s = fst (share_ident_h s)

(* Module paths and kernel names are shared too, so that the comparisons of the names of
   one module walk the same memory. Their parts are shared first: the tables compare
   them physically. *)
module MpTbl = Hashtbl.Make (struct
  type t = int * Kernames.modpath
  let hash (h, _) = h
  let equal (h, mp) (h', mp') =
    h = h' &&
    let open Kernames in
    match mp, mp' with
    | MPfile dp, MPfile dp' -> List.equal (==) dp dp'
    | MPdot (mp, id), MPdot (mp', id') -> mp == mp' && id == id'
    | _, _ -> false
end)

module KnTbl = Hashtbl.Make (struct
  type t = int * Kernames.kername
  let hash (h, _) = h
  let equal (h, (mp, id)) (h', (mp', id')) = h = h' && mp == mp' && id == id'
end)

let modpaths : (Kernames.modpath * int) MpTbl.t = MpTbl.create 1024
let kernames : Kernames.kername KnTbl.t = KnTbl.create 4096

let mix h h' = (h * 65599 + h') land max_int

let hashcons_mp h mp =
  match MpTbl.find_opt modpaths (h, mp) with
  | Some p -> p
  | None -> MpTbl.add modpaths (h, mp) (mp, h); (mp, h)

let rec share_modpath (mp : Kernames.modpath) : Kernames.modpath * int =
  let open Kernames in
  match mp with
  | MPfile dp ->
    let l = List.map share_ident_h dp in
    hashcons_mp (List.fold_left (fun h (_, h') -> mix h h') 1 l) (MPfile (List.map fst l))
  | MPbound (dp, id, i) ->  (* rare: not shared, but for its identifiers *)
    (MPbound (List.map share_ident dp, share_ident id, i), 2)
  | MPdot (mp, id) ->
    let mp, h = share_modpath mp and id, h' = share_ident_h id in
    hashcons_mp (mix (mix h h') 3) (MPdot (mp, id))

let share_kn ((mp, id) : Kernames.kername) : Kernames.kername =
  let mp, h = share_modpath mp and id, h' = share_ident_h id in
  let h = mix h h' and kn = (mp, id) in
  match KnTbl.find_opt kernames (h, kn) with
  | Some kn -> kn
  | None -> KnTbl.add kernames (h, kn) kn; kn

let share_ind (i : Kernames.inductive) : Kernames.inductive =
  { i with Kernames.inductive_mind = share_kn i.Kernames.inductive_mind }

(* Only the unverified-remap variants convert names *)
let share_kn kn = if Repr.converts_names then share_kn kn else kn
let share_ind i = if Repr.converts_names then share_ind i else i

let fix_term (p : Ast0.term) : Ast0.term =
  let open List in
  let rec aux p = 
  match p with
  | Coq_tRel _ | Coq_tVar _ -> p
  | Coq_tConst (kn, u) -> Coq_tConst (share_kn kn, fix_instance u)
  | Coq_tInd (ind, u) -> Coq_tInd (share_ind ind, fix_instance u)
  | Coq_tConstruct (ind, k, u) -> Coq_tConstruct (share_ind ind, k, fix_instance u)
  | Coq_tEvar (k, l) -> Coq_tEvar (k, map aux l)
  | Coq_tUniv u -> Coq_tUniv (fix_univ u)
  | Coq_tCast (t, k, t') -> Coq_tCast (aux t, k, aux t')
  | Coq_tProd (na, t, t') -> Coq_tProd (na, aux t, aux t')
  | Coq_tLambda (na, t, t') -> Coq_tLambda (na, aux t, aux t')
  | Coq_tLetIn (na, t, b, t') -> Coq_tLetIn (na, aux t, aux b, aux t')
  | Coq_tApp (t, l) -> Coq_tApp (aux t, map aux l)
  | Coq_tCase (ci, p, c, brs) ->
    Coq_tCase ({ ci with ci_ind = share_ind ci.ci_ind }, aux_pred p, aux c, map aux_branch brs)
  | Coq_tProj (p, t) ->
    Coq_tProj ({ p with Kernames.proj_ind = share_ind p.Kernames.proj_ind }, aux t)
  | Coq_tFix (mfix, i) -> Coq_tFix (map aux_def mfix, i)
  | Coq_tCoFix (mfix, i) -> Coq_tCoFix (map aux_def mfix, i)
  | Coq_tInt i -> Coq_tInt i
  | Coq_tFloat f -> Coq_tFloat f
  | Coq_tString f -> Coq_tString f
  | Coq_tArray (u, v, def, ty) -> Coq_tArray (Obj.magic (fix_neues u), map aux v, aux def, aux ty)
  and aux_pred { puinst = puinst; pparams = pparams; pcontext = pcontext; preturn = preturn } =
    { puinst = fix_instance puinst; pparams = map aux pparams; pcontext; preturn = aux preturn }
  and aux_branch { bcontext = bcontext; bbody = bbody } =
    { bcontext; bbody = aux bbody }
  and aux_def { dname = dname; dtype = dtype; dbody = dbody; rarg = rarg } =
    { dname; dtype = aux dtype; dbody = aux dbody; rarg }
  in aux p

let option_map f (x : 'a option) = 
  match x with
  | None -> Datatypes.None
  | Some x -> Datatypes.Some (f x)

let fix_rel_context ctx =
  let open BasicAst in 
  let fix_decl {decl_name; decl_body; decl_type} =
    {decl_name; decl_body = option_map fix_term (Obj.magic decl_body); decl_type = fix_term decl_type}
  in
  List.map fix_decl ctx
  
let fix_ulvls_decl = function
  | Levels.Monomorphic_ctx -> Levels.Monomorphic_ctx
  | Levels.Polymorphic_ctx (names, cstrs) -> Levels.Polymorphic_ctx (names, Obj.magic (fix_constraint_set cstrs))

let fix_ulvls (levels, cstrs) =
  (Obj.magic (fix_set levels), Obj.magic (fix_constraint_set cstrs))

let fix_declarations decls = 
  let open Ast0.Env in
  let fix_constructor {cstr_name; cstr_args; cstr_indices; cstr_type; cstr_arity} = 
    {cstr_name; cstr_args = fix_rel_context cstr_args; 
     cstr_indices = List.map fix_term cstr_indices; 
     cstr_type = fix_term cstr_type; 
     cstr_arity}
  in
  let fix_projection {proj_name; proj_relevance; proj_type} =
    { proj_name; proj_relevance; proj_type = fix_term proj_type }
  in  
  let fix_ind_body {ind_name; ind_indices; ind_univ; ind_type; ind_kelim; ind_ctors; ind_projs; ind_relevance} =
    {ind_name; ind_indices = fix_rel_context ind_indices; ind_univ = fix_univ ind_univ;
     ind_type = fix_term ind_type; ind_kelim; 
     ind_ctors = List.map fix_constructor ind_ctors; 
     ind_projs = List.map fix_projection ind_projs; 
     ind_relevance}
  in
  let fix_decl (kn, decl) =
    let decl' = match decl with
    | Ast0.Env.ConstantDecl {cst_type; cst_body; cst_ulvls; cst_relevance} ->
      Ast0.Env.ConstantDecl { cst_type = fix_term cst_type; cst_body = option_map fix_term (Obj.magic cst_body);
      cst_ulvls = fix_ulvls_decl cst_ulvls; cst_relevance }
    | Ast0.Env.InductiveDecl { ind_finite; ind_npars; ind_params; ind_bodies; ind_ulvls; ind_variance} ->
      Ast0.Env.InductiveDecl { ind_finite; ind_npars; ind_params = fix_rel_context ind_params; 
      ind_bodies = List.map fix_ind_body ind_bodies; 
      ind_ulvls = fix_ulvls_decl ind_ulvls; 
      ind_variance}
    in (share_kn kn, decl')
  in
  List.map fix_decl decls

let fix_quoted_program (p : Ast0.Env.program) = 
  (* the tables hold the names of the last program only *)
  BsTbl.reset idents; MpTbl.reset modpaths; KnTbl.reset kernames;
  let ({ Ast0.Env.ulvls = ulvls; declarations = declarations; retroknowledge = retro }, term) = p in
  let term = fix_term term in
  let ulvls = fix_ulvls ulvls in
  let declarations = fix_declarations declarations in
  { Ast0.Env.ulvls = ulvls; declarations; retroknowledge = retro }, term

let rec print_obj depth x = 
  if depth <= 0 then Printf.printf "_"
  else
  let x = Obj.magic x in
  if Obj.is_block x then let size = Obj.size x in
                            if Obj.tag x = 247 then
                              Printf.printf "POINTER%!"
                            else
                            (Printf.printf ("(block[%i] (tag %i) %!") (Obj.size x) (Obj.tag x) ;
                            for i = 0 to size - 1 do
                              print_obj (pred depth) (Obj.field x i)
                            done;
                            Printf.printf ")")
  else Printf.printf ("%i %!") x
  
(* The inlined constants are a kername set in MetaRocq's representation *)
let fix_opts opts =
  Pipeline_utils.{ opts with erasure_config =
    { opts.erasure_config with Erasure0.inlined_constants = Obj.magic (fix_set opts.erasure_config.Erasure0.inlined_constants) } }

(* Runs [pipeline], one of the pipelines of the compiled compiler, on a program *)
let run pipeline opts prog =
  info "Calling certirocq-compiled certirocq";
  let opts = Repr.options (fix_opts opts) in
  (* let pretty= Pretty.print_program false (Obj.magic (Caml_nat.nat_of_caml_int 100)) (Obj.magic prog) in *)
  (* let _ = info (Caml_bytestring.caml_string_of_bytestring (Obj.magic pretty)) in *)
  (* A raw program, from the verified quoter, is already in the representation of the
     compiled code, which reads it as it is (certirocqc_wrapper.c), unless the compiled
     code represents numbers otherwise (Repr) *)
  let prog =
    if Plugin_utils.is_raw_program prog && Repr.reads_raw_programs then prog
    else (let prog = Repr.program (fix_quoted_program (Plugin_utils.ml_program prog)) in
          info "Fixed quoted program"; prog) in
  (* time (str"Compilation with bootstrapped compiler") *)
  error := None;
  let res, log = pipeline opts prog in
  info "Certirocq pipeline ran";
  raise_error ();
  (* print_obj 10 (Obj.repr res); *)
  res, Repr.out_bytestring log

let compile opts prog =
  let res, log = run certirocq_pipeline opts prog in
  Repr.cprogram res, log

(* The pipeline to WebAssembly: the module, in the binary format *)
let compile_wasm opts prog =
  let res, log = run certirocq_wasm_pipeline opts prog in
  (match res with
   | CompM.Err s -> CompM.Err (Repr.out_bytestring s)
   | CompM.Ret m -> CompM.Ret (Repr.out_bytestring m)), log
