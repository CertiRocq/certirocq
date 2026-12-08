(* The conversions of the inputs and outputs of the bootstrapped compiler and checker of
   the unverified-remap variant (bootstrap/certirocqc/remap, bootstrap/certirocqchk/remap),
   compiled with plugins/plugin/RemapBig.v: their numbers (nat, positive, N, Z) are
   integers of arbitrary size, an OCaml integer when it fits in 63 bits and else a block
   of tag Abstract_tag that holds the signed number of its 64-bit limbs and then its
   limbs, the least significant first (runtime/remap_big.h). The extracted code
   represents them as trees of constructors, as the rest of the inputs and outputs.

   The conversions follow the types, and copy the values that contain numbers. The
   inputs are in the representation of the compiled code already, but for their
   numbers (the program, after the plugin's fix_quoted_program, and the options after
   its fix_opts): the universes, sets and proofs are walked as they are represented
   there, with Obj. *)

open Datatypes
open BinNums

(** * Numbers *)

(* The number of an integer *)
let of_zarith (z : Z.t) : Obj.t =
  if Z.fits_int z then Obj.repr (Z.to_int z)
  else begin
    let a = Z.abs z in
    let n = (Z.numbits a + 63) / 64 in
    let b = Obj.new_block Obj.abstract_tag (n + 1) in
    Obj.set_raw_field b 0 (Nativeint.of_int (if Z.sign z < 0 then - n else n));
    for i = 0 to n - 1 do
      let half k = Z.to_nativeint (Z.extract a (64 * i + 32 * k) 32) in
      Obj.set_raw_field b (i + 1) (Nativeint.logor (Nativeint.shift_left (half 1) 32) (half 0))
    done;
    b
  end

(* The integer of a number *)
let to_zarith (o : Obj.t) : Z.t =
  if Obj.is_int o then Z.of_int (Obj.obj o)
  else begin
    if Obj.tag o <> Obj.abstract_tag then failwith "Remap_repr: not a number";
    let s = Nativeint.to_int (Obj.raw_field o 0) in
    let n = abs s in
    let r = ref Z.zero in
    for i = n downto 1 do
      let l = Obj.raw_field o i in
      let hi = Z.of_nativeint (Nativeint.shift_right_logical l 32)
      and lo = Z.of_nativeint (Nativeint.logand l 0xFFFFFFFFn) in
      r := Z.logor (Z.shift_left !r 64) (Z.logor (Z.shift_left hi 32) lo)
    done;
    if s < 0 then Z.neg !r else !r
  end

let rec zarith_of_pos = function
  | Coq_xH -> Z.one
  | Coq_xO p -> Z.shift_left (zarith_of_pos p) 1
  | Coq_xI p -> Z.succ (Z.shift_left (zarith_of_pos p) 1)

let rec pos_of_zarith z =
  if Z.equal z Z.one then Coq_xH
  else if Z.is_odd z then Coq_xI (pos_of_zarith (Z.shift_right z 1))
  else Coq_xO (pos_of_zarith (Z.shift_right z 1))

let zarith_of_z = function
  | Z0 -> Z.zero
  | Zpos p -> zarith_of_pos p
  | Zneg p -> Z.neg (zarith_of_pos p)

let z_of_zarith z =
  match Z.sign z with
  | 0 -> Z0
  | s when s > 0 -> Zpos (pos_of_zarith z)
  | _ -> Zneg (pos_of_zarith (Z.neg z))

let rec int_of_nat acc = function O -> acc | S n -> int_of_nat (acc + 1) n

let rec nat_of_int acc n = if n <= 0 then acc else nat_of_int (S acc) (n - 1)

(* From the trees to the remapped numbers, at the same types *)
let nat (n : nat) : nat = Obj.magic (int_of_nat 0 n)
let pos (p : positive) : positive = Obj.magic (of_zarith (zarith_of_pos p))
let bin_n (n : coq_N) : coq_N =
  match n with N0 -> Obj.magic 0 | Npos p -> Obj.magic (pos p)
let bin_z (z : coq_Z) : coq_Z = Obj.magic (of_zarith (zarith_of_z z))

(* From the remapped numbers to the trees *)
let out_nat (n : nat) : nat =
  let z = to_zarith (Obj.repr n) in
  if not (Z.fits_int z) then failwith "Remap_repr: a natural number is too large";
  nat_of_int O (Z.to_int z)
let out_pos (p : positive) : positive = pos_of_zarith (to_zarith (Obj.repr p))
let out_n (n : coq_N) : coq_N =
  let z = to_zarith (Obj.repr n) in
  if Z.equal z Z.zero then N0 else Npos (pos_of_zarith z)
let out_z (z : coq_Z) : coq_Z = z_of_zarith (to_zarith (Obj.repr z))

let omap f = function None -> None | Some x -> Some (f x)

(** * Inputs *)

(* Blocks, at the level of their representation *)
let field = Obj.field

let block tag fields =
  let b = Obj.new_block tag (Array.length fields) in
  Array.iteri (Obj.set_field b) fields;
  b

let rec obj_list f (l : Obj.t) : Obj.t =
  if Obj.is_int l then l else block 0 [| f (field l 0); obj_list f (field l 1) |]

let pair f g (p : Obj.t) = block 0 [| f (field p 0); g (field p 1) |]

let obj_nat (o : Obj.t) : Obj.t = Obj.repr (nat (Obj.obj o))
let obj_z (o : Obj.t) : Obj.t = Obj.repr (bin_z (Obj.obj o))

open Kernames

(* The names are returned as they are when they hold no number (as the paths of files),
   or a number that both representations share (0), so that those that the plugins
   share (certirocq*_plugin_wrapper.ml) stay shared: the compiled code compares them
   in constant time when they are physically equal *)
let rec modpath m =
  match m with
  | MPfile _ -> m
  | MPbound (dp, id, i) -> MPbound (dp, id, nat i)
  | MPdot (mp, id) -> let mp' = modpath mp in if mp' == mp then m else MPdot (mp', id)

let kername ((mp, id) as kn : kername) : kername =
  let mp' = modpath mp in if mp' == mp then kn else (mp', id)

let inductive ({ inductive_mind; inductive_ind } as ind) =
  let kn = kername inductive_mind and i = nat inductive_ind in
  if kn == inductive_mind && i == inductive_ind then ind
  else { inductive_mind = kn; inductive_ind = i }

let projection { proj_ind; proj_npars; proj_arg } =
  { proj_ind = inductive proj_ind; proj_npars = nat proj_npars; proj_arg = nat proj_arg }

(* Universes, as the plugin's fix_* functions represent them *)
let level (l : Obj.t) : Obj.t =
  (* lzero | level of string | lvar of nat *)
  if Obj.is_int l || Obj.tag l = 0 then l else block 1 [| obj_nat (field l 0) |]

(* A set, with the proof that it is well-formed: { this; is_ok } *)
let set f (s : Obj.t) = block 0 [| f (field s 0); field s 1 |]

(* A non-empty set of level expressions (level, increment): { t_set; t_ne }, where
   t_set is a sorted list *)
let neues (u : Obj.t) : Obj.t = set (set (obj_list (pair level obj_nat))) u

(* An AVL tree: Leaf | Node of height * tree * elt * tree *)
let rec avl f (t : Obj.t) : Obj.t =
  if Obj.is_int t then t
  else block (Obj.tag t) [| obj_z (field t 0); avl f (field t 1); f (field t 2); avl f (field t 3) |]

let universe (u : Universes0.Universe.t) : Universes0.Universe.t =
  { u with Universes0.Universe.l = Obj.magic (neues (Obj.repr u.Universes0.Universe.l)) }

let instance (u : Levels.Instance.t) : Levels.Instance.t =
  Obj.magic (obj_list neues (Obj.repr u))

(* Constraints ((l, d), r), with a constraint type without numbers *)
let constraint_set (c : Obj.t) : Obj.t =
  set (avl (pair (pair neues (fun d -> d)) neues)) c

let context_set (c : Levels.ContextSet.t) : Levels.ContextSet.t =
  Obj.magic (pair (set (avl level)) constraint_set (Obj.repr c))

let ulvls_decl = function
  | Levels.Monomorphic_ctx -> Levels.Monomorphic_ctx
  | Levels.Polymorphic_ctx (names, cstrs) ->
    Levels.Polymorphic_ctx (names, Obj.magic (constraint_set (Obj.repr cstrs)))

open BasicAst
open Ast0

let rec term (t : term) : term =
  match t with
  | Coq_tRel i -> Coq_tRel (nat i)
  | Coq_tVar _ | Coq_tInt _ | Coq_tFloat _ | Coq_tString _ -> t
  | Coq_tEvar (k, l) -> Coq_tEvar (nat k, List.map term l)
  | Coq_tUniv u -> Coq_tUniv (universe u)
  | Coq_tCast (a, k, b) -> Coq_tCast (term a, k, term b)
  | Coq_tProd (na, a, b) -> Coq_tProd (na, term a, term b)
  | Coq_tLambda (na, a, b) -> Coq_tLambda (na, term a, term b)
  | Coq_tLetIn (na, a, b, c) -> Coq_tLetIn (na, term a, term b, term c)
  | Coq_tApp (f, l) -> Coq_tApp (term f, List.map term l)
  | Coq_tConst (kn, u) -> Coq_tConst (kername kn, instance u)
  | Coq_tInd (ind, u) -> Coq_tInd (inductive ind, instance u)
  | Coq_tConstruct (ind, k, u) -> Coq_tConstruct (inductive ind, nat k, instance u)
  | Coq_tCase (ci, p, c, brs) ->
    let ci = { ci with ci_ind = inductive ci.ci_ind; ci_npar = nat ci.ci_npar } in
    let p = { p with puinst = instance p.puinst; pparams = List.map term p.pparams;
                     preturn = term p.preturn } in
    Coq_tCase (ci, p, term c, List.map (fun b -> { b with bbody = term b.bbody }) brs)
  | Coq_tProj (p, c) -> Coq_tProj (projection p, term c)
  | Coq_tFix (mfix, i) -> Coq_tFix (List.map def mfix, nat i)
  | Coq_tCoFix (mfix, i) -> Coq_tCoFix (List.map def mfix, nat i)
  | Coq_tArray (u, l, d, ty) ->
    Coq_tArray (Obj.magic (neues (Obj.repr u)), List.map term l, term d, term ty)

and def d = { dname = d.dname; dtype = term d.dtype; dbody = term d.dbody; rarg = nat d.rarg }

let context (ctx : term context_decl list) =
  List.map (fun d -> { d with decl_body = omap term d.decl_body; decl_type = term d.decl_type }) ctx

let declaration (kn, decl) =
  let open Env in
  let decl = match decl with
    | ConstantDecl c ->
      ConstantDecl { c with cst_type = term c.cst_type; cst_body = omap term c.cst_body;
                            cst_ulvls = ulvls_decl c.cst_ulvls }
    | InductiveDecl m ->
      let ctor c = { c with cstr_args = context c.cstr_args;
                            cstr_indices = List.map term c.cstr_indices;
                            cstr_type = term c.cstr_type; cstr_arity = nat c.cstr_arity } in
      let proj p = { p with proj_type = term p.proj_type } in
      let body b = { b with ind_indices = context b.ind_indices; ind_univ = universe b.ind_univ;
                            ind_type = term b.ind_type; ind_ctors = List.map ctor b.ind_ctors;
                            ind_projs = List.map proj b.ind_projs } in
      InductiveDecl { m with ind_npars = nat m.ind_npars; ind_params = context m.ind_params;
                             ind_bodies = List.map body m.ind_bodies;
                             ind_ulvls = ulvls_decl m.ind_ulvls }
  in
  (kername kn, decl)

let retro (r : Environment.Retroknowledge.t) : Environment.Retroknowledge.t =
  let open Environment.Retroknowledge in
  { retro_int63 = omap kername r.retro_int63; retro_float64 = omap kername r.retro_float64;
    retro_string = omap kername r.retro_string; retro_array = omap kername r.retro_array }

(* A program, as fix_quoted_program gives it *)
let program ((env, t) : Env.program) : Env.program =
  let open Env in
  ({ ulvls = context_set env.ulvls; declarations = List.map declaration env.declarations;
     retroknowledge = retro env.retroknowledge }, term t)

(* The options, as fix_opts gives them *)
let options (o : Pipeline_utils.coq_Options) : Pipeline_utils.coq_Options =
  let open Pipeline_utils in
  let open Erasure0 in
  let ec = o.erasure_config in
  let extract_inductive { EProgram.cstrs; elim } =
    { EProgram.cstrs = List.map kername cstrs; elim = kername elim } in
  { o with
    erasure_config =
      { ec with
        inlined_constants =
          Obj.magic (set (avl (fun kn -> Obj.repr (kername (Obj.obj kn))))
                       (Obj.repr ec.inlined_constants));
        extracted_inductives =
          List.map (fun (kn, l) -> (kername kn, List.map extract_inductive l))
            ec.extracted_inductives };
    inductives_mapping =
      List.map (fun (ind, (s, l)) -> (inductive ind, (s, List.map nat l))) o.inductives_mapping;
    c_args = nat o.c_args;
    anf_variant = nat o.anf_variant;
    o_level = nat o.o_level;
    prims = List.map (fun p -> { p with prim_name = kername p.prim_name;
                                        prim_arity = nat p.prim_arity }) o.prims }

(** * Outputs: the Clight programs of the compiler *)

open AST
open Ctypes
open Clight

let ident = out_pos

let attr a = { a with attr_alignas = omap out_n a.attr_alignas }

let callconv cc = { cc with cc_vararg = omap out_z cc.cc_vararg }

let rec ctype = function
  | Tvoid -> Tvoid
  | Tint (sz, sg, a) -> Tint (sz, sg, attr a)
  | Tlong (sg, a) -> Tlong (sg, attr a)
  | Tfloat (fs, a) -> Tfloat (fs, attr a)
  | Tpointer (t, a) -> Tpointer (ctype t, attr a)
  | Tarray (t, n, a) -> Tarray (ctype t, out_z n, attr a)
  | Tfunction (ts, t, cc) -> Tfunction (List.map ctype ts, ctype t, callconv cc)
  | Tstruct (id, a) -> Tstruct (ident id, attr a)
  | Tunion (id, a) -> Tunion (ident id, attr a)

let int (i : Integers.Int.int) = { Integers.Int.intval = out_z i.Integers.Int.intval }
let int64 (i : Integers.Int64.int) = { Integers.Int64.intval = out_z i.Integers.Int64.intval }
let ptrofs (i : Integers.Ptrofs.int) = { Integers.Ptrofs.intval = out_z i.Integers.Ptrofs.intval }

let float (f : Binary.binary_float) : Binary.binary_float =
  match f with
  | Binary.B754_nan (s, p) -> Binary.B754_nan (s, out_pos p)
  | Binary.B754_finite (s, m, e) -> Binary.B754_finite (s, out_pos m, out_z e)
  | Binary.B754_zero _ | Binary.B754_infinity _ -> f

let rec expr = function
  | Econst_int (i, t) -> Econst_int (int i, ctype t)
  | Econst_float (f, t) -> Econst_float (float f, ctype t)
  | Econst_single (f, t) -> Econst_single (float f, ctype t)
  | Econst_long (i, t) -> Econst_long (int64 i, ctype t)
  | Evar (id, t) -> Evar (ident id, ctype t)
  | Etempvar (id, t) -> Etempvar (ident id, ctype t)
  | Ederef (e, t) -> Ederef (expr e, ctype t)
  | Eaddrof (e, t) -> Eaddrof (expr e, ctype t)
  | Eunop (op, e, t) -> Eunop (op, expr e, ctype t)
  | Ebinop (op, e1, e2, t) -> Ebinop (op, expr e1, expr e2, ctype t)
  | Ecast (e, t) -> Ecast (expr e, ctype t)
  | Efield (e, id, t) -> Efield (expr e, ident id, ctype t)
  | Esizeof (t1, t2) -> Esizeof (ctype t1, ctype t2)
  | Ealignof (t1, t2) -> Ealignof (ctype t1, ctype t2)

let signature sg = { sg with sig_cc = callconv sg.sig_cc }

let external_function = function
  | EF_external (s, sg) -> EF_external (s, signature sg)
  | EF_builtin (s, sg) -> EF_builtin (s, signature sg)
  | EF_runtime (s, sg) -> EF_runtime (s, signature sg)
  | EF_memcpy (sz, al) -> EF_memcpy (out_z sz, out_z al)
  | EF_annot (p, s, ts) -> EF_annot (out_pos p, s, ts)
  | EF_annot_val (p, s, t) -> EF_annot_val (out_pos p, s, t)
  | EF_inline_asm (s, sg, l) -> EF_inline_asm (s, signature sg, l)
  | EF_debug (p, id, ts) -> EF_debug (out_pos p, ident id, ts)
  | (EF_vload _ | EF_vstore _ | EF_malloc | EF_free) as ef -> ef

let rec statement = function
  | (Sskip | Sbreak | Scontinue) as s -> s
  | Sassign (e1, e2) -> Sassign (expr e1, expr e2)
  | Sset (id, e) -> Sset (ident id, expr e)
  | Scall (r, f, args) -> Scall (omap ident r, expr f, List.map expr args)
  | Sbuiltin (r, ef, ts, args) ->
    Sbuiltin (omap ident r, external_function ef, List.map ctype ts, List.map expr args)
  | Ssequence (s1, s2) -> Ssequence (statement s1, statement s2)
  | Sifthenelse (e, s1, s2) -> Sifthenelse (expr e, statement s1, statement s2)
  | Sloop (s1, s2) -> Sloop (statement s1, statement s2)
  | Sreturn e -> Sreturn (omap expr e)
  | Sswitch (e, ls) -> Sswitch (expr e, labeled ls)
  | Slabel (l, s) -> Slabel (ident l, statement s)
  | Sgoto l -> Sgoto (ident l)

and labeled = function
  | LSnil -> LSnil
  | LScons (c, s, ls) -> LScons (omap out_z c, statement s, labeled ls)

let vars l = List.map (fun (id, t) -> (ident id, ctype t)) l

let fn f =
  { fn_return = ctype f.fn_return; fn_callconv = callconv f.fn_callconv;
    fn_params = vars f.fn_params; fn_vars = vars f.fn_vars; fn_temps = vars f.fn_temps;
    fn_body = statement f.fn_body }

let fundef = function
  | Internal f -> Internal (fn f)
  | External (ef, ts, t, cc) -> External (external_function ef, List.map ctype ts, ctype t, callconv cc)

let init_data = function
  | Init_int8 i -> Init_int8 (int i)
  | Init_int16 i -> Init_int16 (int i)
  | Init_int32 i -> Init_int32 (int i)
  | Init_int64 i -> Init_int64 (int64 i)
  | Init_float32 f -> Init_float32 (float f)
  | Init_float64 f -> Init_float64 (float f)
  | Init_space n -> Init_space (out_z n)
  | Init_addrof (id, o) -> Init_addrof (ident id, ptrofs o)

let globdef = function
  | Gfun f -> Gfun (fundef f)
  | Gvar v -> Gvar { v with gvar_info = ctype v.gvar_info; gvar_init = List.map init_data v.gvar_init }

let member = function
  | Member_plain (id, t) -> Member_plain (ident id, ctype t)
  | Member_bitfield (id, sz, sg, a, w, p) -> Member_bitfield (ident id, sz, sg, attr a, out_z w, p)

let composite_definition (Composite (id, su, ms, a)) =
  Composite (ident id, su, List.map member ms, attr a)

let composite c =
  { c with co_members = List.map member c.co_members; co_attr = attr c.co_attr;
           co_sizeof = out_z c.co_sizeof; co_alignof = out_z c.co_alignof;
           co_rank = out_nat c.co_rank }

(* The keys of a PTree are its paths: only its values change *)
let ptree f (t : 'a Maps.PTree.t) : 'b Maps.PTree.t =
  let open Maps.PTree in
  let rec tree' = function
    | Node001 r -> Node001 (tree' r)
    | Node010 x -> Node010 (f x)
    | Node011 (x, r) -> Node011 (f x, tree' r)
    | Node100 l -> Node100 (tree' l)
    | Node101 (l, r) -> Node101 (tree' l, tree' r)
    | Node110 (l, x) -> Node110 (tree' l, f x)
    | Node111 (l, x, r) -> Node111 (tree' l, f x, tree' r)
  in
  match t with Empty -> Empty | Nodes t -> Nodes (tree' t)

let clight_program (p : Clight.program) : Clight.program =
  { prog_defs = List.map (fun (id, g) -> (ident id, globdef g)) p.prog_defs;
    prog_public = List.map ident p.prog_public;
    prog_main = ident p.prog_main;
    prog_types = List.map composite_definition p.prog_types;
    prog_comp_env = ptree composite p.prog_comp_env }

(* The result of the compiler: the names of the identifiers (whose keys are paths), and
   the Clight programs of the code and of its header *)
let cprogram (r : Toplevel0.coq_Cprogram CompM.error) : Toplevel0.coq_Cprogram CompM.error =
  match r with
  | CompM.Err _ -> r
  | CompM.Ret ((names, code), header) ->
    CompM.Ret ((names, clight_program code), clight_program header)
