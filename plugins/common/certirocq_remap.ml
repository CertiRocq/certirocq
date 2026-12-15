open Names
open Pp

type remap_target = {
  remap_ind : inductive;
  remap_type : GlobRef.t;
  remap_readback : string option;
  remap_literals : ERemapLiteralSpec.type_literals option;
}

(* The checks of the mappings *)

let target_constr env (t : remap_target) =
  if Environ.is_polymorphic env t.remap_type then
    CErrors.user_err (str "The target type " ++ Printer.pr_global t.remap_type ++
      str " of " ++ Printer.pr_inductive env t.remap_ind ++
      str " is universe polymorphic: this is not supported.")
  else UnivGen.constr_of_monomorphic_global env t.remap_type

let check_remapping env (targets : remap_target list) (mind : MutInd.t)
    (trs : (Constant.t list * Constant.t) list) : unit =
  let open Declarations in
  let mib = Environ.lookup_mind mind env in
  let pr_ind i = Printer.pr_inductive env (mind, i) in
  let n = Array.length mib.mind_packets in
  if List.length trs <> n then
    CErrors.user_err (str "The block of " ++ pr_ind 0 ++ str " has " ++ int n ++
      str " inductive types: it needs one mapping for each, not " ++
      int (List.length trs) ++ str ".");
  if Declareops.inductive_is_polymorphic mib then
    CErrors.user_err (pr_ind 0 ++ str " is universe polymorphic: remapping it is not supported.");
  if mib.mind_nparams > 0 then
    CErrors.user_err (pr_ind 0 ++ str " has parameters: remapping it is not supported.");
  Array.iteri (fun i mip ->
    if mip.mind_nrealargs > 0 then
      CErrors.user_err (pr_ind i ++ str " has indices: remapping it is not supported."))
    mib.mind_packets;
  let sigma = Evd.from_env env in
  let tbl = List.map (fun t -> (t.remap_ind, target_constr env t)) targets in
  let target ind =
    List.find_map (fun (i, c) -> if Ind.CanOrd.equal i ind then Some c else None) tbl in
  (* The types where each remapped inductive type stands for its target type *)
  let rec subst c =
    match Constr.kind c with
    | Constr.Ind (ind, _) -> Option.default c (target ind)
    | _ -> Constr.map subst c
  in
  let pr_constr c = Printer.pr_lconstr_env env sigma c in
  let check sigma what (c : Constant.t) (expected : EConstr.types) =
    try
      let sigma, c = Evd.fresh_global env sigma (GlobRef.ConstRef c) in
      Typing.check env sigma c expected
    with e when CErrors.noncritical e ->
      let actual, _ = Typeops.type_of_global_in_context env (GlobRef.ConstRef c) in
      CErrors.user_err (what ++ str " " ++ Printer.pr_constant env c ++ str " has type" ++
        fnl () ++ str "  " ++ pr_constr actual ++ fnl () ++
        str "but the remapping expects it to have type" ++ fnl () ++ str "  " ++
        Printer.pr_leconstr_env env sigma expected ++ str ".")
  in
  let unit = UnivGen.constr_of_monomorphic_global env (Rocqlib.lib_ref "core.unit.type") in
  let anon = Context.anonR in
  List.iteri (fun i (cstrs, elim) ->
    let ind = (mind, i) in
    let t = match target ind with
      | Some t -> t
      | None -> CErrors.anomaly (str "No target type for " ++ pr_ind i ++ str ".")
    in
    let tty = Retyping.get_type_of env sigma (EConstr.of_constr t) in
    if not (EConstr.isSort sigma (Reductionops.whd_all env sigma tty)) then
      CErrors.user_err (str "The target " ++ pr_constr t ++ str " of " ++ pr_ind i ++
        str " is not a type.");
    let mip = mib.mind_packets.(i) in
    let ncstrs = Array.length mip.mind_consnames in
    if List.length cstrs <> ncstrs then
      CErrors.user_err (pr_ind i ++ str " has " ++ int ncstrs ++
        str " constructors, mapped to " ++ int (List.length cstrs) ++ str " constants.");
    let ctys = List.init ncstrs (fun k ->
      subst (EConstr.Unsafe.to_constr
        (Inductiveops.type_of_constructor env ((ind, k + 1), EConstr.EInstance.empty)))) in
    let _, sigma = List.fold_left2 (fun (k, sigma) c cty ->
      (k + 1, check sigma (str "The constant of the constructor " ++
        Printer.pr_constructor env (ind, k + 1) ++ str ",") c (EConstr.of_constr cty)))
      (0, sigma) cstrs ctys in
    let readback = List.find_map (fun t ->
      if Ind.CanOrd.equal t.remap_ind ind then t.remap_readback else None) targets in
    (* forall P : Type, T -> B_1 -> ... -> B_n -> P: under the binders of P, of the
       scrutinee and of k branches, P is [Rel (2 + k)] *)
    let branch k cty =
      let ctx, _ = Term.decompose_prod_decls cty in
      if Context.Rel.nhyps ctx = 0 then Constr.mkProd (anon, unit, Constr.mkRel (3 + k))
      else Term.it_mkProd_or_LetIn (Constr.mkRel (2 + k + Context.Rel.length ctx)) ctx
    in
    let rec branches k = function
      | [] -> Constr.mkRel (2 + k)
      | cty :: ctys -> Constr.mkProd (anon, branch k cty, branches (k + 1) ctys)
    in
    let sigma, s = Evd.new_sort_variable Evd.univ_flexible sigma in
    let expected =
      EConstr.mkProd (EConstr.annotR (Name (Id.of_string "P")),
        EConstr.mkSort s,
        EConstr.mkProd (EConstr.anonR, EConstr.of_constr t,
          EConstr.of_constr (branches 0 ctys)))
    in
    let sigma = check sigma (str "The eliminator of " ++ pr_ind i ++ str ",") elim expected in
    (* The types that the constants of the remapping have, as checked, printed in
       interactive mode only (see [Flags.if_verbose]) *)
    let pr_typed c ty = str "  " ++ Printer.pr_constant env c ++ str " : " ++ ty in
    Flags.if_verbose Feedback.msg_info (str "The remapping of " ++ pr_ind i ++ str " to " ++ pr_constr t ++
      str " uses the constructors and the eliminator" ++ fnl () ++
      prlist_with_sep fnl (fun x -> x)
        (List.map2 (fun c cty -> pr_typed c (pr_constr cty)) cstrs ctys
         @ [pr_typed elim (Printer.pr_leconstr_env env sigma expected)]) ++
      (match readback with
       | None -> mt ()
       | Some f -> fnl () ++ str "and its values are read back by the C function" ++ fnl () ++
         str "  constr " ++ str f ++ str "(value v);")))
    trs

(* The descriptions of literals: the normal form of the constant, read constructor by
   constructor (indices from 1, in the order of the declarations of
   ERemapLiteralSpec.v, BinNums and lists) *)

let read_literals env (ind : inductive) (c : Constant.t) : ERemapLiteralSpec.type_literals =
  let sigma = Evd.from_env env in
  let sigma, t = Evd.fresh_global env sigma (GlobRef.ConstRef c) in
  let expected = EConstr.of_constr (UnivGen.constr_of_monomorphic_global env
    (Rocqlib.lib_ref "certirocq.remap.type_literals")) in
  let ty = Retyping.get_type_of env sigma t in
  if not (Reductionops.is_conv env sigma ty expected) then
    CErrors.user_err (str "The literals " ++ Printer.pr_constant env c ++
      str " of " ++ Printer.pr_inductive env ind ++ str " have type" ++ fnl () ++
      str "  " ++ Printer.pr_leconstr_env env sigma ty ++ fnl () ++
      str "instead of " ++ Printer.pr_leconstr_env env sigma expected ++ str ".");
  let nf = EConstr.Unsafe.to_constr (Reductionops.nf_all env sigma t) in
  let fail sub =
    CErrors.user_err (str "The literals " ++ Printer.pr_constant env c ++
      str " do not compute to a closed description:" ++ fnl () ++ str "  " ++
      Printer.pr_lconstr_env env sigma sub ++ str " is not a value.")
  in
  let cstr t =
    let hd, args = Constr.decompose_app_list t in
    match Constr.kind hd with
    | Constr.Construct ((_, k), _) -> k, args
    | _ -> fail t
  in
  let rec positive t : BinNums.positive =
    match cstr t with
    | 1, [p] -> BinNums.Coq_xI (positive p)
    | 2, [p] -> BinNums.Coq_xO (positive p)
    | 3, [] -> BinNums.Coq_xH
    | _ -> fail t
  in
  let z t : BinNums.coq_Z =
    match cstr t with
    | 1, [] -> BinNums.Z0
    | 2, [p] -> BinNums.Zpos (positive p)
    | 3, [p] -> BinNums.Zneg (positive p)
    | _ -> fail t
  in
  let rec list f t =
    match cstr t with
    | 1, [_] -> []
    | 2, [_; x; l] -> f x :: list f l
    | _ -> fail t
  in
  let spec t : ERemapLiteralSpec.literal_spec =
    match cstr t with
    | 1, [a] -> ERemapLiteralSpec.LitConst (z a)
    | 2, [a; b] -> ERemapLiteralSpec.LitAffine (z a, z b)
    | 3, [] -> ERemapLiteralSpec.LitStringNil
    | 4, [] -> ERemapLiteralSpec.LitStringCons
    | 5, [] -> ERemapLiteralSpec.LitNone
    | _ -> fail t
  in
  let repr t : ERemapLiteralSpec.literal_repr =
    match cstr t with
    | 1, [lo; hi] -> ERemapLiteralSpec.ReprInt (z lo, z hi)
    | 2, [] -> ERemapLiteralSpec.ReprString
    | 3, [] -> ERemapLiteralSpec.ReprNone
    | _ -> fail t
  in
  let lits = match cstr nf with
    | 1, [cs; r] -> { ERemapLiteralSpec.lit_cstrs = list spec cs; lit_repr = repr r }
    | _ -> fail nf
  in
  let ncstrs = Array.length (Inductive.lookup_mind_specif env ind |> snd).Declarations.mind_consnames in
  let n = List.length lits.ERemapLiteralSpec.lit_cstrs in
  if n <> ncstrs then
    CErrors.user_err (str "The literals " ++ Printer.pr_constant env c ++ str " describe " ++
      int n ++ str " constructors, but " ++ Printer.pr_inductive env ind ++ str " has " ++
      int ncstrs ++ str ".");
  lits

(* The readback *)

type state = {
  env : Environ.env;
  mutable terms : Constr.t array;
  mutable count : int;
  globals : (string, int) Hashtbl.t;
  read_value : Obj.t -> Constr.t -> Constr.t;
}

let current : state option ref = ref None

let error msg = CErrors.user_err (str "CertiRocq readback: " ++ msg)

let get_state () =
  match !current with
  | Some st -> st
  | None -> error (str "a C readback function was called outside of a readback.")

let add st c =
  if st.count = Array.length st.terms then begin
    let a = Array.make (2 * st.count + 16) Constr.mkProp in
    Array.blit st.terms 0 a 0 st.count;
    st.terms <- a
  end;
  st.terms.(st.count) <- c;
  st.count <- st.count + 1;
  st.count - 1

let get st h =
  if 0 <= h && h < st.count then st.terms.(h)
  else error (str "invalid term " ++ int h ++ str ".")

let global st name =
  match Hashtbl.find_opt st.globals name with
  | Some h -> h
  | None ->
    let gr =
      try Nametab.global (Libnames.qualid_of_string name)
      with Not_found -> error (str "unknown reference " ++ str name ++ str ".")
    in
    if Environ.is_polymorphic st.env gr then
      error (Printer.pr_global gr ++ str " is universe polymorphic: not supported.");
    let h = add st (UnivGen.constr_of_monomorphic_global st.env gr) in
    Hashtbl.add st.globals name h;
    h

let constructor st ind k =
  match Constr.kind (get st ind) with
  | Constr.Ind ((ind, u)) ->
    let (_, mip) = Inductive.lookup_mind_specif st.env ind in
    if k < 0 || k >= Array.length mip.Declarations.mind_consnames then
      error (Printer.pr_inductive st.env ind ++ str " has no constructor " ++ int k ++
        str " (counted from 0).");
    add st (Constr.mkConstructU ((ind, k + 1), u))
  | _ -> error (Printer.pr_constr_env st.env Evd.empty (get st ind) ++
           str " is not an inductive type.")

let register_callbacks () =
  Callback.register "certirocq_readback_global" (fun (s : string) -> global (get_state ()) s);
  Callback.register "certirocq_readback_constructor"
    (fun (ind : int) (k : int) -> constructor (get_state ()) ind k);
  Callback.register "certirocq_readback_app" (fun (f : int) (a : int) ->
    let st = get_state () in add st (Constr.mkApp (get st f, [| get st a |])));
  Callback.register "certirocq_readback_int63" (fun (n : int) ->
    add (get_state ()) (Constr.mkInt (Uint63.of_int n)));
  Callback.register "certirocq_readback_float64" (fun (d : float) ->
    add (get_state ()) (Constr.mkFloat (Float64.of_float d)));
  Callback.register "certirocq_readback_string" (fun (s : string) ->
    match Pstring.of_string s with
    | Some s -> add (get_state ()) (Constr.mkString s)
    | None -> error (str "a string of " ++ int (String.length s) ++
                str " bytes is longer than primitive strings can be."));
  Callback.register "certirocq_readback_value" (fun (v : Obj.t) (ty : int) ->
    let st = get_state () in add st (st.read_value v (get st ty)));
  Callback.register "certirocq_readback_error" (fun (s : string) -> error (str s))

let with_readback env ~read_value f =
  match !current with
  | Some _ -> f ()
  | None ->
    (* Registered again each time: each plugin has its own copy of this module *)
    register_callbacks ();
    current := Some { env; terms = [||]; count = 0; globals = Hashtbl.create 17; read_value };
    Fun.protect ~finally:(fun () -> current := None) f

let read_with env sigma ~name (f : Obj.t -> int) (v : Obj.t) (ty : Constr.t) : Constr.t =
  let st = get_state () in
  let c = get st (f v) in
  (try ignore (Typing.check env sigma (EConstr.of_constr c) (EConstr.of_constr ty))
   with e when CErrors.noncritical e ->
     error (str "the readback function " ++ str name ++ str " gives the term" ++ fnl () ++
       str "  " ++ Printer.pr_lconstr_env env sigma c ++ fnl () ++
       str "which does not have type " ++ Printer.pr_lconstr_env env sigma ty ++ str "."));
  c
