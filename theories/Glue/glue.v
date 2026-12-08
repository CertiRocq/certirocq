Require Import Common.Pipeline_utils.

From Stdlib Require Import ZArith.ZArith
               Program.Basics
               Strings.String
               Lists.List.
Require Import List_util.

Require Import ExtLib.Structures.Monads
               ExtLib.Data.Monads.OptionMonad.

From MetaRocq.Common Require Import BasicAst.
Require MetaRocq.Template.All.

Require Import compcert.common.AST
               compcert.common.Errors
               compcert.lib.Integers
               compcert.cfrontend.Cop
               compcert.cfrontend.Ctypes
               compcert.cfrontend.Clight
               compcert.common.Values
               compcert.export.Clightdefs.

Require Import LambdaANF.term
               LambdaANF.identifiers
               LambdaANF.cps_show
               compM
               glue_utils.

From MetaRocq.Utils Require Import bytestring MRString.
From MetaRocq.Erasure Require EProgram.

Notation Tcons := cons.
Notation Tnil := nil.
Notation typelist := (list type).

Import MonadNotation ListNotations.
Open Scope monad_scope.
Local Open Scope bs_scope.

Definition val : type := talignas (if Archi.ptr64 then 3%N else 2%N) (tptr tvoid).
Definition uval := if Archi.ptr64 then ulongTy else uintTy.
Definition argvTy : type := tptr val.

Notation "'Field(' t ',' n ')'" :=
  ( *(add t (c_int n%Z val))) (at level 36). (* what is the type of int being added? *)

Fixpoint make_constrAsgn' (argv:ident) (argList:list (ident * type)) (n:nat) :=
  match argList with
  | nil => Sskip
  | (id, ty)::argList' =>
    let s' := make_constrAsgn' argv argList' (S n) in
    (Sassign (Field(var argv, Z.of_nat n)) (Etempvar id ty) ;;; s')
  end.

Definition make_constrAsgn (argv:ident) (argList:list (ident * type)) :=
    make_constrAsgn' argv argList 1.

(* An enumeration of L1 types.
   This is separate from the [ind_tag] values generated in LambdaANF.
   These are generated only for gluing purposes.
   There is no good reason for this, except for easier plumbing. *)
Definition ind_L1_tag : Type := positive.
Definition ind_L1_env : Type := M.t ty_info.

(* A Clight ident and a Clight type packed together *)
Definition def_info : Type := positive * type.

Section Helpers.
  Record closure_bundle (A : Type) : Type :=
    Build_closure_bundle
      { closure_type : A
      ; func_info : A
      ; env_info : A
      }.

  Record stack_frame_bundle (A : Type) : Type :=
    Build_stack_frame_bundle
      { stack_frame_type : A
      ; next_info : A
      ; root_info : A
      ; prev_info : A
      }.

  Record thread_info_bundle (A : Type) : Type :=
    Build_thread_info_bundle
      { thread_info_type : A
      ; alloc_info : A
      ; limit_info : A
      ; heap_info : A
      ; args_info : A
      ; fp_info : A
      ; nalloc_info : A
      }.

  Record toolbox_info : Type :=
    Build_toolbox_info
      { is_ptr_info : def_info
      ; get_unboxed_ordinal_info : def_info
      ; get_boxed_ordinal_info : def_info
      ; get_args_info : def_info
      ; thread_info_info : thread_info_bundle ident
      ; closure_info : closure_bundle ident
      ; stack_frame_info : stack_frame_bundle ident
      ; halt_clo_info : def_info
      }.

End Helpers.

(* A state monad for the glue code generation *)
Section GState.

  Record gstate_data : Type :=
    Build_gstate_data
      { gstate_gensym : ident
      ; gstate_ienv   : ind_L1_env
      ; gstate_nenv   : name_env
      ; gstate_log    : list string
      }.

  Definition glueM : Type -> Type := compM Options gstate_data.

  Definition gets {A : Type} (f : gstate_data -> A) : glueM A :=
    s <- get ;; ret (f s).

  Variant backend := ANF | CPS.
  Definition get_backend : glueM backend :=
    opts <- ask ;;
    ret (if direct opts then ANF else CPS).

  (* generate fresh [ident] and record it to the [name_env]
     with the given [string] *)
  Definition gensym (s : string) : glueM ident :=
    '(Build_gstate_data n ienv nenv log) <- get ;;
    let nenv := M.set n (nNamed s) nenv in
    put (Build_gstate_data ((n+1)%positive) ienv nenv log) ;;
    ret n.

  Definition get_ind_L1_env (k : ind_L1_tag) : glueM (option ty_info) :=
    ienv <- gets gstate_ienv ;;
    ret (M.get k ienv).

  Definition put_ind_L1_env (ienv : ind_L1_env) : glueM unit :=
    '(Build_gstate_data n _ nenv log) <- get ;;
    put (Build_gstate_data n ienv nenv log).

  (* logs are appended to the list and the list is reversed
     at the end to keep them in chronological order *)
  Definition log (s : string) : glueM unit :=
    '(Build_gstate_data n ienv nenv log) <- get ;;
    put (Build_gstate_data n ienv nenv (s :: log)).

End GState.

Section Externs.

  (* Converts Coq string to Clight array *)
  Fixpoint string_as_array (s : string) : list init_data :=
    match s with
    | String.EmptyString => Init_int8 Int.zero :: nil
    | String.String c s' =>
        Init_int8 (Int.repr (Z.of_N (Byte.to_N c))) :: string_as_array s'
    end.

  Definition get_unboxed_ordinal : glueM def :=
    gname <- gensym "get_unboxed_ordinal" ;;
    _v <- gensym "v" ;;
    ret (gname,
         Gfun (Internal
                 {| fn_return := uval
                  ; fn_callconv := cc_default
                  ; fn_params := (_v, val) :: nil
                  ; fn_vars := nil
                  ; fn_temps := nil
                  ; fn_body := (Sreturn (Some
                                 (Ebinop Oshr (Ecast (var _v) uval)
                                              (make_cint 1 val) val)))
                  |})).

  Definition get_boxed_ordinal : glueM def :=
    gname <- gensym "get_boxed_ordinal" ;;
    _v <- gensym "v" ;;
    ret (gname,
         Gfun (Internal
                 {| fn_return := uval
                  ; fn_callconv := cc_default
                  ; fn_params := (_v, val) :: nil
                  ; fn_vars := nil
                  ; fn_temps := nil
                  ; fn_body :=
                      (Sreturn (Some
                        (Ebinop Oand
                          (Ecast (Field(Ecast (var _v) (tptr uval), -1)) uval)
                          (make_cint 255 val) val)))
                  |})).

  Definition get_args : glueM def :=
    gname <- gensym "get_args" ;;
    _v <- gensym "v" ;;
    ret (gname,
         Gfun (Internal
                 {| fn_return := tptr val
                  ; fn_callconv := cc_default
                  ; fn_params := (_v, val) :: nil
                  ; fn_vars := nil
                  ; fn_temps := nil
                  ; fn_body :=
                      (Sreturn (Some (Ecast (var _v) (tptr val))))
                  |})).

  Definition make_externs : glueM (composite_definitions * defs * toolbox_info) :=
    _is_ptr <- gensym "is_ptr" ;;
    '(_guo, def_guo) <- get_unboxed_ordinal ;;
    '(_gbo, def_gbo) <- get_boxed_ordinal ;;
    '(_get_args, def_get_args) <- get_args ;;

    _thread_info <- gensym "thread_info" ;;
    _alloc <- gensym "alloc";;
    _limit <- gensym "limit";;
    _heap <- gensym "heap";;
    _args <- gensym "args";;
    _fp <- gensym "fp";;
    _nalloc <- gensym "nalloc";;

    _closure <- gensym "closure" ;;
    _func <- gensym "func" ;;
    _env <- gensym "env" ;;

    _stack_frame <- gensym "stack_frame" ;;
    _next <- gensym "next" ;;
    _root <- gensym "root" ;;
    _prev <- gensym "prev" ;;

    _halt_clo <- gensym "halt_clo" ;;
    let ty_halt_clo := Tstruct _closure noattr in

    let tinfo : thread_info_bundle ident :=
        {| thread_info_type := _thread_info
         ; alloc_info := _alloc
         ; limit_info := _limit
         ; heap_info := _heap
         ; args_info := _args
         ; fp_info := _fp
         ; nalloc_info := _nalloc
         |} in
    let closure : closure_bundle ident :=
        {| closure_type := _closure
         ; func_info := _func
         ; env_info := _env
         |} in
    let stack_frame : stack_frame_bundle ident :=
      {| stack_frame_type := _stack_frame
       ; next_info := _next
       ; root_info := _root
       ; prev_info := _prev
       |} in
    opts <- ask ;;
    let closure_args := firstn (S (c_args opts))
      ((tptr (Tstruct _thread_info noattr)) :: val :: val :: nil) in
    backend <- get_backend ;;
    let comp :=
      match backend with
      | ANF =>
        Composite _closure Struct
         (Member_plain _func
                      (tptr (Tfunction closure_args val cc_default)) ::
          Member_plain _env val :: nil) noattr ::
        (* Composite _stack_frame Struct *)
        (*  (Member_plain _next (tptr val) :: *)
        (*   Member_plain _root (tptr val) :: *)
        (*   Member_plain _prev (tptr (Tstruct _stack_frame noattr)) :: nil) noattr :: *)
        (* Composite _thread_info Struct *)
        (*  (Member_plain _alloc (tptr val) :: *)
        (*   Member_plain _limit (tptr val) :: *)
        (*   Member_plain _heap (tptr (Tstruct _heap noattr)) :: *)
        (*   Member_plain _args (Tarray val max_args noattr) :: *)
        (*   Member_plain _fp (tptr (Tstruct _stack_frame noattr)) :: *)
        (*   Member_plain _nalloc tulong :: nil) noattr :: *)
          nil
      | CPS =>
        Composite _closure Struct
         (Member_plain _func
                      (tptr (Tfunction closure_args Tvoid cc_default)) ::
          Member_plain _env val :: nil) noattr ::
        (* Composite _thread_info Struct *)
        (*  (Member_plain _alloc (tptr val) :: *)
        (*   Member_plain _limit (tptr val) :: *)
        (*   Member_plain _heap (tptr (Tstruct _heap noattr)) :: *)
        (*   Member_plain _args (Tarray val max_args noattr) :: nil) noattr :: *)
          nil
      end in
    let toolbox :=
        {| is_ptr_info :=
              (_is_ptr, Tfunction (Tcons val Tnil) tint cc_default)
         ; get_unboxed_ordinal_info :=
              (_guo, Tfunction (Tcons val Tnil) tuint cc_default)
         ; get_boxed_ordinal_info :=
              (_gbo, Tfunction (Tcons val Tnil) tuint cc_default)
         ; get_args_info :=
              (_get_args, Tfunction (Tcons val Tnil) (tptr val) cc_default)
         ; thread_info_info := tinfo
         ; stack_frame_info := stack_frame
         ; closure_info := closure
         ; halt_clo_info := (_halt_clo, ty_halt_clo)
         |} in
    let dfs :=
      (       (_is_ptr,
         Gfun (External (EF_external "is_ptr"
                          (mksignature (val_typ :: nil) Xvoid cc_default))
                        (Tcons val Tnil)
                        tint cc_default)) ::
       (_guo, def_guo) ::
       (_gbo, def_gbo) ::
       (_get_args, def_get_args) ::
       nil)%list in
    ret (comp, dfs, toolbox).

End Externs.

Section L1Types.

  (* takes an inductive type declaration and returns
     the qualifying prefix for the name and the type definition *)
  Definition extract_mut_ind
            (name : kername)
            (g : Ast.Env.global_decl)
            : option (modpath * Ast.Env.mutual_inductive_body) :=
    match g with
    | Ast.Env.InductiveDecl body => Some (fst name, body)
    | _ => None
    end.

  (* The constructors of the inductive [ind] in the order of the compiled program: the
     mapping of the inductives given with [CertiRocq Extract Inductives] (e.g. bool's,
     [ 1 0 ], which swaps true and false) reorders them, as the erasure does, and the
     ordinals of the constructors in C follow that order. [lookup_ctor_tags] and
     [reorder_list] are [lookup_inductive_assoc] and [reorder_list] of MetaRocq's
     EReorderCstrs, which the glue does not require: its extraction would then refer
     to modules that the plugins do not extract. *)
  Fixpoint lookup_ctor_tags (mapping : EProgram.inductives_mapping) (ind : inductive)
           : option (list nat) :=
    match mapping with
    | nil => None
    | (ind', (_, tags)) :: mapping' =>
      if eq_inductive ind ind' then Some tags else lookup_ctor_tags mapping' ind
    end.

  (* The elements of [l] at the indices [tags], or [l] if one is missing *)
  Definition reorder_list {A} (tags : list nat) (l : list A) : list A :=
    let fix aux tags :=
      match tags with
      | nil => Some nil
      | t :: tags' =>
        match nth_error l t, aux tags' with
        | Some x, Some l' => Some (x :: l')
        | _, _ => None
        end
      end in
    match aux tags with
    | Some l' => l'
    | None => l
    end.

  Definition ctors_in_order (mapping : EProgram.inductives_mapping) (ind : inductive)
             (ctors : list Ast.Env.constructor_body) : list Ast.Env.constructor_body :=
    match lookup_ctor_tags mapping ind with
    | None => ctors
    | Some tags => reorder_list tags ctors
    end.

  Fixpoint get_single_types
           (mapping : EProgram.inductives_mapping)
           (gs : Ast.Env.global_declarations)
           : list ty_info :=
    match gs with
    | nil => nil
    | (name, g) :: gs' =>
      match extract_mut_ind name g with
      | Some (qual_pre, b) =>
          (* This relies on the assumption that mutually recursive types
             must exist in the same namespace. So if we only have one of them
             fully qualified, then we can apply the same qualification to
             the other types in the mut rec type declaration.
             Type names in one_inductive_body are NOT qualified,
             which makes them globally nonunique. *)
        let tys := map (fun '(i, o) =>
                          {| ty_name := (qual_pre, Ast.Env.ind_name o)%bs
                           ; ty_body := o
                           ; ty_inductive :=
                               {| inductive_mind := name ; inductive_ind := i |}
                           ; ty_ctors :=
                               ctors_in_order mapping
                                 {| inductive_mind := name ; inductive_ind := i |}
                                 (Ast.Env.ind_ctors o)
                           |}) (enumerate_nat (Ast.Env.ind_bodies b)) in
          tys ++ get_single_types mapping gs'
      | None => get_single_types mapping gs'
      end
    end.

  (* Generates the initial ind_L1_env *)
  Definition propagate_types
             (gs : Ast.Env.global_declarations)
             : glueM (list (ind_L1_tag * ty_info)) :=
    opts <- ask ;;
    let singles := get_single_types (inductives_mapping opts) gs in
    let res := enumerate_pos singles in
    let ienv : ind_L1_env := set_list res (M.empty _) in
    put_ind_L1_env ienv ;;
    ret res.

  (* Checks is the type in question is of sort [Prop]. *)
  Definition is_prop_type (info : ty_info) : bool :=
    let fix check_last (e : Ast.term) : bool :=
        match e with
          | Ast.tProd _ _ e' => check_last e'
          | Ast.tUniv u =>
              MetaRocq.Common.Universes.Universe.is_prop u
          | _ => false
        end
    in check_last (Ast.Env.ind_type (ty_body info)).

  (* Takes in a list of types and removes the ones that are of sort [Prop].
     [Set] and [Type] are fine. CertiRocq erases [Prop]s early on,
     so no glue code is needed for those types. *)
  Fixpoint filter_prop_types
           (l : list (ind_L1_tag * ty_info)) : glueM (list (ind_L1_tag * ty_info)) :=
    match l with
    | nil => ret nil
    | (itag, info) :: xs =>
      if is_prop_type info
      then
        log ("Skipping type of sort Prop: " ++ string_of_kername (ty_name info)) ;;
        filter_prop_types xs
      else
        log ("Including type: " ++ string_of_kername (ty_name info)) ;;
        rest <- filter_prop_types xs ;;
        ret ((itag, info) :: rest)
    end.

End L1Types.

Section CtorArrays.

  (* Pad a list by adding zeros to the end, to reach a list length of n. *)
  Definition pad_char_init (l : list init_data) (n : nat) : list init_data :=
    l ++ List.repeat (Init_int8 Int.zero) (n - (length l)).

  Fixpoint normalized_names_array
           (ctors : list Ast.Env.constructor_body)
           (n : nat) : nat * list init_data :=
    match ctors with
    | nil => (n, Init_space 0 :: nil)
             (* This may cause a warning in some C compilers.
                This is a hacky solution for that for now. *)
    | ctor :: ctors' =>
        let s := ctor.(Ast.Env.cstr_name) in
        let (max_len, init_l) :=
          normalized_names_array ctors' (max n (String.length s + 1)) in
        let i := pad_char_init (string_as_array s) max_len in
        (max_len, (i ++ init_l)%list)
    end.

  Definition make_name_array
             (kn : kername)
             (ctors : list Ast.Env.constructor_body)
             : glueM def :=
    let (max_len, init_l) := normalized_names_array ctors 1 in
    let ty := tarray (tarray tschar (Z.of_nat max_len))
                     (Z.of_nat (length ctors)) in
    nname <- gensym ("names_of_" ++ sanitize_qualified kn) ;;
    ret (nname, Gvar (mkglobvar ty init_l true false)).

  Fixpoint make_name_arrays
           (tys : list (ind_L1_tag * ty_info))
           : glueM defs :=
    match tys with
    | nil => ret nil
    | (tag, {| ty_name := kn; ty_ctors := ctors |}) :: tys' =>
        rest <- make_name_arrays tys' ;;
        def <- make_name_array kn ctors ;;
        ret (def :: rest)
    end.

End CtorArrays.

(* Match EUnboxing.unboxable in the compilation pipeline: a type with exactly
   one unary constructor is represented by its payload. Its constructor is the
   identity, and its tag is independent of the payload. *)
Definition has_unboxed_constructor (ctors : list Ast.Env.constructor_body) : bool :=
  match ctors with
  | ctor :: nil => Nat.eqb ctor.(Ast.Env.cstr_arity) 1
  | _ => false
  end.

(* Explicit C-level unboxing preserves blocks for pointer payloads, but uses
   integer payloads directly. Registrations use the unqualified inductive and
   constructor names, as in Codegen.toplevel.unboxed_tags. *)
Definition registered_unboxed_tag (kn : kername)
           (ctors : list Ast.Env.constructor_body) : glueM (option nat) :=
  opts <- ask ;;
  let registered := List.filter
    (fun '(_, ctor) => List.existsb
      (fun '(ind, name) => andb (String.eqb ind (snd kn))
           (String.eqb name ctor.(Ast.Env.cstr_name)))
      (unboxed_ctors opts)) (enumerate_nat ctors) in
  match registered with
  | nil => ret None
  | (tag, ctor) :: nil =>
    if andb (Nat.eqb ctor.(Ast.Env.cstr_arity) 1)
       (List.forallb (fun c => negb (Nat.eqb c.(Ast.Env.cstr_arity) 0)) ctors)
    then ret (Some tag)
    else failwith ("Glue: an unboxed constructor must be unary and its type must have no constant constructors: " ++ string_of_kername kn)
  | _ => failwith ("Glue: a type cannot have several unboxed constructors: " ++ string_of_kername kn)
  end.

Section CtorEnumTag.
  Variable toolbox : toolbox_info.

  Fixpoint match_ordinals_with_tag
           (ctors : list Ast.Env.constructor_body)
           (boxed unboxed total : nat)
           : list (nat * nat) * list (nat * nat) :=
    match ctors with
    | nil => (nil, nil)
    | ctor :: ctors' =>
        if unbox_check ctor
        then
          let (bs, us) := match_ordinals_with_tag ctors' boxed (S unboxed) (S total) in
          (bs, (unboxed, total) :: us)
        else
          let (bs, us) := match_ordinals_with_tag ctors' (S boxed) unboxed (S total) in
          ((boxed, total) :: bs, us)
    end.

  Fixpoint matches_to_LS
           (pairs : list (nat * nat)) : labeled_statements :=
    match pairs with
    | nil => LSnil
    | (ordinal, tag) :: pairs' =>
      LScons (Some (Z.of_nat ordinal))
             (Sreturn (Some (Econst_int (Int.repr (Z.of_nat tag)) uval)))
             (matches_to_LS pairs')
    end.

  Fixpoint get_enum_tag_from_types
          (tys : list (ind_L1_tag * ty_info))
          : glueM defs :=
    match tys with
    | nil => ret nil
    | (itag, {| ty_name := kn ; ty_ctors := ctors |}) :: tys' =>
        _b <- gensym "b" ;;
        _t <- gensym "t" ;;
        _v <- gensym "v" ;;
        let (_is_ptr, ty_is_ptr) := is_ptr_info toolbox in
        let (_guo, ty_guo) := get_unboxed_ordinal_info toolbox in
        let (_gbo, ty_gbo) := get_boxed_ordinal_info toolbox in
        registered <- registered_unboxed_tag kn ctors ;;
        let (boxed, unboxed) := match_ordinals_with_tag ctors 0 0 0 in
        let (vars, body) := if has_unboxed_constructor ctors then
          (nil, Sreturn (Some (c_int 0 uval)))
        else match boxed, unboxed with
          | nil, nil => (* if there are no constructors, just return 0 *)
             (nil, Sreturn (Some (Econst_int (Int.repr 0) uval)))
          | nil, _ => (* if all ctors are unboxed, then just call get_unboxed_ordinal *)
             ((_t, uval) :: nil,
              Scall (Some _t) (Evar _guo ty_guo) (Etempvar _v val :: nil) ;;;
              Sreturn (Some (Etempvar _t uval)))
          | _, nil =>
            let boxed_body :=
              Scall (Some _t) (Evar _gbo ty_gbo) (Etempvar _v val :: nil) ;;;
              Sreturn (Some (Etempvar _t uval)) in
            match registered with
            | None => ((_t, uval) :: nil, boxed_body)
            | Some tag =>
              ((_b, tbool) :: (_t, uval) :: nil,
               Scall (Some _b) (Evar _is_ptr ty_is_ptr) (Etempvar _v val :: nil) ;;;
               Sifthenelse (Etempvar _b tbool) boxed_body
                 (Sreturn (Some (c_int (Z.of_nat tag) uval))))
            end
          | _, _ => (* if there are boxed and unboxed constructors, then if and switch *)
            let body :=
              Scall (Some _b) (Evar _is_ptr ty_is_ptr) (Etempvar _v val :: nil) ;;;
              Sifthenelse
                (Etempvar _b tbool)
                (Scall (Some _t) (Evar _gbo ty_gbo) (Etempvar _v val :: nil) ;;;
                Sswitch (Etempvar _t uval) (matches_to_LS boxed))
                (Scall (Some _t) (Evar _guo ty_guo) (Etempvar _v val :: nil) ;;;
                Sswitch (Etempvar _t uval) (matches_to_LS unboxed))
            in ((_b, tbool) :: (_t, uval) :: nil, body)
          end in
        gname <- gensym ("get_" ++ sanitize_qualified kn ++ "_tag") ;;
        let f := (gname,
                  Gfun (Internal
                         {| fn_return := uval
                          ; fn_callconv := cc_default
                          ; fn_params := (_v, val) :: nil
                          ; fn_vars := nil
                          ; fn_temps := vars
                          ; fn_body := body
                          |})) in
        rest <- get_enum_tag_from_types tys' ;;
        ret (f :: rest)
    end.

End CtorEnumTag.

Section CConstructors.

  Fixpoint make_arg_list'
           (n : nat) : glueM (list (ident * type)) :=
    match n with
    | O => ret nil
    | S n' =>
        new_id <- gensym ("arg" ++ MRString.string_of_nat n')%bs ;;
        rest_id <- make_arg_list' n' ;;
        ret ((new_id, val) :: rest_id)
    end.

  Definition make_arg_list
             (n : nat) : glueM (list (ident * type)) :=
    rest <- make_arg_list' n ;;
    ret (rev rest).


  Variable toolbox : toolbox_info.
  Let _thread_info : ident := thread_info_type _ (thread_info_info toolbox).
  Let _alloc : ident := alloc_info _ (thread_info_info toolbox).

  Fixpoint constructors_from_ctors
          (name_ty : kername) (* like bool or nat *)
          (ctors : list ctor_info) (* name, arity, ordinal *)
          : glueM defs :=
    let make_name (cname : string) : string :=
      ("make_" ++ sanitize_qualified name_ty ++ "_" ++ cname)%bs in
    match ctors with
    | nil => ret nil
    | (* Unboxed *) {| ctor_name := cname ; ctor_arity := O ; ctor_ordinal := ord |} :: ctors =>
        constr_fun_id <- gensym (make_name cname) ;;
        let body :=
          Sreturn (Some (Ecast (Econst_int (Int.repr (Z.add (Z.shiftl (Z.of_nat ord) 1) 1)) val) val)) in
        let f := (constr_fun_id,
                  Gfun (Internal
                          {| fn_return := val
                           ; fn_callconv := cc_default
                           ; fn_params := nil
                           ; fn_vars := nil
                           ; fn_temps := nil
                           ; fn_body := body
                           |})) in
        rest <- constructors_from_ctors name_ty ctors ;;
        ret (f :: rest)
    | (* Boxed *) {| ctor_name := cname ; ctor_arity := ar ; ctor_ordinal := ord |} :: ctors =>
        (* We generate two different kind of constructors,
           one that takes an address to write to,
           and one that writes to the GC heap. *)

        (* 1st kind of constructor: takes address *)
        constr_fun_id <- gensym (make_name cname) ;;
        argv_ident <- gensym "argv" ;;
        arg_list <- make_arg_list ar ;;
        let asgn_s := make_constrAsgn argv_ident arg_list in
        let header := c_int ((Z.shiftl (Z.of_nat ar) 10) + (Z.of_nat ord)) val in
        let body :=
            Sassign (Field(var argv_ident, 0%Z)) ([val] header) ;;;
            asgn_s ;;;
            Sreturn (Some (Ecast (add (Etempvar argv_ident argvTy) (c_int 1%Z val)) val)) in

        let f := (constr_fun_id,
                  Gfun (Internal
                          {| fn_return := val
                           ; fn_callconv := cc_default
                           ; fn_params := arg_list ++ ((argv_ident, argvTy) :: nil)
                           ; fn_vars := nil
                           ; fn_temps := nil
                           ; fn_body := body
                           |})) in

        (* 2nd kind of constructor: writes to GC heap *)
        constr_fun_id <- gensym ("alloc_" ++ make_name cname) ;;
        _tinfo <- gensym "tinfo" ;;
        (* tinfo->alloc *)
        let alloc_expr :=
            (Efield (Ederef (Etempvar _tinfo (threadInf _thread_info))
                            (threadStructInf _thread_info))
                    _alloc (tptr val)) in
        (* e += n; *)
        let self_incr (e : expr) (n : Z) :=
            Sassign e (add e (c_int n val)) in
        (* tinfo->alloc += n; *)
        let alloc_incr (n : Z) :=
            self_incr alloc_expr n in

        let body :=
            Sassign (Etempvar argv_ident argvTy) alloc_expr ;;;
            Sassign (Field(var argv_ident, 0%Z)) header ;;;
            asgn_s ;;;
            alloc_incr (Z.of_nat (S ar)) ;;;
            Sreturn (Some (Ecast (add (Etempvar argv_ident argvTy) (c_int 1%Z val)) val)) in

        let g := (constr_fun_id,
                  Gfun (Internal
                          {| fn_return := val
                           ; fn_callconv := cc_default
                           ; fn_params := ((_tinfo, threadInf _thread_info) :: nil)
                                          ++ arg_list
                           ; fn_vars := nil
                           ; fn_temps := ((argv_ident, argvTy) :: nil)
                           ; fn_body := body
                           |})) in

        rest <- constructors_from_ctors name_ty ctors ;;
        ret (f :: g :: rest)
    end.

  (* Keep both constructor signatures, but neither writes to the supplied
     storage nor advances the heap allocation pointer. *)
  Definition unboxed_constructor (name_ty : kername) (ctor : ctor_info) : glueM defs :=
    let name := "make_" ++ sanitize_qualified name_ty ++ "_" ++ ctor_name ctor in
    arg <- gensym "arg" ;;
    argv <- gensym "argv" ;;
    tinfo <- gensym "tinfo" ;;
    make <- gensym name ;;
    alloc_make <- gensym ("alloc_" ++ name) ;;
    let identity params :=
      Gfun (Internal
        {| fn_return := val
         ; fn_callconv := cc_default
         ; fn_params := params
         ; fn_vars := nil
         ; fn_temps := nil
         ; fn_body := Sreturn (Some (Etempvar arg val))
         |}) in
    ret ((make, identity ((arg, val) :: (argv, argvTy) :: nil)) ::
         (alloc_make, identity ((tinfo, threadInf _thread_info) :: (arg, val) :: nil)) :: nil).

  Fixpoint constructors_for_tys
          (tys : list (ind_L1_tag * ty_info))
          : glueM defs :=
    match tys with
      | nil => ret nil
      | (itag, {| ty_name := kn ; ty_body := ty |}) :: tys' =>
          nameM <- get_ind_L1_env itag ;;
          match nameM with
          | None => constructors_for_tys tys'
          | Some info =>
              s' <- match process_ctors (ty_ctors info) with
                    | ctor :: nil =>
                      if has_unboxed_constructor (ty_ctors info)
                      then unboxed_constructor (ty_name info) ctor
                      else constructors_from_ctors (ty_name info) (ctor :: nil)
                    | ctors => constructors_from_ctors (ty_name info) ctors
                    end ;;
              rest <- constructors_for_tys tys' ;;
              ret (app s' rest)
          end
    end.

End CConstructors.

Section FunctionCalls.
  (* Glue code for function calls, adapted by Kathrin Stark from
     Olivier Savary Belanger's work with different number of parameters *)

  Variable toolbox : toolbox_info.
  (* Variable opts : Options. *)
  Let _thread_info : ident := thread_info_type _ (thread_info_info toolbox).
  Let _args : ident := args_info _ (thread_info_info toolbox).
  Let _closure : ident := closure_type _ (closure_info toolbox).
  Let _cfunc : ident := func_info _ (closure_info toolbox).
  Let _cenv : ident := env_info _ (closure_info toolbox).
  (* Let c_args : nat := c_args opts. *)

  (* Notations, from OSB *)
  Notation " a '::=' b " := (Sset a b) (at level 50).
  Notation "'funVar' x" := (Evar x (funTy _thread_info)) (at level 20).

  (* Definition of halt and halt_clo.
      Generate a function equivalent to halt, receives a tinfo and
      - for c_args = 1 the environment,
      - for c_args >= 2 the environment and the result.
      Hence, if c_args >= 2 we additionally have to put
      the result into *tinfo.args[1]. *)
  Definition make_halt : glueM defs :=
    opts <- ask ;;
    let c_args : nat := c_args opts in
    _env <- gensym "env" ;;
    _arg <- gensym "arg" ;;
    _tinfo <- gensym "tinfo" ;;
    _halt <- gensym "halt" ;;
    let '(_halt_clo, ty_halt_clo) := halt_clo_info toolbox in
    let argsExpr := Efield (tinfd _thread_info _tinfo) _args valPtr in (* TODO: Duplication? *)
    let args_halt := (_tinfo, (threadInf _thread_info)) ::
                     (_env, val) ::
                     (_arg, val) :: nil in
    let halt_stm := if 2 <=? c_args
                    then Sassign (Field(argsExpr, Z.of_nat 1)) (Etempvar _arg val);;; Sreturn None
                    else (Sreturn None) in
    backend <- get_backend ;;
    ret (match backend with
         | ANF => nil
         | CPS =>
            (_halt,
              Gfun (Internal (mkfunction Tvoid cc_default
                                        (firstn (S c_args) args_halt)
                                        nil nil halt_stm))) ::
            (_halt_clo,
              Gvar (mkglobvar ty_halt_clo
                              ((Init_addrof _halt Ptrofs.zero) :: Init_int 1 :: nil)
                              true false)) :: nil
         end).

  (* Function calls.

    For the CPS backend: (written by Kathrin)
    What to push in the argument array depends on c_args:
    If c_args = 0, then environment, the halting closure,
                    and the (single) argument have to be put into
                    arg[0], arg[1], and arg[2] respectively.
    If c_args = 1, as before but omit the environment and hand it over directly.
    If c_args = 2, as before but omit the environment and the halting closure.
    If c_args >= 3, no elements have to be put into the argument array.
    Call function with respective arguments.

    For the ANF backend: (added by Joomy)
    This is just tentative.
    It does the same except it doesn't assign/pass the halting closure.
    It probably needs to do something with stack frames at some point,
    we leave that as TODO for now.
    This version works for some examples in ANF but it's not extensively tested.

    It may also be a good idea to separate the ANF call function entirely.
    Maybe a separate call_anf function in C or
    a separate make_call_anf function in the glue code generator.
  *)

  Definition make_call : glueM def :=
    opts <- ask ;;
    let c_args : nat := c_args opts in
    let backend := if direct opts then ANF else CPS in

    _clo <- gensym "clo" ;;
    _f <- gensym "f" ;;
    _env <- gensym "envi" ;;
    _arg <- gensym "arg" ;;
    _tinfo <- gensym "tinfo";;
    _tmp <- gensym "tmp";;
    let '(_halt_clo, ty_halt_clo) := halt_clo_info toolbox in

    let argsExpr := Efield (tinfd _thread_info _tinfo) _args valPtr in

    let closExpr := Etempvar _clo valPtr in
    let fargs_anf := tinf _thread_info _tinfo ::
                     Etempvar _env val ::
                     Etempvar _arg val :: nil in
    let fargs_cps := tinf _thread_info _tinfo ::
                     Etempvar _env val ::
                     Ecast (Eaddrof (Evar _halt_clo ty_halt_clo) (tptr ty_halt_clo)) val ::
                     Etempvar _arg val :: nil in
    let fargs := match backend with ANF => fargs_anf | CPS => fargs_cps end in
    let forcelist_anf :=
        nth c_args ((* if c_args = 0 *) Tnil ::
                    (* if c_args = 1 *) Tcons val Tnil :: nil)
            (* else *) (Tcons val (Tcons val Tnil)) in
    let forcelist_cps :=
        nth c_args ((* if c_args = 0 *) Tnil ::
                    (* if c_args = 1 *) Tcons val Tnil ::
                    (* if c_args = 2 *) Tcons val (Tcons val Tnil) :: nil)
            (* else *) (Tcons val (Tcons val (Tcons val Tnil))) in
    let forcelist := match backend with ANF => forcelist_anf | CPS => forcelist_cps end in
    let ret_ty :=
      match backend with
      | ANF =>
        Tpointer (Tfunction (Tcons (threadInf _thread_info) forcelist)
                            val cc_default) noattr
      | CPS =>
        Tpointer (Tfunction (Tcons (threadInf _thread_info) forcelist)
                            Tvoid cc_default) noattr
      end in
    let deref_cast_clo :=
      Ederef (Ecast closExpr (Tpointer (Tstruct _closure noattr) noattr))
             (Tstruct _closure noattr) in
    let body :=
      _f ::= Ecast (Efield deref_cast_clo _cfunc ret_ty) val ;;;
      _env ::= Efield deref_cast_clo _cenv val ;;;
      multiple (skipn c_args
                (* if c_args is 0 don't skip any, if it's 1 skip the first one and so on *)
                 match backend with
                 | ANF =>
                    (Sassign (Field(argsExpr, Z.of_nat 0)) (Etempvar _env val) ::
                     Sassign (Field(argsExpr, Z.of_nat 1)) (Etempvar _arg val) :: nil)
                 | CPS =>
                    (Sassign (Field(argsExpr, Z.of_nat 0)) (Etempvar _env val) ::
                     Sassign (Field(argsExpr, Z.of_nat 1)) (Ecast (Eaddrof (Evar _halt_clo ty_halt_clo) (tptr ty_halt_clo)) val) ::
                     Sassign (Field(argsExpr, Z.of_nat 2)) (Etempvar _arg val) :: nil)
                 end) ;;;
      match backend with
      | ANF =>
        Scall (Some _tmp) ([ret_ty] (var _f)) (firstn (S c_args) fargs) ;;;
        Sreturn (Some (Etempvar _tmp val))
      | CPS =>
        Scall None ([ret_ty] (var _f)) (firstn (S c_args) fargs) ;;;
        Sreturn (Some (Field(argsExpr, Z.of_nat 1)))
      end in

    let params := (_tinfo, (threadInf _thread_info)) ::
                  (_clo, val) ::
                  (_arg, val) :: nil in
    let vars := (_f, val) ::
                (_env, val) ::
                match backend with
                | ANF => (_tmp, val) :: nil
                | CPS => nil
                end in
    _call <- gensym "call" ;;
    ret (_call,
         Gfun (Internal
                 {| fn_return := val
                  ; fn_callconv := cc_default
                  ; fn_params := params
                  ; fn_vars := nil
                  ; fn_temps := vars
                  ; fn_body := body
                  |})).

End FunctionCalls.

(* Generates the header and the source programs *)
Definition make_glue_program
           (gs : Ast.Env.global_declarations)
           : glueM (option Clight.program * option Clight.program) :=
  '(composites, externs, toolbox) <- make_externs ;;
  singles <- (propagate_types >=> filter_prop_types) gs ;;
  name_defs <- make_name_arrays singles ;;
  ctor_defs <- constructors_for_tys toolbox singles ;;
  get_tag_defs <- get_enum_tag_from_types toolbox singles ;;
  halt_defs <- make_halt toolbox ;;
  call_def <- make_call toolbox ;;
  nenv <- gets gstate_nenv ;;
  let glob_defs := (externs ++ name_defs ++ ctor_defs ++ get_tag_defs ++
                   halt_defs ++ call_def :: nil)%list in
  let pi := map fst glob_defs in
  ret (mk_prog_opt nil (make_extern_decls nenv glob_defs true)
                   main_ident true,
       mk_prog_opt composites glob_defs
                   main_ident true).

(* The entry point for glue code generation *)
Definition generate_glue
           (opts : Options)
           (globs : Ast.Env.global_declarations) (* an L1 program *)
           : error (name_env * Clight.program * Clight.program * list string) :=
  let init : gstate_data :=
      {| gstate_gensym := 2%positive
       ; gstate_ienv   := M.empty _
       ; gstate_nenv   := M.empty _
       ; gstate_log    := nil
       |} in
  let '(err, st) := runState (make_glue_program (rev globs)) opts init in
  let nenv := gstate_nenv st in
  match err with
  | Err s => Err s
  | Ret (Some header, Some source) =>
    Ret (nenv (* the name environment to be passed to C generation *) ,
         header (* the header content *),
         source (* the source content *),
         rev (gstate_log st) (* logged messages *))
  | Ret _ => Err "No Clight program generated"
  end.
