(** * Typed decoding

    The decoding of the heap of a marshalled value as the kernel's values of Kernel.v:
    the table of opaque proofs ([dec_opaque_table]) and the library, with its
    declarations and modules ([dec_library]).

    The heaps of .vo files share much: their terms are hash-consed, and unfolding them
    as trees would make them up to thousands of times larger. Terms are decoded once
    for each pointer, by a memo table of the decoded terms, so that the decoded terms
    share the same subterms as the heap. So are delta resolvers: the substitutions of
    the opaque proofs share them, and they are as large as the modules they come from
    (those made by [Include]).

    The recursion is bounded by a fuel: in a heap without cycles, of [n] objects, no
    path is longer than [n]. *)

From Stdlib Require Import ZArith Lia List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal Kernel.
Import ListNotations.

Local Open Scope uint63_scope.

Notation "'let?' x := c 'in' f" := (match c with Some x => f | None => None end)
  (at level 200, x name, c at level 100, f at level 200).
Notation "'let?' ' p := c 'in' f" := (match c with Some p => f | _ => None end)
  (at level 200, p pattern, c at level 100, f at level 200).

(** ** The memo, and its state monad *)

Record memo := mkMemo { m_constr : tree constr; m_delta : tree delta_resolver }.

Definition empty_memo : memo := mkMemo Leaf Leaf.

Definition D (A : Type) : Type := memo -> option (A * memo).

Definition ret {A} (x : A) : D A := fun m => Some (x, m).
Definition fail {A} : D A := fun _ => None.
Definition bind {A B} (c : D A) (f : A -> D B) : D B :=
  fun m => match c m with Some (x, m) => f x m | None => None end.
Definition lift {A} (o : option A) : D A :=
  fun m => match o with Some x => Some (x, m) | None => None end.

Notation "'let*' x := c 'in' f" := (bind c (fun x => f))
  (at level 200, x name, c at level 100, f at level 200).
Notation "'let*' ' p := c 'in' f" := (bind c (fun x => match x with p => f end))
  (at level 200, p pattern, c at level 100, f at level 200).

(** The elements of a list, in order (tail-recursively) *)
Fixpoint mapM_aux {A B} (f : A -> D B) (l : list A) (acc : list B) : D (list B) :=
  match l with
  | [] => ret (rev acc)
  | x :: l => let* y := f x in mapM_aux f l (y :: acc)
  end.

Definition mapM {A B} (f : A -> D B) (l : list A) : D (list B) := mapM_aux f l [].

Fixpoint mapO_aux {A B} (f : A -> option B) (l : list A) (acc : list B) : option (list B) :=
  match l with
  | [] => Some (rev acc)
  | x :: l => let? y := f x in mapO_aux f l (y :: acc)
  end.

Definition mapO {A B} (f : A -> option B) (l : list A) : option (list B) := mapO_aux f l [].

Section Decode.

  Context (h : heap).

  (** ** OCaml's predefined types *)

  (** The tag and the fields of a block *)
  Definition block (d : data) : option (int * list data) :=
    match d with
    | DAtom tag => Some (tag, [])
    | DPtr p => match get h p with Some (OBlock tag fs) => Some (tag, fs) | _ => None end
    | DInt _ => None
    end.

  (** The fields of a block of tag [tag] *)
  Definition fields (tag : int) (d : data) : option (list data) :=
    let? '(t, fs) := block d in if t =? tag then Some fs else None.

  Definition dec_int (d : data) : option int :=
    match d with DInt i => Some i | _ => None end.

  (** A constant constructor among [n] *)
  Definition dec_enum (n : int) (d : data) : option int :=
    let? i := dec_int d in if i <? n then Some i else None.

  Definition dec_bool (d : data) : option bool :=
    let? i := dec_enum 2 d in Some (i =? 1).

  Definition dec_unit (d : data) : option unit :=
    let? i := dec_enum 1 d in Some tt.

  (** The chunks of a string, if it is not longer than primitive strings can be *)
  Fixpoint cat_chunks (ss : list string) (acc : string) : option string :=
    match ss with
    | [] => Some acc
    | s :: ss =>
      if length acc + length s <=? max_length then cat_chunks ss (cat acc s) else None
    end.

  Definition dec_string (d : data) : option string :=
    match d with
    | DPtr p => match get h p with Some (OString ss) => cat_chunks ss ""%pstring | _ => None end
    | _ => None
    end.

  Definition dec_option {A} (f : data -> option A) (d : data) : option (option A) :=
    match d with
    | DInt i => if i =? 0 then Some None else None
    | _ => let? fs := fields 0 d in
           match fs with [x] => let? y := f x in Some (Some y) | _ => None end
    end.

  Definition dec_pair {A B} (f : data -> option A) (g : data -> option B) (d : data) :
    option (A * B) :=
    let? fs := fields 0 d in
    match fs with [x; y] => let? a := f x in let? b := g y in Some (a, b) | _ => None end.

  Definition dec_array {A} (f : data -> option A) (d : data) : option (list A) :=
    let? fs := fields 0 d in mapO f fs.

  (** A list, of at most [fuel] elements *)
  Fixpoint dec_list_aux {A} (f : data -> option A) (fuel : nat) (d : data) (acc : list A) :
    option (list A) :=
    match d with
    | DInt i => if i =? 0 then Some (rev acc) else None
    | _ =>
      match fuel with
      | O => None
      | S fuel =>
        let? fs := fields 0 d in
        match fs with
        | [x; tl] => let? y := f x in dec_list_aux f fuel tl (y :: acc)
        | _ => None
        end
      end
    end.

  Definition dec_list {A} (f : data -> option A) (fuel : nat) (d : data) : option (list A) :=
    dec_list_aux f fuel d [].

  Fixpoint dec_set {A} (f : data -> option A) (fuel : nat) (d : data) : option (oset A) :=
    match d with
    | DInt i => if i =? 0 then Some SEmpty else None
    | _ =>
      match fuel with
      | O => None
      | S fuel =>
        let? fs := fields 0 d in
        match fs with
        | [l; v; r; _] =>
          let? l := dec_set f fuel l in let? v := f v in let? r := dec_set f fuel r in
          Some (SNode l v r)
        | _ => None
        end
      end
    end.

  Fixpoint dec_map {K V} (f : data -> option K) (g : data -> option V) (fuel : nat)
    (d : data) : option (omap K V) :=
    match d with
    | DInt i => if i =? 0 then Some MEmpty else None
    | _ =>
      match fuel with
      | O => None
      | S fuel =>
        let? fs := fields 0 d in
        match fs with
        | [l; k; v; r; _] =>
          let? l := dec_map f g fuel l in let? k := f k in let? v := g v in
          let? r := dec_map f g fuel r in
          Some (MNode l k v r)
        | _ => None
        end
      end
    end.

  (** ** Names *)

  Section Fuel.

  (** The fuel of the lists and of the recursive types other than terms *)
  Context (fuel : nat).

  Definition dec_id : data -> option id := dec_string.

  Definition dec_dirpath : data -> option dirpath := dec_list dec_id fuel.

  Definition dec_name (d : data) : option name :=
    match d with
    | DInt i => if i =? 0 then Some Anonymous else None
    | _ => let? fs := fields 0 d in
           match fs with [x] => let? x := dec_id x in Some (Name x) | _ => None end
    end.

  Definition dec_uid (d : data) : option uid :=
    let? fs := fields 0 d in
    match fs with
    | [i; x; dp] =>
      let? i := dec_int i in let? x := dec_id x in let? dp := dec_dirpath dp in
      Some {| uid_int := i; uid_id := x; uid_dp := dp |}
    | _ => None
    end.

  Fixpoint dec_modpath_aux (fuel : nat) (d : data) : option modpath :=
    match fuel with
    | O => None
    | S fuel =>
      let? '(tag, fs) := block d in
      match fs with
      | [dp] => if tag =? 0 then let? dp := dec_dirpath dp in Some (MPfile dp)
                else if tag =? 1 then let? u := dec_uid dp in Some (MPbound u)
                else None
      | [mp; l] =>
        if tag =? 2 then let? mp := dec_modpath_aux fuel mp in let? l := dec_id l in
                         Some (MPdot mp l)
        else None
      | _ => None
      end
    end.

  Definition dec_modpath : data -> option modpath := dec_modpath_aux fuel.

  Definition dec_kername (d : data) : option kername :=
    let? fs := fields 0 d in
    match fs with
    | [mp; l; _] =>
      let? mp := dec_modpath mp in let? l := dec_id l in
      Some {| kn_modpath := mp; kn_label := l |}
    | _ => None
    end.

  Definition dec_kerpair (d : data) : option kerpair :=
    let? '(tag, fs) := block d in
    match fs with
    | [kn] => if tag =? 0 then let? kn := dec_kername kn in Some (KSame kn) else None
    | [u; c] =>
      if tag =? 1 then let? u := dec_kername u in let? c := dec_kername c in Some (KDual u c)
      else None
    | _ => None
    end.

  Definition dec_inductive : data -> option inductive := dec_pair dec_kerpair dec_int.
  Definition dec_constructor : data -> option constructor := dec_pair dec_inductive dec_int.

  (** ** Universes and sorts *)

  Definition dec_level (d : data) : option level :=
    let? fs := fields 0 d in
    match fs with
    | [_; raw] =>
      match raw with
      | DInt i => if i =? 0 then Some LSet else None
      | _ =>
        let? '(tag, fs) := block raw in
        match fs with
        | [x] =>
          if tag =? 0 then
            let? gs := fields 0 x in
            match gs with
            | [dp; s; n] =>
              let? dp := dec_dirpath dp in let? s := dec_string s in let? n := dec_int n in
              Some (LGlobal dp s n)
            | _ => None
            end
          else if tag =? 1 then let? n := dec_int x in Some (LVar n)
          else None
        | _ => None
        end
      end
    | _ => None
    end.

  Definition dec_universe : data -> option universe :=
    dec_list (dec_pair dec_level dec_int) fuel.

  Definition dec_qvar (d : data) : option qvar :=
    let? '(tag, fs) := block d in
    match fs with
    | [x] =>
      if tag =? 0 then let? n := dec_int x in Some (QVar n)
      else if tag =? 2 then let? '(dp, x) := dec_pair dec_dirpath dec_id x in Some (QGlobal dp x)
      else None
    | [s; n] =>
      if tag =? 1 then let? s := dec_string s in let? n := dec_int n in Some (QUnif s n)
      else None
    | _ => None
    end.

  Definition dec_constant_quality (d : data) : option constant_quality :=
    let? i := dec_enum 3 d in
    Some (if i =? 0 then QProp else if i =? 1 then QSProp else QType).

  Definition dec_quality (d : data) : option quality :=
    let? '(tag, fs) := block d in
    match fs with
    | [x] =>
      if tag =? 0 then let? q := dec_qvar x in Some (QVarQ q)
      else if tag =? 1 then let? q := dec_constant_quality x in Some (QConstant q)
      else None
    | _ => None
    end.

  Definition dec_instance : data -> option instance :=
    dec_pair (dec_array dec_quality) (dec_array dec_level).

  Definition dec_constraint_type (d : data) : option constraint_type :=
    let? i := dec_enum 3 d in Some (if i =? 0 then Lt else if i =? 1 then Le else Eq).

  Definition dec_univ_constraint (d : data) : option univ_constraint :=
    let? fs := fields 0 d in
    match fs with
    | [l; k; r] =>
      let? l := dec_level l in let? k := dec_constraint_type k in let? r := dec_level r in
      Some (l, k, r)
    | _ => None
    end.

  Definition dec_constraints : data -> option constraints := dec_set dec_univ_constraint fuel.

  Definition dec_abstract_context (d : data) : option abstract_context :=
    let? fs := fields 0 d in
    match fs with
    | [names; cs] =>
      let? names := dec_pair (dec_array dec_name) (dec_array dec_name) names in
      let? cs := dec_constraints cs in
      Some (names, cs)
    | _ => None
    end.

  Definition dec_context_set (d : data) : option context_set :=
    let? fs := fields 0 d in
    match fs with
    | [ls; cs] =>
      let? ls := dec_map dec_int (dec_set dec_level fuel) fuel ls in
      let? cs := dec_constraints cs in
      Some (ls, cs)
    | _ => None
    end.

  Definition dec_sort (d : data) : option sort :=
    match d with
    | DInt i =>
      if i =? 0 then Some SrtSProp else if i =? 1 then Some SrtProp
      else if i =? 2 then Some SrtSet else None
    | _ =>
      let? '(tag, fs) := block d in
      match fs with
      | [u] => if tag =? 0 then let? u := dec_universe u in Some (SrtType u) else None
      | [q; u] =>
        if tag =? 1 then let? q := dec_qvar q in let? u := dec_universe u in Some (SrtQSort q u)
        else None
      | _ => None
      end
    end.

  Definition dec_relevance (d : data) : option relevance :=
    match d with
    | DInt i => if i =? 0 then Some Relevant else if i =? 1 then Some Irrelevant else None
    | _ => let? fs := fields 0 d in
           match fs with [q] => let? q := dec_qvar q in Some (RelevanceVar q) | _ => None end
    end.

  Definition dec_binder_annot {A} (f : data -> option A) : data -> option (binder_annot A) :=
    dec_pair f dec_relevance.

  Definition dec_annots : data -> option (list (binder_annot name)) :=
    dec_array (dec_binder_annot dec_name).

  (** ** Terms *)

  Definition dec_cast_kind (d : data) : option cast_kind :=
    let? i := dec_enum 3 d in
    Some (if i =? 0 then VMcast else if i =? 1 then NATIVEcast else DEFAULTcast).

  Definition dec_case_info (d : data) : option case_info :=
    let? fs := fields 0 d in
    match fs with
    | [ind; npar; ndecls; nargs; _] =>
      let? ind := dec_inductive ind in let? npar := dec_int npar in
      let? ndecls := dec_array dec_int ndecls in let? nargs := dec_array dec_int nargs in
      Some {| ci_ind := ind; ci_npar := npar; ci_cstr_ndecls := ndecls;
              ci_cstr_nargs := nargs |}
    | _ => None
    end.

  Definition dec_projection_repr (d : data) : option projection_repr :=
    let? fs := fields 0 d in
    match fs with
    | [ind; npars; arg; c] =>
      let? ind := dec_inductive ind in let? npars := dec_int npars in
      let? arg := dec_int arg in let? c := dec_kerpair c in
      Some {| proj_ind := ind; proj_npars := npars; proj_arg := arg; proj_name := c |}
    | _ => None
    end.

  Definition dec_projection : data -> option projection :=
    dec_pair dec_projection_repr dec_bool.

  Definition dec_double (d : data) : option word64 :=
    match d with
    | DPtr p => match get h p with Some (ODouble z) => Some z | _ => None end
    | _ => None
    end.

  (** The fields of a block of tag [0] and [n] fields *)
  Definition tuple (n : nat) (d : data) : option (list data) :=
    let? fs := fields 0 d in if Nat.eqb (List.length fs) n then Some fs else None.

  Section Constr.

    (** The decoding of the subterms *)
    Context (dc : data -> D constr).

    Definition dec_constrs (d : data) : D (list constr) :=
      let* fs := lift (fields 0 d) in mapM dc fs.

    (** [(annots, term)], as in the return clauses and the branches of matches *)
    Definition dec_ctx_body (d : data) : D (list (binder_annot name) * constr) :=
      match tuple 2 d with
      | Some [nas; c] => let* nas := lift (dec_annots nas) in let* c := dc c in ret (nas, c)
      | _ => fail
      end.

    Definition dec_prec (d : data) :
      D (list (binder_annot name) * list constr * list constr) :=
      match tuple 3 d with
      | Some [nas; tys; bds] =>
        let* nas := lift (dec_annots nas) in let* tys := dec_constrs tys in
        let* bds := dec_constrs bds in ret (nas, tys, bds)
      | _ => fail
      end.

    Definition dec_puniverses {A} (f : data -> option A) (d : data) : D (A * instance) :=
      lift (dec_pair f dec_instance d).

    (** A term, given the tag and the fields of its block *)
    Definition dec_constr_node (tag : int) (fs : list data) : D constr :=
      match fs with
      | [x] =>
        if tag =? 0 then let* n := lift (dec_int x) in ret (Rel n)
        else if tag =? 1 then let* x := lift (dec_id x) in ret (Var x)
        else if tag =? 4 then let* s := lift (dec_sort x) in ret (Sort s)
        else if tag =? 10 then let* '(c, u) := dec_puniverses dec_kerpair x in ret (Const c u)
        else if tag =? 11 then let* '(i, u) := dec_puniverses dec_inductive x in ret (Ind i u)
        else if tag =? 12 then
          let* '(c, u) := dec_puniverses dec_constructor x in ret (Construct c u)
        else if tag =? 14 then
          match tuple 2 x with
          | Some [ri; prec] =>
            let* '(ra, i) := lift (dec_pair (dec_array dec_int) dec_int ri) in
            let* '(nas, tys, bds) := dec_prec prec in
            ret (Fix ra i nas tys bds)
          | _ => fail
          end
        else if tag =? 15 then
          match tuple 2 x with
          | Some [i; prec] =>
            let* i := lift (dec_int i) in let* '(nas, tys, bds) := dec_prec prec in
            ret (CoFix i nas tys bds)
          | _ => fail
          end
        else if tag =? 17 then let* i := lift (dec_int x) in ret (Int i)
        else if tag =? 18 then let* z := lift (dec_double x) in ret (Float z)
        else if tag =? 19 then let* s := lift (dec_string x) in ret (String s)
        else fail
      | [f; args] =>
        if tag =? 9 then let* f := dc f in let* args := dec_constrs args in ret (App f args)
        else fail
      | [a; b; c] =>
        if tag =? 5 then
          let* a := dc a in let* k := lift (dec_cast_kind b) in let* c := dc c in
          ret (Cast a k c)
        else if tag =? 6 then
          let* na := lift (dec_binder_annot dec_name a) in let* b := dc b in let* c := dc c in
          ret (Prod na b c)
        else if tag =? 7 then
          let* na := lift (dec_binder_annot dec_name a) in let* b := dc b in let* c := dc c in
          ret (Lambda na b c)
        else if tag =? 16 then
          let* p := lift (dec_projection a) in let* r := lift (dec_relevance b) in
          let* c := dc c in ret (Proj p r c)
        else fail
      | [a; b; c; e] =>
        if tag =? 8 then
          let* na := lift (dec_binder_annot dec_name a) in let* b := dc b in let* c := dc c in
          let* e := dc e in ret (LetIn na b c e)
        else if tag =? 20 then
          let* u := lift (dec_instance a) in let* elems := dec_constrs b in
          let* def := dc c in let* ty := dc e in ret (Array u elems def ty)
        else fail
      | [ci; u; params; ret_; iv; c; brs] =>
        if tag =? 13 then
          let* ci := lift (dec_case_info ci) in
          let* u := lift (dec_instance u) in
          let* params := dec_constrs params in
          let* '(p, r) :=
            match tuple 2 ret_ with
            | Some [p; r] => let* p := dec_ctx_body p in let* r := lift (dec_relevance r) in
                             ret (p, r)
            | _ => fail
            end in
          let* iv :=
            match iv with
            | DInt i => if i =? 0 then ret None else fail
            | _ => match tuple 1 iv with
                   | Some [l] => let* l := dec_constrs l in ret (Some l)
                   | _ => fail
                   end
            end in
          let* c := dc c in
          let* brs := let* fs := lift (fields 0 brs) in mapM dec_ctx_body fs in
          ret (Case ci u params p r iv c brs)
        else fail
      | _ => fail
      end.

  End Constr.

  (** Terms, memoized *)
  Fixpoint dec_constr_aux (fuel : nat) (d : data) : D constr :=
    match fuel with
    | O => fail
    | S fuel =>
      match d with
      | DPtr p => fun m =>
        match get (m_constr m) p with
        | Some c => Some (c, m)
        | None =>
          match get h p with
          | Some (OBlock tag fs) =>
            match dec_constr_node (dec_constr_aux fuel) tag fs m with
            | Some (c, m) => Some (c, mkMemo (set (m_constr m) p c) (m_delta m))
            | None => None
            end
          | _ => None
          end
        end
      | _ => fail
      end
    end.

  Definition dec_constr : data -> D constr := dec_constr_aux fuel.

  Definition dec_rel_declaration (d : data) : D rel_declaration :=
    let* '(tag, fs) := lift (block d) in
    match fs with
    | [na; t] =>
      if tag =? 0 then
        let* na := lift (dec_binder_annot dec_name na) in let* t := dec_constr t in
        ret (LocalAssum na t)
      else fail
    | [na; b; t] =>
      if tag =? 1 then
        let* na := lift (dec_binder_annot dec_name na) in let* b := dec_constr b in
        let* t := dec_constr t in ret (LocalDef na b t)
      else fail
    | _ => fail
    end.

  (** ** Opaque proofs *)

  Definition dec_delayed_universes (d : data) : option delayed_universes :=
    let? '(tag, fs) := block d in
    match fs with
    | [x] =>
      if tag =? 0 then let? _ := dec_unit x in Some PrivateMonomorphic
      else if tag =? 1 then let? c := dec_context_set x in Some (PrivatePolymorphic c)
      else None
    | _ => None
    end.

  Definition dec_opaque_entry (d : data) : D (option (constr * delayed_universes)) :=
    match d with
    | DInt i => if i =? 0 then ret None else fail
    | _ =>
      match tuple 1 d with
      | Some [p] =>
        match tuple 2 p with
        | Some [c; u] =>
          let* c := dec_constr c in let* u := lift (dec_delayed_universes u) in
          ret (Some (c, u))
        | _ => fail
        end
      | _ => fail
      end
    end.

  Definition dec_opaque_table (d : data) : D opaque_table :=
    let* fs := lift (fields 0 d) in mapM dec_opaque_entry fs.

  (** ** The decodings that thread the memo *)

  Definition dec_optionM {A} (f : data -> D A) (d : data) : D (option A) :=
    match d with
    | DInt i => if i =? 0 then ret None else fail
    | _ => match tuple 1 d with Some [x] => let* y := f x in ret (Some y) | _ => fail end
    end.

  Definition dec_pairM {A B} (f : data -> D A) (g : data -> D B) (d : data) : D (A * B) :=
    match tuple 2 d with
    | Some [x; y] => let* a := f x in let* b := g y in ret (a, b)
    | _ => fail
    end.

  Definition dec_arrayM {A} (f : data -> D A) (d : data) : D (list A) :=
    let* fs := lift (fields 0 d) in mapM f fs.

  Fixpoint dec_listM_aux {A} (f : data -> D A) (n : nat) (d : data) (acc : list A) :
    D (list A) :=
    match d with
    | DInt i => if i =? 0 then ret (rev acc) else fail
    | _ =>
      match n with
      | O => fail
      | S n =>
        match tuple 2 d with
        | Some [x; tl] => let* y := f x in dec_listM_aux f n tl (y :: acc)
        | _ => fail
        end
      end
    end.

  Definition dec_listM {A} (f : data -> D A) (d : data) : D (list A) :=
    dec_listM_aux f fuel d [].

  Fixpoint dec_mapM_aux {K V} (f : data -> option K) (g : data -> D V) (n : nat) (d : data) :
    D (omap K V) :=
    match d with
    | DInt i => if i =? 0 then ret MEmpty else fail
    | _ =>
      match n with
      | O => fail
      | S n =>
        match tuple 5 d with
        | Some [l; k; v; r; _] =>
          let* l := dec_mapM_aux f g n l in let* k := lift (f k) in let* v := g v in
          let* r := dec_mapM_aux f g n r in ret (MNode l k v r)
        | _ => fail
        end
      end
    end.

  Definition dec_mapM {K V} (f : data -> option K) (g : data -> D V) : data -> D (omap K V) :=
    dec_mapM_aux f g fuel.

  Definition dec_hmap {K V} (f : data -> option K) (g : data -> option V) :
    data -> option (hmap K V) :=
    dec_map dec_int (dec_map f g fuel) fuel.

  Definition dec_hmapM {K V} (f : data -> option K) (g : data -> D V) : data -> D (hmap K V) :=
    dec_mapM dec_int (dec_mapM f g).

  (** ** Contexts and substitutions *)

  Definition dec_rel_context : data -> D rel_context := dec_listM dec_rel_declaration.

  Definition dec_named_declaration (d : data) : D named_declaration :=
    let* '(tag, fs) := lift (block d) in
    match fs with
    | [na; t] =>
      if tag =? 0 then
        let* na := lift (dec_binder_annot dec_id na) in let* t := dec_constr t in
        ret (NLocalAssum na t)
      else fail
    | [na; b; t] =>
      if tag =? 1 then
        let* na := lift (dec_binder_annot dec_id na) in let* b := dec_constr b in
        let* t := dec_constr t in ret (NLocalDef na b t)
      else fail
    | _ => fail
    end.

  Definition dec_named_context : data -> D named_context := dec_listM dec_named_declaration.

  Definition dec_univ_abstracted {A} (f : data -> D A) (d : data) : D (univ_abstracted A) :=
    match tuple 2 d with
    | Some [x; u] => let* x := f x in let* u := lift (dec_abstract_context u) in ret (x, u)
    | _ => fail
    end.

  Definition dec_delta_hint (d : data) : D delta_hint :=
    let* '(tag, fs) := lift (block d) in
    match fs with
    | [kn] => if tag =? 1 then let* kn := lift (dec_kername kn) in ret (Equiv kn) else fail
    | [l; b] =>
      if tag =? 0 then
        let* l := lift (dec_int l) in
        let* b := dec_optionM (dec_univ_abstracted dec_constr) b in ret (Inline l b)
      else fail
    | _ => fail
    end.

  Definition dec_delta_resolver_node (d : data) : D delta_resolver :=
    match tuple 3 d with
    | Some [mp; mps; kns] =>
      let* mp := lift (dec_modpath mp) in
      let* mps := lift (dec_map dec_modpath dec_modpath fuel mps) in
      let* kns := dec_hmapM dec_kername dec_delta_hint kns in
      ret {| dr_root := mp; dr_mps := mps; dr_kns := kns |}
    | _ => fail
    end.

  (** Delta resolvers, memoized *)
  Definition dec_delta_resolver (d : data) : D delta_resolver :=
    match d with
    | DPtr p => fun m =>
      match get (m_delta m) p with
      | Some r => Some (r, m)
      | None =>
        match dec_delta_resolver_node d m with
        | Some (r, m) => Some (r, mkMemo (m_constr m) (set (m_delta m) p r))
        | None => None
        end
      end
    | _ => dec_delta_resolver_node d
    end.

  Definition dec_substitution : data -> D substitution :=
    dec_mapM dec_modpath dec_delta_resolver.

  Definition dec_abstr_inst_info : data -> option abstr_inst_info :=
    dec_pair (dec_list dec_id fuel) dec_instance.

  Definition dec_expand_info : data -> option expand_info :=
    dec_pair (dec_hmap dec_kerpair dec_abstr_inst_info) (dec_hmap dec_kerpair dec_abstr_inst_info).

  Definition dec_abstr_info (d : data) : D abstr_info :=
    match tuple 3 d with
    | Some [ctx; auctx; inst] =>
      let* ctx := dec_named_context ctx in let* auctx := lift (dec_abstract_context auctx) in
      let* inst := lift (dec_instance inst) in
      ret {| abstr_ctx := ctx; abstr_auctx := auctx; abstr_ausubst := inst |}
    | _ => fail
    end.

  Definition dec_cooking_info : data -> D cooking_info :=
    dec_pairM (fun d => lift (dec_expand_info d)) dec_abstr_info.

  (** ** Constants *)

  Definition dec_opaque (d : data) : D opaque :=
    match tuple 4 d with
    | Some [ss; cs; dp; i] =>
      let* ss := dec_listM dec_substitution ss in let* cs := dec_listM dec_cooking_info cs in
      let* dp := lift (dec_dirpath dp) in let* i := lift (dec_int i) in
      ret {| op_substs := ss; op_discharge := cs; op_library := dp; op_index := i |}
    | _ => fail
    end.

  Definition dec_constant_def (d : data) : D constant_def :=
    let* '(tag, fs) := lift (block d) in
    match fs with
    | [x] =>
      if tag =? 0 then let* i := lift (dec_option dec_int x) in ret (Undef i)
      else if tag =? 1 then let* c := dec_constr x in ret (Def c)
      else if tag =? 2 then let* o := dec_opaque x in ret (OpaqueDef o)
      else if tag =? 3 then let* p := lift (dec_enum 63 x) in ret (Primitive p)
      else if tag =? 4 then let* b := lift (dec_bool x) in ret (Symbol b)
      else fail
    | _ => fail
    end.

  Definition dec_universes (d : data) : option universes :=
    match d with
    | DInt i => if i =? 0 then Some Monomorphic else None
    | _ =>
      match tuple 1 d with
      | Some [c] => let? c := dec_abstract_context c in Some (Polymorphic c)
      | _ => None
      end
    end.

  Definition dec_typing_flags (d : data) : option typing_flags :=
    match tuple 11 d with
    | Some [a; b; c; _; e; f; g; i; j; k; l] =>
      let? a := dec_bool a in let? b := dec_bool b in let? c := dec_bool c in
      let? e := dec_bool e in let? f := dec_bool f in let? g := dec_bool g in
      let? i := dec_bool i in let? j := dec_bool j in let? k := dec_bool k in
      let? l := dec_bool l in
      Some {| check_guarded := a; check_positive := b; check_universes := c;
              share_reduction := e; enable_VM := f; enable_native_compiler := g;
              indices_matter := i; impredicative_set := j; sprop_allowed := k;
              allow_uip := l |}
    | _ => None
    end.

  Definition dec_constant_body (d : data) : D constant_body :=
    match tuple 9 d with
    | Some [hyps; uh; body; ty; r; _; univs; inline; flags] =>
      let* _ := lift (dec_unit hyps) in
      let* uh := lift (dec_instance uh) in let* body := dec_constant_def body in
      let* ty := dec_constr ty in let* r := lift (dec_relevance r) in
      let* univs := lift (dec_universes univs) in let* inl := lift (dec_bool inline) in
      let* flags := lift (dec_typing_flags flags) in
      ret {| const_univ_hyps := uh; const_body := body; const_type := ty;
             const_relevance := r; const_universes := univs; const_inline_code := inl;
             const_typing_flags := flags |}
    | _ => fail
    end.

  (** ** Inductive types *)

  Definition dec_squash_info (d : data) : option squash_info :=
    match d with
    | DInt i => if i =? 0 then Some AlwaysSquashed else None
    | _ =>
      match tuple 1 d with
      | Some [qs] => let? qs := dec_set dec_quality fuel qs in Some (SometimesSquashed qs)
      | _ => None
      end
    end.

  Definition dec_one_inductive_body (d : data) : D one_inductive_body :=
    match tuple 17 d with
    | Some [x; ctx; s; ar; cn; lc; nra; nrd; sq; nf; cra; crd; _; r; nbc; nba; _] =>
      let* x := lift (dec_id x) in let* ctx := dec_rel_context ctx in
      let* s := lift (dec_sort s) in let* ar := dec_constr ar in
      let* cn := lift (dec_array dec_id cn) in let* lc := dec_arrayM dec_constr lc in
      let* nra := lift (dec_int nra) in let* nrd := lift (dec_int nrd) in
      let* sq := lift (dec_option dec_squash_info sq) in
      let* nf := dec_arrayM (dec_pairM dec_rel_context dec_constr) nf in
      let* cra := lift (dec_array dec_int cra) in let* crd := lift (dec_array dec_int crd) in
      let* r := lift (dec_relevance r) in let* nbc := lift (dec_int nbc) in
      let* nba := lift (dec_int nba) in
      ret {| mind_typename := x; mind_arity_ctxt := ctx; mind_sort := s;
             mind_user_arity := ar; mind_consnames := cn; mind_user_lc := lc;
             mind_nrealargs := nra; mind_nrealdecls := nrd; mind_squashed := sq;
             mind_nf_lc := nf; mind_consnrealargs := cra; mind_consnrealdecls := crd;
             mind_relevance := r; mind_nb_constant := nbc; mind_nb_args := nba |}
    | _ => fail
    end.

  Definition dec_prim_record_info (d : data) : D prim_record_info :=
    match tuple 4 d with
    | Some [x; ls; rs; ts] =>
      let* x := lift (dec_id x) in let* ls := lift (dec_array dec_id ls) in
      let* rs := lift (dec_array dec_relevance rs) in let* ts := dec_arrayM dec_constr ts in
      ret (x, ls, rs, ts)
    | _ => fail
    end.

  Definition dec_record_info (d : data) : D record_info :=
    match d with
    | DInt i => if i =? 0 then ret NotRecord else if i =? 1 then ret FakeRecord else fail
    | _ =>
      match tuple 1 d with
      | Some [rs] => let* rs := dec_arrayM dec_prim_record_info rs in ret (PrimRecord rs)
      | _ => fail
      end
    end.

  Definition dec_recursivity_kind (d : data) : option recursivity_kind :=
    let? i := dec_enum 3 d in
    Some (if i =? 0 then Finite else if i =? 1 then CoFinite else BiFinite).

  Definition dec_variance (d : data) : option variance :=
    let? i := dec_enum 3 d in
    Some (if i =? 0 then VIrrelevant else if i =? 1 then VCovariant else VInvariant).

  Definition dec_template_universes (d : data) : option template_universes :=
    match tuple 4 d with
    | Some [args; concl; ctx; defs] =>
      let? args := dec_list (dec_option dec_sort) fuel args in let? concl := dec_sort concl in
      let? ctx := dec_abstract_context ctx in let? defs := dec_instance defs in
      Some {| template_param_arguments := args; template_concl := concl;
              template_context := ctx; template_defaults := defs |}
    | _ => None
    end.

  Definition dec_mutual_inductive_body (d : data) : D mutual_inductive_body :=
    match tuple 15 d with
    | Some [ps; ri; fin; nt; hyps; uh; np; npr; ctx; univs; tmpl; var; svar; priv; flags] =>
      let* ps := dec_arrayM dec_one_inductive_body ps in
      let* ri := dec_record_info ri in
      let* fin := lift (dec_recursivity_kind fin) in let* nt := lift (dec_int nt) in
      let* _ := lift (dec_unit hyps) in let* uh := lift (dec_instance uh) in
      let* np := lift (dec_int np) in let* npr := lift (dec_int npr) in
      let* ctx := dec_rel_context ctx in let* univs := lift (dec_universes univs) in
      let* tmpl := lift (dec_option dec_template_universes tmpl) in
      let* var := lift (dec_option (dec_array dec_variance) var) in
      let* svar := lift (dec_option (dec_array dec_variance) svar) in
      let* priv := lift (dec_option dec_bool priv) in
      let* flags := lift (dec_typing_flags flags) in
      ret {| mind_packets := ps; mind_record := ri; mind_finite := fin; mind_ntypes := nt;
             mind_univ_hyps := uh; mind_nparams := np; mind_nparams_rec := npr;
             mind_params_ctxt := ctx; mind_universes := univs; mind_template := tmpl;
             mind_variance := var; mind_sec_variance := svar; mind_private := priv;
             mind_typing_flags := flags |}
    | _ => fail
    end.

  (** ** Modules *)

  Definition dec_retro_action (d : data) : option retro_action :=
    let? '(tag, fs) := block d in
    match fs with
    | [p; x] =>
      if tag =? 0 then
        let? p := dec_enum 6 p in let? i := dec_inductive x in Some (Register_ind p i)
      else if tag =? 1 then
        let? p := dec_enum 4 p in let? c := dec_kerpair x in Some (Register_type p c)
      else None
    | _ => None
    end.

  Definition dec_with_declaration (d : data) : D with_declaration :=
    let* '(tag, fs) := lift (block d) in
    match fs with
    | [l; x] =>
      if tag =? 0 then
        let* l := lift (dec_list dec_id fuel l) in let* mp := lift (dec_modpath x) in
        ret (WithMod l mp)
      else if tag =? 1 then
        let* l := lift (dec_list dec_id fuel l) in
        let* c := dec_pairM dec_constr (fun d => lift (dec_option dec_abstract_context d)) x in
        ret (WithDef l c)
      else fail
    | _ => fail
    end.

  Fixpoint dec_module_alg_expr_aux (n : nat) (d : data) : D module_alg_expr :=
    match n with
    | O => fail
    | S n =>
      let* '(tag, fs) := lift (block d) in
      match fs with
      | [mp] => if tag =? 0 then let* mp := lift (dec_modpath mp) in ret (MEident mp) else fail
      | [e; x] =>
        if tag =? 1 then
          let* e := dec_module_alg_expr_aux n e in let* mp := lift (dec_modpath x) in
          ret (MEapply e mp)
        else if tag =? 2 then
          let* e := dec_module_alg_expr_aux n e in let* w := dec_with_declaration x in
          ret (MEwith e w)
        else fail
      | _ => fail
      end
    end.

  Fixpoint dec_module_expression_aux (n : nat) (d : data) : D module_expression :=
    match n with
    | O => fail
    | S n =>
      let* '(tag, fs) := lift (block d) in
      match fs with
      | [e] =>
        if tag =? 0 then let* e := dec_module_alg_expr_aux fuel e in ret (MENoFunctor e)
        else if tag =? 1 then let* e := dec_module_expression_aux n e in ret (MEMoreFunctor e)
        else fail
      | _ => fail
      end
    end.

  Definition dec_module_expression : data -> D module_expression :=
    dec_module_expression_aux fuel.

  Fixpoint dec_structure_field_body_aux (n : nat) (d : data) : D structure_field_body :=
    match n with
    | O => fail
    | S n =>
      let* '(tag, fs) := lift (block d) in
      match fs with
      | [x] =>
        if tag =? 0 then let* cb := dec_constant_body x in ret (SFBconst cb)
        else if tag =? 1 then let* mib := dec_mutual_inductive_body x in ret (SFBmind mib)
        else if tag =? 2 then ret SFBrules
        else if tag =? 3 then let* mb := dec_module_body_aux n x in ret (SFBmodule mb)
        else if tag =? 4 then let* mtb := dec_module_type_body_aux n x in ret (SFBmodtype mtb)
        else fail
      | _ => fail
      end
    end
  with dec_structure_body_aux (n : nat) (d : data) : D structure_body :=
    match n with
    | O => fail
    | S n => dec_listM (dec_pairM (fun d => lift (dec_id d)) (dec_structure_field_body_aux n)) d
    end
  with dec_module_signature_aux (n : nat) (d : data) : D module_signature :=
    match n with
    | O => fail
    | S n =>
      let* '(tag, fs) := lift (block d) in
      match fs with
      | [s] => if tag =? 0 then let* s := dec_structure_body_aux n s in ret (NoFunctor s) else fail
      | [u; mtb; s] =>
        if tag =? 1 then
          let* u := lift (dec_uid u) in let* mtb := dec_module_type_body_aux n mtb in
          let* s := dec_module_signature_aux n s in ret (MoreFunctor u mtb s)
        else fail
      | _ => fail
      end
    end
  with dec_module_implementation_aux (n : nat) (d : data) : D module_implementation :=
    match n with
    | O => fail
    | S n =>
      match d with
      | DInt i => if i =? 0 then ret Abstract else if i =? 1 then ret FullStruct else fail
      | _ =>
        let* '(tag, fs) := lift (block d) in
        match fs with
        | [x] =>
          if tag =? 0 then let* e := dec_module_expression x in ret (Algebraic e)
          else if tag =? 1 then let* s := dec_structure_body_aux n x in ret (Struct s)
          else fail
        | _ => fail
        end
      end
    end
  with dec_module_body_aux (n : nat) (d : data) : D module_body :=
    match n with
    | O => fail
    | S n =>
      match tuple 5 d with
      | Some [impl; ty; alg; delta; retro] =>
        let* impl :=
          match tuple 1 impl with Some [i] => dec_module_implementation_aux n i | _ => fail end in
        let* ty := dec_module_signature_aux n ty in
        let* alg := dec_optionM dec_module_expression alg in
        let* delta := dec_delta_resolver delta in
        let* retro :=
          match tuple 1 retro with
          | Some [r] => lift (dec_list dec_retro_action fuel r)
          | _ => fail
          end in
        ret (ModBody impl ty alg delta retro)
      | _ => fail
      end
    end
  with dec_module_type_body_aux (n : nat) (d : data) : D module_type_body :=
    match n with
    | O => fail
    | S n =>
      match tuple 5 d with
      | Some [impl; ty; alg; delta; retro] =>
        let* _ := lift (dec_unit impl) in
        let* ty := dec_module_signature_aux n ty in
        let* alg := dec_optionM dec_module_expression alg in
        let* delta := dec_delta_resolver delta in
        let* _ := lift (dec_unit retro) in
        ret (ModType ty alg delta)
      | _ => fail
      end
    end.

  (** ** Libraries *)

  Definition dec_vodigest (d : data) : option vodigest :=
    match tuple 1 d with Some [x] => dec_string x | _ => None end.

  Definition dec_deps : data -> option deps := dec_array (dec_pair dec_dirpath dec_vodigest).

  Definition dec_compiled_library (d : data) : D compiled_library :=
    match tuple 5 d with
    | Some [dp; mb; univs; deps; flags] =>
      let* dp := lift (dec_dirpath dp) in
      let* mb := dec_module_body_aux fuel mb in
      let* univs := lift (dec_pair (dec_set dec_qvar fuel) dec_context_set univs) in
      let* deps := lift (dec_deps deps) in
      let* rr := lift (match tuple 1 flags with Some [b] => dec_bool b | _ => None end) in
      ret {| comp_name := dp; comp_mod := mb; comp_univs := univs; comp_deps := deps;
             comp_rewrite_rules := rr |}
    | _ => fail
    end.

  (** The "library" segment *)
  Definition dec_library (d : data) : D compiled_library :=
    match tuple 3 d with Some [c; _; _] => dec_compiled_library c | _ => fail end.

  End Fuel.

End Decode.

(** The fuel for a heap of [n] objects: [n + 1] *)
Definition fuel_step (s : int * nat) : (int * nat) + nat :=
  let '(i, acc) := s in if i =? 0 then inr acc else inl (i - 1, S acc).

Definition fuel_measure (s : int * nat) : nat := Z.to_nat (to_Z (fst s)).

Lemma fuel_step_decreases s s' : fuel_step s = inl s' -> fuel_measure s' < fuel_measure s.
Proof.
  destruct s as [i acc]. unfold fuel_step, fuel_measure. simpl.
  destruct (i =? 0) eqn:E; [discriminate|]. intros [= <-]. simpl.
  apply eqb_false_spec in E. assert (to_Z i <> 0%Z) by (intros H; apply E, to_Z_inj; exact H).
  rewrite Uint63Axioms.sub_spec, to_Z_1, Z.mod_small by (generalize (to_Z_bounded i); lia).
  generalize (to_Z_bounded i). lia.
Qed.

Definition heap_fuel (n : int) : nat :=
  run fuel_step fuel_measure fuel_step_decreases (n, 1%nat).
