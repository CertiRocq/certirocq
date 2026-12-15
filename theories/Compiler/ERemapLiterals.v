(** * The extraction of inductive types to constants, with literals

    [ERemapInductives.extract_inductive_transformation] (trusted) replaces each
    constructor of a remapped inductive type by a constant, which builds the value of the
    constructor in the representation of the type: a closed literal of such a type, as a
    number [S (S ... O)] or a string [String b1 (String b2 ... EmptyString)], is then
    rebuilt constructor by constructor at run time, each time that it is evaluated.

    The remapping below ([remap_lit]) is [ERemapInductives.remap] where the remapping of a
    maximal closed subterm built from constructors of remapped types (and, as their
    arguments, from constant constructors of other types, such as bytes) is the primitive
    literal ([tPrim]) of its value in the representation of the remapping, when it has
    one; the other constructors become their constants, as in [ERemapInductives.remap].

    The literals are given with the remapping ([literal_remapping]): for each remapped
    type that has literals, their description ([ERemapLiteralSpec.type_literals]), which
    the plugin reads from the Gallina constant that the mapping of the type names. It
    gives the value of each constructor from the values of its arguments ([literal]),
    and the primitive literal of a value of the type, when it has one ([literal_repr]).
    A constructor without such a description ([LitNone], or a type without literals) is
    not part of a literal.

    The eliminators of the remapped types are polymorphic in the type of their result, the
    motive ([forall P : Type, T -> ... -> P], see [Plugin_utils.check_remapping]). Untyped
    erasure keeps the binder of the motive in their erasure; typed erasure removes it
    (dearging), unless its configuration keeps it (as the plugin does for the constants
    implemented in C, see [Pipeline_utils.primitive]). When [motive] holds of an
    eliminator, the remapping of a [match] applies it to a box, the erasure of the motive,
    before the scrutinee and the branches ([remap_case_motive]). Without literal functions
    and when [motive] holds of no eliminator, [remap_lit] is [ERemapInductives.remap].

    What is trusted, besides the remapping itself: the description of a constructor is
    correct when its constant, applied to the values of its arguments, builds the value
    that the description gives, and the primitive literal of a value is that value in the
    representation of the remapping. The transformation [extract_literal_inductive_transformation]
    and its axioms are those of [ERemapInductives.extract_inductive_transformation], for
    [remap_lit]: they can replace them one for one (with no literal functions, they are
    the same).

    This file depends only on MetaRocq (and [ERemapLiteralSpec]), which it is meant to
    move to (as part of ERemapInductives). *)

From Stdlib Require Import List ZArith.
From Corelib Require Import PrimInt63 PrimString PrimStringAxioms.
From Stdlib Require Uint63.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Transform.
From MetaRocq.Erasure Require Import EAst EPrimitive EProgram EWellformed EWcbvEval EEnvMap
  ERemapInductives.
From CertiRocq.Compiler Require Export ERemapLiteralSpec.

Import ListNotations.

(** The values of literals *)
Inductive literal :=
| LInt (z : Z)                      (* a number *)
| LString (cs : list PrimInt63.int) (* a string, by the codes of its bytes *)
| LEnum (k : nat).                  (* a constant constructor of a type not remapped (a byte),
                                       by its index *)

(** The literals of the remapped types that have some *)
Definition literal_remapping := list (inductive × type_literals).

(** No literals: [ERemapInductives.remap] *)
Definition no_literals : literal_remapping := [].

(** ** The meaning of the descriptions *)

(** The value of a constructor from those of its arguments *)
Definition literal_function (s : literal_spec) (ls : list literal) : option literal :=
  match s, ls with
  | LitConst z, [] => Some (LInt z)
  | LitAffine a b, [LInt z] => Some (LInt (a * z + b))
  | LitStringNil, [] => Some (LString [])
  (* The string of the byte [k] (the index of its constructor) followed by a string *)
  | LitStringCons, [LEnum k; LString cs] =>
    if Nat.ltb k 256 then Some (LString (Uint63.of_Z (Z.of_nat k) :: cs)) else None
  | _, _ => None
  end.

(** The primitive literal of a value *)
Definition literal_prim (r : literal_repr) (l : literal) : option (prim_val term) :=
  match r, l with
  | ReprInt lo hi, LInt z =>
    if andb (Z.leb lo z) (Z.ltb z hi) then Some (prim_int (Uint63.of_Z z)) else None
  | ReprString, LString cs =>
    if Z.leb (Z.of_nat (List.length cs)) (Uint63.to_Z PrimString.max_length)
    then Some (prim_string (PrimStringAxioms.of_list cs)) else None
  | _, _ => None
  end.

(** ** The remapping *)

Section Remap.
  Context (mapping : extract_inductives) (lits : literal_remapping) (motive : kername -> bool).

  Definition find_type_literals (ind : inductive) : option type_literals :=
    option_map snd (find (fun p => eqb ind (fst p)) lits).

  (** The description of the constructor [k] of [ind] *)
  Definition find_literal_spec (ind : inductive) (k : nat) : option literal_spec :=
    match find_type_literals ind with
    | Some tl => nth_error tl.(lit_cstrs) k
    | None => None
    end.

  Fixpoint sequence (ls : list (option literal)) : option (list literal) :=
    match ls with
    | [] => Some []
    | None :: _ => None
    | Some l :: ls => option_map (cons l) (sequence ls)
    end.

  (** The value of a closed term built from constructors of remapped types that have
      descriptions, and from constant constructors of types not remapped *)
  Fixpoint literal_of (t : term) : option literal :=
    match t with
    | tConstruct ind k args =>
      match lookup_constructor_mapping mapping ind k with
      | Some _ =>
        match find_literal_spec ind k with
        | Some s =>
          match sequence (map literal_of args) with
          | Some ls => literal_function s ls
          | None => None
          end
        | None => None
        end
      | None => match args with [] => Some (LEnum k) | _ => None end
      end
    | _ => None
    end.

  (** The primitive literal of a closed term of a remapped type, in the representation of
      its type *)
  Definition literal_term (t : term) : option term :=
    match t with
    | tConstruct ind _ _ =>
      match find_type_literals ind, literal_of t with
      | Some tl, Some l => option_map tPrim (literal_prim tl.(lit_repr) l)
      | _, _ => None
      end
    | _ => None
    end.

  (** [ERemapInductives.remap_case], where the eliminator is applied to a box first, the
      erasure of its motive, when [motive] holds of it *)
  Definition remap_case_motive i c brs :=
    match lookup_inductive_assoc mapping (fst i) with
    | None => tCase i c brs
    | Some tr =>
        mkApps (tConst tr.(elim))
          ((if motive tr.(elim) then [tBox] else []) ++ c :: map make_branch brs)
    end.

  (** [ERemapInductives.remap], where a maximal literal is its primitive literal *)
  Fixpoint remap_lit (t : term) : term :=
    match t with
    | tConstruct ind k args =>
      match literal_term t with
      | Some t' => t'
      | None => lookup_constructor_remapping mapping ind k (map remap_lit args)
      end
    | tCase i mch brs => remap_case_motive i (remap_lit mch) (map (on_snd remap_lit) brs)
    | tLambda nm bod => tLambda nm (remap_lit bod)
    | tLetIn nm dfn bod => tLetIn nm (remap_lit dfn) (remap_lit bod)
    | tApp fn arg => tApp (remap_lit fn) (remap_lit arg)
    | tFix mfix idx => tFix (map (map_def remap_lit) mfix) idx
    | tCoFix mfix idx => tCoFix (map (map_def remap_lit) mfix) idx
    | tProj p bod => tProj p (remap_lit bod)
    | tPrim p => tPrim (map_prim remap_lit p)
    | tLazy t => tLazy (remap_lit t)
    | tForce t => tForce (remap_lit t)
    | tEvar ev args => tEvar ev (map remap_lit args)
    | tVar _ | tRel _ | tBox | tConst _ => t
    end.

  (** [ERemapInductives.remap_env], with [remap_lit] *)
  Definition remap_lit_decl (Σ : GlobalContextMap.t) (d : kername × global_decl) :=
    match d.2 with
    | ConstantDecl cb => [(d.1, ConstantDecl {| cst_body := option_map remap_lit cb.(cst_body) |})]
    | InductiveDecl idecl => remap_inductive_decl Σ mapping d.1 idecl
    end.

  Definition remap_lit_env (Σ : GlobalContextMap.t) (decls : global_declarations) :=
    concat (map (remap_lit_decl Σ) decls).
End Remap.

(** [ERemapInductives.extract_inductive_program], with [remap_lit] *)
Definition extract_literal_inductive_program mapping lits motive (p : eprogram_env) :
  inductives_extraction_program :=
  (remap_lit_env mapping lits motive p.1 (GlobalContextMap.global_decls p.1), mapping,
   remap_lit mapping lits motive p.2).

(** The axioms of [ERemapInductives.extract_inductive_transformation], for [remap_lit] *)
Axiom trust_literal_inductive_extraction_wf :
  forall efl : EEnvFlags,
  WcbvFlags ->
  forall (inductive_extraction : extract_inductives) (lits : literal_remapping) (motive : kername -> bool),
  forall (input : Transform.program _ term),
  wf_eprogram_env efl input ->
  wf_eprogram efl (extract_literal_inductive_program inductive_extraction lits motive input).

Axiom trust_literal_inductive_extraction_pres :
  forall (efl : EEnvFlags) (wfl : WcbvFlags) inductive_extraction lits motive
    (p : Transform.program _ term) (v : term),
  wf_eprogram_env efl p ->
  eval_eprogram_env wfl p v ->
  exists v' : term,
  let ip := extract_literal_inductive_program inductive_extraction lits motive p in
  eval_eprogram wfl ip v' /\ v' = remap_lit ip lits motive v.

Import Transform.

Program Definition extract_literal_inductive_transformation (efl : EEnvFlags) (wfl : WcbvFlags)
  inductive_extraction (lits : literal_remapping) (motive : kername -> bool) :
  Transform.t _ _ EAst.term EAst.term _ _
    (eval_eprogram_env wfl) (eval_inductives_extraction_program wfl) :=
  {| name := "inductive_extraction, with literals";
     transform p _ := extract_literal_inductive_program inductive_extraction lits motive p;
     pre p := wf_eprogram_env efl p;
     post (p : inductives_extraction_program) := wf_eprogram efl p;
     obseq p hp (p' : inductives_extraction_program) v v' := v' = remap_lit p' lits motive v |}.
Next Obligation.
  now eapply trust_literal_inductive_extraction_wf.
Qed.
Next Obligation.
  now eapply trust_literal_inductive_extraction_pres.
Qed.
