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

    The literals are given with the remapping ([literal_remapping]): the literal functions
    of the constants of the constructors, which compute the value of a constructor from
    the values of its arguments ([literal]), and the primitive literal of a value, when
    it has one. A constructor whose constant has no literal function is not part of a
    literal.

    The eliminators of the remapped types are polymorphic in the type of their result, the
    motive ([forall P : Type, T -> ... -> P], see [Plugin_utils.check_remapping]). Typed
    erasure removes the binder of the motive from their erasure (dearging), untyped
    erasure keeps it: with [motive], the remapping of a [match] applies its eliminator to
    a box, the erasure of the motive, before the scrutinee and the branches
    ([remap_case_motive]). Without literal functions and without [motive], [remap_lit] is
    [ERemapInductives.remap].

    What is trusted, besides the remapping itself: a literal function is correct when the
    constant of its constructor, applied to the values of its arguments, builds the value
    that it returns, and the primitive literal of a value is that value in the
    representation of the remapping. The transformation [extract_literal_inductive_transformation]
    and its axioms are those of [ERemapInductives.extract_inductive_transformation], for
    [remap_lit]: they can replace them one for one (with no literal functions, they are
    the same).

    This file depends only on MetaRocq, which it is meant to move to (as part of
    ERemapInductives). *)

From Stdlib Require Import List ZArith.
From Corelib Require Import PrimInt63 PrimString PrimStringAxioms.
From Stdlib Require Uint63.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Transform.
From MetaRocq.Erasure Require Import EAst EPrimitive EProgram EWellformed EWcbvEval EEnvMap
  ERemapInductives.

Import ListNotations.

(** The values of literals *)
Inductive literal :=
| LInt (z : Z)                      (* a number *)
| LString (cs : list PrimInt63.int) (* a string, by the codes of its bytes *)
| LEnum (k : nat).                  (* a constant constructor of a type not remapped (a byte),
                                       by its index *)

(** The value of a constructor from those of its arguments *)
Definition literal_function := list literal -> option literal.

Record literal_remapping :=
  { (* The literal functions of the constants of constructors *)
    lit_functions : list (kername × literal_function);
    (* The primitive literal of a value, if it has one in the representation *)
    lit_prim : literal -> option (prim_val term) }.

(** No literals: [ERemapInductives.remap] *)
Definition no_literals : literal_remapping :=
  {| lit_functions := []; lit_prim := fun _ => None |}.

(** ** Common literal functions and representations *)

Definition lit_const (z : Z) : literal_function :=
  fun ls => match ls with [] => Some (LInt z) | _ => None end.

(** A constructor of one numeric argument [z]: [a * z + b] *)
Definition lit_affine (a b : Z) : literal_function :=
  fun ls => match ls with [LInt z] => Some (LInt (a * z + b)) | _ => None end.

Definition lit_string_nil : literal_function :=
  fun ls => match ls with [] => Some (LString []) | _ => None end.

(** The string of the byte [k] (the index of its constructor) followed by a string *)
Definition lit_string_cons : literal_function :=
  fun ls =>
    match ls with
    | [LEnum k; LString cs] =>
      if Nat.ltb k 256 then Some (LString (Uint63.of_Z (Z.of_nat k) :: cs)) else None
    | _ => None
    end.

(** The numbers in [[lo, hi)] as primitive integers (modulo 2^63), and the strings as
    primitive strings *)
Definition prim_int_string (lo hi : Z) (l : literal) : option (prim_val term) :=
  match l with
  | LInt z => if andb (Z.leb lo z) (Z.ltb z hi) then Some (prim_int (Uint63.of_Z z)) else None
  | LString cs =>
    if Z.leb (Z.of_nat (List.length cs)) (Uint63.to_Z PrimString.max_length)
    then Some (prim_string (PrimStringAxioms.of_list cs)) else None
  | LEnum _ => None
  end.

(** ** The remapping *)

Section Remap.
  Context (mapping : extract_inductives) (lits : literal_remapping) (motive : bool).

  Definition find_literal_function (c : kername) : option literal_function :=
    option_map snd (find (fun p => eq_kername c (fst p)) lits.(lit_functions)).

  Fixpoint sequence (ls : list (option literal)) : option (list literal) :=
    match ls with
    | [] => Some []
    | None :: _ => None
    | Some l :: ls => option_map (cons l) (sequence ls)
    end.

  (** The value of a closed term built from constructors that have literal functions, and
      from constant constructors of types not remapped *)
  Fixpoint literal_of (t : term) : option literal :=
    match t with
    | tConstruct ind k args =>
      match lookup_constructor_mapping mapping ind k with
      | Some c =>
        match find_literal_function c with
        | Some f => match sequence (map literal_of args) with Some ls => f ls | None => None end
        | None => None
        end
      | None => match args with [] => Some (LEnum k) | _ => None end
      end
    | _ => None
    end.

  Definition literal_term (t : term) : option term :=
    match literal_of t with
    | Some l => option_map tPrim (lits.(lit_prim) l)
    | None => None
    end.

  (** [ERemapInductives.remap_case], where the eliminator is applied to a box first, the
      erasure of its motive, with [motive] *)
  Definition remap_case_motive i c brs :=
    match lookup_inductive_assoc mapping (fst i) with
    | None => tCase i c brs
    | Some tr =>
        mkApps (tConst tr.(elim))
          ((if motive then [tBox] else []) ++ c :: map make_branch brs)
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
  forall (inductive_extraction : extract_inductives) (lits : literal_remapping) (motive : bool),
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
  inductive_extraction (lits : literal_remapping) (motive : bool) :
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
