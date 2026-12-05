(** * Template, erased, LambdaANF and C representations of closed bytestrings

    The definitions of [string_value.v] and [string_layout.v] that the compiler uses: this file
    imports no proof file. [string_value.v] and [string_layout.v] export it. *)

From Stdlib Require Import ZArith NArith List.
From Stdlib Require Strings.Byte.
Require Import Common.Common Common.compM.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.Erasure Require EAst.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common.
Require Import LambdaANF.term.
From CertiRocq.Codegen Require LambdaANF_to_C.

Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope bs_scope.

(** Kernel names as produced by [MetaRocq Quote Definition]. *)
Definition byte_ind : inductive :=
  {| inductive_mind := (MPfile ["Byte"; "Init"; "Corelib"], "byte"); inductive_ind := 0 |}.

Definition string_ind : inductive :=
  {| inductive_mind := (MPdot (MPfile ["bytestring"; "Utils"; "MetaRocq"]) "String", "t");
     inductive_ind := 0 |}.

(** [Byte.to_nat b] is the index of the constructor [b] of [Byte.byte]. *)
Definition tm_of_byte (b : Byte.byte) : Ast.term :=
  Ast.tConstruct byte_ind (Byte.to_nat b) [].

Fixpoint tm_of_string (s : String.t) : Ast.term :=
  match s with
  | String.EmptyString => Ast.tConstruct string_ind 0 []
  | String.String b s => Ast.tApp (Ast.tConstruct string_ind 1 []) [tm_of_byte b; tm_of_string s]
  end.

Definition e_of_byte (b : Byte.byte) : EAst.term :=
  EAst.tConstruct byte_ind (Byte.to_nat b) [].

Fixpoint e_of_string (s : String.t) : EAst.term :=
  match s with
  | String.EmptyString => EAst.tConstruct string_ind 0 []
  | String.String b s => EAst.tConstruct string_ind 1 [e_of_byte b; e_of_string s]
  end.

Definition byte_val (tb : nat -> ctor_tag) (b : Byte.byte) : val :=
  Vconstr (tb (Byte.to_nat b)) [].

Fixpoint string_val (tE tS : ctor_tag) (tb : nat -> ctor_tag) (s : String.t) : val :=
  match s with
  | String.EmptyString => Vconstr tE []
  | String.String b s => Vconstr tS [byte_val tb b; string_val tE tS tb s]
  end.

(** ** C constructor layout of [String.t] and [Byte.byte] (see [string_layout.v]) *)

Definition byte_tag (tgm : conId_map) (n : nat) : ctor_tag :=
  match dcon_to_tag (dcon_of_con byte_ind n) tgm with Some t => t | None => 1%positive end.

(** Decidable fallback, to be run on a concrete compiled program *)
Definition rep_eqb (r : error LambdaANF_to_C.ctor_rep) (c : LambdaANF_to_C.ctor_rep) : bool :=
  match r, c with
  | compM.Ret (LambdaANF_to_C.Constant z), LambdaANF_to_C.Constant z' => Z.eqb z z'
  | compM.Ret (LambdaANF_to_C.Block z a), LambdaANF_to_C.Block z' a' => Z.eqb z z' && Nat.eqb a a'
  | _, _ => false
  end.

Definition check_string_layout (tgm : conId_map) (cenv : ctor_env) : bool :=
  match dcon_to_tag (dcon_of_con string_ind 0) tgm, dcon_to_tag (dcon_of_con string_ind 1) tgm with
  | Some tE, Some tS =>
    rep_eqb (LambdaANF_to_C.ctor_rep_of cenv tE) (LambdaANF_to_C.Constant 0) &&
    rep_eqb (LambdaANF_to_C.ctor_rep_of cenv tS) (LambdaANF_to_C.Block 0 2) &&
    forallb (fun n => match dcon_to_tag (dcon_of_con byte_ind n) tgm with
                      | Some t => rep_eqb (LambdaANF_to_C.ctor_rep_of cenv t)
                                    (LambdaANF_to_C.Constant (Z.of_nat n))
                      | None => false
                      end) (seq 0 256)
  | _, _ => false
  end.
