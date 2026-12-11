(* The reader of .vo files as a quoter, and its reports (the plugin rocq-voreader.plugin,
   which the certirocq command loads with --quoting verified, and for check vo):
   [entry] answers a request, to quote a reference ([quote]) or to report on .vo files
   ([Reports.run]). [quote bypass prims lp dp r] is the
   MetaRocq program of the reference [r] of the library [dp], in the global environment
   of [dp] and of its dependencies, which it reads from the files of the load path [lp]
   (Libraries.v), the constants [prims] that are implemented in C losing their bodies,
   and the opaque constants theirs unless [bypass].
   The dune rule compiles [entry] to C with certirocq emit; voreader_stubs.c calls it, and
   gives its result to the compiled compiler and checker as it is, in the heap of the
   compiled reader: it must not point to the arguments, which are OCaml values, so the
   term is built from the names of the environment. *)

From Stdlib Require Import PrimString Uint63 List.
From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
From MetaRocq.Utils Require Import ReflectEq bytestring.
From MetaRocq.Common Require Import Kernames Levels Universes.
From MetaRocq.Template Require Import Ast.
From CertiRocq.Common Require Pipeline_utils.
From MetaRocq.VoChecker Require Kernel Library Libraries Translate Reports.
Import ListNotations.
(* The quoted program uses primitives (of PrimInt63, PrimFloat, PrimString), which
   MetaRocq quotes as axioms: CertiRocq implements them *)
Set Warnings "-primitive-turned-into-axiom".

(* Well-founded recursions (Fix) are loops once Fix and Fix_F are inlined: the functional
   is then known, and its recursive calls are direct ones (Translate.string_hash) *)
CertiRocq Extract Inline [ Corelib.Init.Wf.Fix, Corelib.Init.Wf.Fix_F ].

Axiom read_file : PrimString.string -> list PrimString.string.
Axiom write_file : PrimString.string -> list PrimString.string -> list PrimString.string.

CertiRocq Register [
  read_file => "voreader_read_file" with tinfo,
  write_file => "voreader_write_file" ]
Include [ Library "voreader_ffi.h" ].

(** The reference to quote: a constant, or the [i]th inductive type of a block *)
Inductive reference :=
| Const (kn : kername)
| Ind (kn : kername) (i : int).

(** The errors: the library that cannot be read, or a reference that is not in the
    environment *)
Inductive error :=
| Unreadable (dp : Kernel.dirpath)
| Not_found.

(** The declaration of the environment that is [kn], with its name *)
Definition env_decl (Σ : Env.global_env) (kn : kername) : option (kername * Env.global_decl) :=
  find (fun '(kn', _) => eqb kn kn') (Env.declarations Σ).

(** ** The instance of a universe polymorphic reference

    As Rocq's [Evd.fresh_global], which gives MetaRocq's quotation the instance of the
    reference: fresh levels, declared in the universes of the program with the
    constraints of the reference on them. They are global levels of no library, hence
    fresh in the environment, whose levels all belong to a library (Rocq names its
    global levels after the library that declares them). Template polymorphic
    inductive types are universe polymorphic in the translation (Translate.v), so they
    get an instance too. *)

Definition fresh_level (i : int) : Level.t :=
  Level.level (UGlobal.make [] "quote" i).

Fixpoint fresh_levels (n : nat) (i : int) : list Level.t :=
  match n with
  | O => []
  | S n => fresh_level i :: fresh_levels n (PrimInt63.add i 1%uint63)
  end.

(** The instance of a reference whose universes are [u], and the universes that it
    adds to those of the environment *)
Definition fresh_instance (u : ulvls_decl) : Instance.t * ContextSet.t :=
  match u with
  | Monomorphic_ctx => ([], ContextSet.empty)
  | Polymorphic_ctx (names, cstrs) =>
    let ls := fresh_levels (List.length names) 0%uint63 in
    let inst := map UnivLvl.of_level ls in
    (inst, (fold_right LevelSet.add LevelSet.empty ls, subst_instance_cstrs inst cstrs))
  end.

Definition decl_ulvls (d : Env.global_decl) : ulvls_decl :=
  match d with
  | Env.ConstantDecl cb => Env.cst_ulvls cb
  | Env.InductiveDecl mib => Env.ind_ulvls mib
  end.

(** The program of the reference [r] in the environment [Σ] *)
Definition reference_program (Σ : Env.global_env) (r : reference) : option Env.program :=
  let kn := match r with Const kn | Ind kn _ => kn end in
  match env_decl Σ kn with
  | None => None
  | Some (kn, d) =>
    let '(u, cs) := fresh_instance (decl_ulvls d) in
    let t := match r with
             | Const _ => tConst kn u
             | Ind _ i => tInd {| inductive_mind := kn; inductive_ind := Translate.nat_of_int i |} u
             end in
    Some ({| Env.ulvls := ContextSet.union cs (Env.ulvls Σ);
             Env.declarations := Env.declarations Σ;
             Env.retroknowledge := Env.retroknowledge Σ |}, t)
  end.

(** With [bypass] (MetaRocq's bypass_qed), the opaque constants have their proofs as
    bodies; without it, they have none, and the opaque proofs are not read *)
Definition quote (bypass : bool) (prims : Pipeline_utils.primitives) (lp : Libraries.loadpath)
  (dp : Kernel.dirpath) (r : reference) : Env.program + error :=
  match Libraries.load read_file bypass lp dp with
  | inr d => inr (Unreadable d)
  | inl e =>
    match reference_program (Library.global_env e) r with
    | Some p => inl (Pipeline_utils.strip_prim_bodies prims p)
    | None => inr Not_found
    end
  end.

(** ** The requests of the plugin *)

Inductive request :=
| QuoteRef (bypass : bool) (prims : Pipeline_utils.primitives) (lp : Libraries.loadpath)
    (dp : Kernel.dirpath) (r : reference)
(** The lines of the report on the arguments of the reader (Reports.v) *)
| Report (args : list PrimString.string).

Inductive response :=
| Program (p : Env.program)
| Failed (e : error)
| Lines (l : list PrimString.string).

Definition entry (r : request) : response :=
  match r with
  | QuoteRef bypass prims lp dp r =>
    match quote bypass prims lp dp r with inl p => Program p | inr e => Failed e end
  | Report args => Lines (Reports.run read_file write_file args)
  end.
