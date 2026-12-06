(* The reader of .vo files as a quoter (the plugin rocq-voreader.plugin, which the
   certirocq command loads with --quoting verified): [quote prims lp dp r] is the
   MetaRocq program of the reference [r] of the library [dp], in the global environment
   of [dp] and of its dependencies, which it reads from the files of the load path [lp]
   (Libraries.v), the constants [prims] that are implemented in C losing their bodies.
   The dune rule compiles it to C with certirocq emit; voreader_stubs.c calls it, and
   gives its result to the compiled compiler and checker as it is, in the heap of the
   compiled reader: it must not point to the arguments, which are OCaml values, so the
   term is built from the names of the environment. *)

From Stdlib Require Import PrimString Uint63 List.
From CertiRocq.VanillaPlugin Require Import CertiRocqVanilla.
From MetaRocq.Utils Require Import ReflectEq.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Template Require Import Ast.
From CertiRocq.Common Require Pipeline_utils.
From CertiRocq.VoReader Require Kernel Library Libraries Translate.
Import ListNotations.

Axiom read_file : PrimString.string -> list PrimString.string.

CertiRocq Register [ read_file => "voreader_read_file" with tinfo ]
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

(** The name of the environment that is [kn] *)
Definition env_name (Σ : Env.global_env) (kn : kername) : option kername :=
  option_map fst (find (fun '(kn', _) => eqb kn kn') (Env.declarations Σ)).

Definition reference_term (Σ : Env.global_env) (r : reference) : option term :=
  match r with
  | Const kn => option_map (fun kn => tConst kn []) (env_name Σ kn)
  | Ind kn i =>
    option_map (fun kn => tInd {| inductive_mind := kn; inductive_ind := Translate.nat_of_int i |} [])
      (env_name Σ kn)
  end.

Definition quote (prims : Pipeline_utils.primitives) (lp : Libraries.loadpath)
  (dp : Kernel.dirpath) (r : reference) : Env.program + error :=
  match Libraries.load read_file lp dp with
  | inr d => inr (Unreadable d)
  | inl e =>
    let Σ := Library.global_env e in
    match reference_term Σ r with
    | Some t => inl (Pipeline_utils.strip_prim_bodies prims (Σ, t))
    | None => inr Not_found
    end
  end.
