(** * Environments of libraries

    The MetaRocq global environment of a sequence of libraries, each translated in the
    environment of the libraries before it (its dependencies): their declarations, in
    their order (as Rocq's Safe_typing.import and Modops.add_module), with the
    instances of their template polymorphic inductive types (TemplateInst.v); the
    universes they declare and the primitive types they register. *)

From Stdlib Require Import ZArith List Uint63.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Levels Universes Environment.
From MetaRocq.Template Require Import Ast.
From CertiRocq.VoReader Require Kernel IntMap Translate TemplateInst.
Import ListNotations.

Module K := Kernel.

Record env := {
  (* The declarations, most recent first, and by name *)
  env_declarations : Env.global_declarations;
  env_map : KernameMap.t Env.global_decl;
  (* The translations of the names of the declarations *)
  env_names : Translate.names;
  (* The template polymorphic inductive types *)
  env_templ : KernameMap.t TemplateInst.template_info;
  (* The tables of opaque proofs of the libraries *)
  env_opaques : list (K.dirpath * IntMap.tree (K.constr * K.delayed_universes));
  env_universes : ContextSet.t;
  env_retroknowledge : Retroknowledge.t }.

Definition empty_env : env :=
  {| env_declarations := [];
     env_map := KernameMap.empty _;
     env_names := IntMap.Leaf;
     env_templ := KernameMap.empty _;
     env_opaques := [];
     env_universes := ContextSet.empty;
     env_retroknowledge := Retroknowledge.empty |}.

Definition lookup (e : env) (kn : kername) : option Env.global_decl :=
  KernameMap.find kn (env_map e).

Definition lookup_templ (e : env) (kn : kername) : option TemplateInst.template_info :=
  KernameMap.find kn (env_templ e).

(** The declaration [d] of kernel name [kn], translated as [kn'] *)
Definition add_decl (kn : K.kername) (kn' : kername) (d : Env.global_decl) (e : env) : env :=
  {| env_declarations := (kn', d) :: env_declarations e;
     env_map := KernameMap.add kn' d (env_map e);
     env_names := Translate.names_add (env_names e) kn kn';
     env_templ := env_templ e;
     env_opaques := env_opaques e;
     env_universes := env_universes e;
     env_retroknowledge := env_retroknowledge e |}.

(** The opaque proofs, from the tables of the libraries, as Rocq forces them
    (Opaqueproof.force_proof): abstracted over the sections closed after them
    (discharged), then with the module substitutions of their constants applied; with
    the universes of their private levels (Translate.private_univs) *)
Definition opaque (e : env) (o : K.opaque) : option (K.constr * Translate.private_univs) :=
  match find (fun '(dp, _) => Translate.dirpath_eqb dp (K.op_library o)) (env_opaques e) with
  | Some (dp, t) => Translate.table_opaque dp t o
  | None => None
  end.

(** The translation of a kernel name, from the names of [e] if it is declared there *)
Definition kname (e : env) : K.kername -> kername := Translate.cached_kername (env_names e).

Definition add_constant (kn : K.kername) (cb : K.constant_body) (e : env) : env :=
  let cb := Translate.constant_body (kname e) Translate.kernel_ind_instance (opaque e) cb in
  let cb := TemplateInst.fix_constant_body (lookup e) (lookup_templ e) cb in
  add_decl kn (Translate.kername kn) (Env.ConstantDecl cb) e.

Definition add_mind (kn : K.kername) (mib : K.mutual_inductive_body) (e : env) : env :=
  let kn' := Translate.kername kn in
  let e := match TemplateInst.template_info_of mib with
           | Some ti =>
             {| env_declarations := env_declarations e;
                env_map := env_map e;
                env_names := env_names e;
                env_templ := KernameMap.add kn' ti (env_templ e);
                env_opaques := env_opaques e;
                env_universes := env_universes e;
                env_retroknowledge := env_retroknowledge e |}
           | None => e
           end in
  let mib := Translate.mutual_inductive_body (kname e) Translate.kernel_ind_instance kn mib in
  let mib := TemplateInst.fix_mutual_inductive_body (lookup e) (lookup_templ e) kn' mib in
  add_decl kn kn' (Env.InductiveDecl mib) e.

Definition add_retro (r : K.retro_action) (e : env) : env :=
  {| env_declarations := env_declarations e;
     env_map := env_map e;
     env_names := env_names e;
     env_templ := env_templ e;
     env_opaques := env_opaques e;
     env_universes := env_universes e;
     env_retroknowledge := Translate.retro_action r (env_retroknowledge e) |}.

(** The library [c], whose table of opaque proofs is [t] *)
Definition add_library (c : K.compiled_library) (t : K.opaque_table) (e : env) : env :=
  let e := {| env_declarations := env_declarations e;
              env_map := env_map e;
              env_names := env_names e;
              env_templ := env_templ e;
              env_opaques := (K.comp_name c, Translate.opaque_map t) :: env_opaques e;
              env_universes := ContextSet.union (Translate.library_universes c) (env_universes e);
              env_retroknowledge := env_retroknowledge e |} in
  Translate.library_fold add_constant add_mind add_retro c e.

Definition global_env (e : env) : Env.global_env :=
  {| Env.ulvls := env_universes e;
     Env.declarations := env_declarations e;
     Env.retroknowledge := env_retroknowledge e |}.
