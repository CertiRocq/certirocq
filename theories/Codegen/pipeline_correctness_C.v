(** * End-to-end correctness of the pipeline with the C code generator

    [CertiRocq_pipeline_correct] in [Compiler/pipeline_correctness.v] goes from a Template
    program to LambdaANF. This file adds the C code generator, with [compile_top_correct] of
    [toplevel_theorems.v]: the C function [body] returns the layout of a value that is related
    to the value of the source program, unless the collector aborts the program. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import ZArith NArith List micromega.Lia.
From compcert Require Import lib.Coqlib lib.Maps lib.Integers common.AST common.Values
     common.Memory common.Globalenvs cfrontend.Ctypes cfrontend.Clight.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Common Require Import Transform.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.Utils Require Import utils.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.algebra
  LambdaANF.bounds LambdaANF.toplevel.
From CertiRocq Require Import metarocq_pipeline pipeline pipeline_correctness.
From CertiRocq.Codegen Require Import toplevel LambdaANF_to_C LambdaANF_to_C_rel
  toplevel_theorems.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env anf_cenv.
From CertiRocq Require Import erasure_inductives erasure_values template_reorder.

Import ListNotations.

(* What the C code generator ran on, when it succeeds on the LambdaANF program [r] *)
Lemma compile_Clight_inv prims (r : LambdaANF_FullTerm) (o : Options) w w' names header prog :
  runState (compile_Clight prims r) o w = (compM.Ret (names, header, prog), w') ->
  exists penv nenv names0 unboxed,
    unboxed_tags (unboxed_ctors o) (anf_cenv r) = compM.Ret unboxed /\
    LambdaANF_to_C.compile (body_name o) bodyId [] (c_args o) penv (anf_exp r) (anf_cenv r)
                           unboxed nenv
    = compM.Ret (names0, header, prog).
Proof.
  destruct r as [[[[[[[[pr penv] cenv] ctag] itag] nenv] fenv] rho] e].
  unfold compile_Clight, Pipeline_utils.LiftErrorLogCertiRocqTrans, Pipeline_utils.timePhase_opt,
    AstCommon.timePhase, anf_exp, anf_cenv.
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put Pipeline_utils.ret compM.runState compM.compM compM.errorT
    Pipeline_utils.debug_msg Pipeline_utils.get_options].
  destruct w.
  destruct (debug o), (Pipeline_utils.time o); cbv beta iota zeta;
    destruct (unboxed_tags _ _) as [msg | unb]; try discriminate;
    destruct (LambdaANF_to_C.compile _ _ _ _ _ _ _ _ _)
      as [msg | [[names0 header0] prog0]] eqn:hcomp; try discriminate;
    intros [= _ <- <- _]; exists penv, nenv, names0, unb; exact (conj eq_refl hcomp).
Qed.

Section EndToEnd.

  (* The source program, the options, and the LambdaANF program that the pipeline produces *)
  Context (next_id : positive) (dbg : bool) (o : Options) (p : Ast.Env.program).
  Context (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
          (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)).
  Context (r : LambdaANF_FullTerm).

  (* The constructors that the C code generator unboxes *)
  Context (unb : M.t unit) (hunb : unboxed_tags (unboxed_ctors o) (anf_cenv r) = compM.Ret unb).

  (* The C program *)
  Context (pc : Clight.program).

  Local Notation ge := (globalenv pc).

  (* Its collector, with the invariant [gc_inv], and its pointer test meet their
     specifications. A call of the collector returns with room, or reaches a state in [aborted]. *)
  Context (gc_inv : heap -> mem -> block -> Z -> Prop) (aborted : Clight.state -> Prop)
          (Hgc : collector_ok (anf_cenv r) unb ge gc_inv aborted)
          (Hptr : is_ptr_spec ge).

  (* The thread info at [tb, tofs] is set up in the memory [m] *)
  Context (tb : block) (tofs : Z) (h : heap) (fs : list frame) (m : mem)
          (Htinfo : tinfo_ok (anf_cenv r) unb ge gc_inv h fs m tb tofs).

  Local Notation tinfo := (Vptr tb (Ptrofs.repr tofs)).

  (* The function [body] of the C program returns the layout of [v] *)
  Definition body_evaluates (v : term.val) : Prop :=
    exists (w : Values.val) (m' : mem),
      call_evaluates pc bodyId [tinfo] m w m' /\
      value_ref_C (anf_cenv r) unb pc v m' w.

  (* The collector aborts the program during the call of [body] *)
  Definition collector_aborts : Prop := collector_aborts_in pc aborted bodyId [tinfo] m.

  (* The C function computes every value that the LambdaANF program computes, unless the
     collector aborts the program *)
  Lemma pipeline_C_refines w w' w'' names header prog :
    direct o = true ->
    (100 <= next_id)%positive ->
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v c t,
      @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
        (Res v) t ->
      body_evaluates v \/ collector_aborts.
  Proof.
    intros hdirect hid hrun hC hmk v c t hev.
    destruct (CertiRocq_pipeline_scoping _ _ _ _ _ _ _ _ _ hdirect hrun)
      as (henv & hcl & hub & habove).
    rewrite henv in hev.
    destruct (compile_Clight_inv _ _ _ _ _ _ _ _ hC) as (penv & nenv & names0 & unb' & hunb' & hcomp).
    rewrite hunb in hunb'. injection hunb' as <-.
    assert (hids : forall x, Ensembles.In var (bound_var (anf_exp r)) x -> (100 <= x)%positive).
    { intros x hx. apply habove in hx. lia. }
    exact (compile_top_correct (fuel := nat) (trace := nat * nat) (anf_cenv r) unb pc gc_inv aborted
             Hgc Hptr tb tofs h fs m Htinfo _ _ _ _ _ _ _ _ hcl hub hids hcomp hmk v c t hev).
  Qed.

  Theorem CertiRocq_pipeline_C_correct w w' w'' names header prog :
    (* We use the ANF translation, and do not register primitives *)
    direct o = true ->
    (* The identifiers below 100 are those of the C code *)
    (100 <= next_id)%positive ->
    (* The pipeline and the C code generator succeed *)
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      exists v_er v_tgt,
        erasure_obseq o p hwt hmap v v_er /\
        eval_eprogram final_wcbv_flags (erased_program o p hwt hmap) v_er /\
        obs_val (erased_tag_map o p hwt hmap) v_er v_tgt /\
        (body_evaluates v_tgt \/ collector_aborts).
  Proof.
    intros hdirect hid hrun hC hmk v hev.
    destruct (CertiRocq_pipeline_correct next_id dbg o p w w' r hwt hmap hdirect hrun v hev)
      as (v_er & v_tgt & c & t & hobs & hev_er & hev_tgt & hv).
    exists v_er, v_tgt. split; [exact hobs|]. split; [exact hev_er|]. split; [exact hv|].
    eapply pipeline_C_refines; eauto.
  Qed.

End EndToEnd.

(** * The theorem on the Rocq program and the C program only *)

(** ** The layout of Rocq values in C *)

Section Layout.

  Context (Σ : Ast.Env.global_env) (ge : Clight.genv) (m : mem).

  (* The numbers of arguments of the constructors of [ind], not counting the parameters *)
  Definition ctor_arities (ind : inductive) : list nat :=
    match Ast.Env.lookup_env Σ (inductive_mind ind) with
    | Some (Ast.Env.InductiveDecl mdecl) =>
      match nth_error (Ast.Env.ind_bodies mdecl) (inductive_ind ind) with
      | Some idecl => map Ast.Env.cstr_arity (Ast.Env.ind_ctors idecl)
      | None => []
      end
    | _ => []
    end.

  (* The number of constructors of [ind] before [c] that have no arguments *)
  Definition constants_before (ind : inductive) (c : nat) : Z :=
    Z.of_nat #|List.filter (fun k => Nat.eqb k 0) (firstn c (ctor_arities ind))|.

  (* The number of constructors of [ind] before [c] that have arguments *)
  Definition blocks_before (ind : inductive) (c : nat) : Z :=
    Z.of_nat #|List.filter (fun k => negb (Nat.eqb k 0)) (firstn c (ctor_arities ind))|.

  (* A pointer to a block with two fields, or three after the apply pass, whose first field
     points to a C function *)
  Definition closure_layout (w : Values.val) : Prop :=
    exists b ofs n ord fb fd,
      w = Vptr b ofs /\ (n = 2 \/ n = 3)%Z /\ (0 <= ord < 1024)%Z /\
      Mem.load Mptr m b (Ptrofs.unsigned ofs - 8) = Some (Vlong (Int64.repr (1024 * n + ord))) /\
      Mem.load Mptr m b (Ptrofs.unsigned ofs) = Some (Vptr fb Ptrofs.zero) /\
      Genv.find_funct_ptr ge fb = Some fd.

  (* A primitive integer is a word. A float or a string is a pointer to a block of its words. *)
  Definition prim_layout (p : primitive_value) (w : Values.val) : Prop :=
    (exists n, prim_word p = Some n /\ w = Vlong n) \/
    (exists ord ns b ofs, prim_block p = Some (ord, ns) /\ w = Vptr b ofs /\
       Mem.load Mptr m b (Ptrofs.unsigned ofs - 8) =
         Some (Vlong (Int64.repr (1024 * Z.of_nat #|ns| + ord))) /\
       (forall i n, nth_error ns i = Some n ->
          Mem.load Mptr m b (Ptrofs.unsigned ofs + 8 * Z.of_nat i) = Some (Vlong n))).

  (* [w] represents the Rocq value [v] in the memory [m]. A value of a data type is the
     constructor [c] of [ind] applied to the parameters [params] and to the arguments [args]. *)
  Inductive layout : Ast.term -> Values.val -> Prop :=
  (* The only constructor of [ind] has one argument: the value is represented as the argument *)
  | layout_unboxed ind u params a w :
      data_inductive Σ ind #|params| ->
      ctor_arities ind = [1] ->
      layout a w ->
      layout (Ast.mkApps (Ast.tConstruct ind 0 u) (params ++ [a])) w
  (* A constructor without arguments is an odd integer *)
  | layout_constant ind c u params :
      data_inductive Σ ind #|params| ->
      nth_error (ctor_arities ind) c = Some 0 ->
      layout (Ast.mkApps (Ast.tConstruct ind c u) params)
                 (Vlong (Int64.repr (2 * constants_before ind c + 1)))
  (* A constructor with arguments is a pointer to the words that represent the arguments.
     The word before them is a header. *)
  | layout_block ind c u params args b ofs ws :
      data_inductive Σ ind #|params| ->
      ctor_arities ind <> [1] ->
      nth_error (ctor_arities ind) c = Some #|args| ->
      args <> [] ->
      Mem.load Mptr m b (Ptrofs.unsigned ofs - 8) =
        Some (Vlong (Int64.repr (1024 * Z.of_nat #|args| + blocks_before ind c))) ->
      (forall i w, nth_error ws i = Some w ->
                   Mem.load Mptr m b (Ptrofs.unsigned ofs + 8 * Z.of_nat i) = Some w) ->
      Forall2 layout args ws ->
      layout (Ast.mkApps (Ast.tConstruct ind c u) (params ++ args)) (Vptr b ofs)
  (* A primitive integer, float or string *)
  | layout_prim v p w :
      template_prim v = Some p ->
      prim_layout p w ->
      layout v w
  (* A primitive array literal is a pointer to the words that represent its default value and
     then its elements. The word before them is a header of ordinal 0. *)
  | layout_array u vs def ty b ofs ws :
      Mem.load Mptr m b (Ptrofs.unsigned ofs - 8) =
        Some (Vlong (Int64.repr (1024 * Z.of_nat (S #|vs|)))) ->
      (forall i w, nth_error ws i = Some w ->
                   Mem.load Mptr m b (Ptrofs.unsigned ofs + 8 * Z.of_nat i) = Some w) ->
      Forall2 layout (def :: vs) ws ->
      layout (Ast.tArray u vs def ty) (Vptr b ofs)
  (* Any other value (a function, a proof, a type, a coinductive value) is a closure *)
  | layout_closure v w :
      ~ data_value Σ v ->
      template_prim v = None ->
      closure_layout w ->
      layout v w.

End Layout.

(** ** The options and the C program *)

(* The options that select only verified passes. All the λ□ optimisations (--lbox-opt) are
   verified: they keep the shape of values (see [erasure_values]). *)
Definition verified_options (o : Options) : Prop :=
  (* The ANF translation, not the CPS one *)
  direct o = true /\
  (* No constants implemented in C *)
  Pipeline_utils.prims o = [] /\
  (* The untyped erasure, without the unsafe passes *)
  enable_typed_erasure (erasure_config o) = false /\
  inductives_extraction (enable_unsafe (erasure_config o)) = false /\
  (* No [Unbox Constructors]: their layout is not that of OCaml *)
  unboxed_ctors o = [].

(* The C program that CertiRocq produces for [p], with the structs of [gc_stack.h], which the
   printed program includes *)
Definition C_program (o : Options) (p : Ast.Env.program) hwt hmap : option Clight.program :=
  match pipeline.compile o p hwt hmap with
  | (compM.Ret (_, _, prog), _) =>
    match make_program bodyId composites (prog_defs prog) with
    | compM.Ret pc => Some pc
    | compM.Err _ => None
    end
  | (compM.Err _, _) => None
  end.

(** ** Lemmas *)

Lemma compile_inv o p hwt hmap names header prog log :
  Pipeline_utils.prims o = [] ->
  pipeline.compile o p hwt hmap = (compM.Ret (names, header, prog), log) ->
  exists w r w' w'',
    runState (CertiRocq_pipeline next_id [] false o p hwt hmap) o w = (compM.Ret r, w') /\
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'').
Proof.
  intros hprims hcomp.
  unfold pipeline.compile, run_pipeline in hcomp.
  destruct (runState (pipeline o p hwt hmap) o _) as [res cinfo] eqn:hrun.
  injection hcomp as -> _.
  unfold pipeline, register_prims in hrun.
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put Pipeline_utils.ret compM.runState compM.compM compM.errorT
    Pipeline_utils.get_options] in hrun.
  rewrite hprims in hrun. cbn [pick_prim_ident] in hrun.
  destruct (CertiRocq_pipeline next_id [] false o p hwt hmap) as [rcp] eqn:hcp.
  cbv beta iota zeta in hrun.
  destruct (rcp o (Build_CompInfo [] [] [])) as [[|r] w'] eqn:h1;
    [cbv beta iota zeta in hrun; discriminate|].
  cbv beta iota zeta in hrun.
  destruct (compile_Clight [] r) as [rcc] eqn:hcc.
  cbv beta iota zeta in hrun.
  exists (Build_CompInfo [] [] []), r, w', cinfo. split.
  - exact h1.
  - rewrite hcc. exact hrun.
Qed.

Lemma repr_fields_words cenv unboxed ge F h m vs b o :
  repr_fields cenv unboxed ge F h m vs b o ->
  exists ws, Forall2 (repr_val cenv unboxed ge F h m) vs ws /\
    forall i w, nth_error ws i = Some w -> Mem.load Mptr m b (o + 8 * Z.of_nat i) = Some w.
Proof.
  induction 1 as [b o|v vs b o w hload hv hfs IH].
  - exists []. split; [constructor|]. intros [] w; discriminate.
  - destruct IH as (ws & hws & hloads). exists (w :: ws). split; [constructor; assumption|].
    intros [|i] w' hi; cbn in hi.
    + injection hi as <-. now rewrite Z.add_0_r.
    + rewrite -(hloads _ _ hi). f_equal. lia.
Qed.

(* The inductive types of the constructor table come from the erased environment *)
Lemma lookup_env_east_inductive {efl : EEnvFlags} Σ kn pack :
  wf_glob Σ ->
  lookup_env_east (inductive_env_east Σ) kn = Some pack ->
  exists mdecl, EGlobalEnv.lookup_env Σ kn = Some (EAst.InductiveDecl mdecl) /\
    pack = AstCommon.ibodies_itypPack (EAst.ind_bodies mdecl).
Proof.
  induction 1 as [|kn' d Σ hwf IH hdecl hfresh]; [discriminate|].
  destruct d as [cb|mdecl]; cbn.
  - intros hl. destruct (IH hl) as (mdecl & hl' & ->). exists mdecl. split; [|reflexivity].
    case: eqb_spec => [heq|_]; [|exact hl'].
    subst kn'. exfalso. exact (EGlobalEnv.lookup_env_Some_fresh hl' hfresh).
  - case: eqb_spec => [heq|hne].
    + intros [= <-]. subst kn'. exists mdecl. split; [|reflexivity].
      first [reflexivity | now rewrite eqb_refl].
    + intros hl. destruct (IH hl) as (mdecl' & hl' & ->). exists mdecl'. split; [|reflexivity].
      first [exact hl' | case: eqb_spec => [heq|_]; [contradiction|exact hl']].
Qed.

Lemma ctor_arities_erased (Σ0 : Ast.Env.global_env) Σe ind mdecl :
  (forall kn sh, erased_shape Σe kn = Some sh -> template_shape Σ0 kn = Some sh) ->
  EGlobalEnv.lookup_env Σe (inductive_mind ind) = Some (EAst.InductiveDecl mdecl) ->
  ctor_arities Σ0 ind = match nth_error (EAst.ind_bodies mdecl) (inductive_ind ind) with
                         | Some b => map EAst.cstr_nargs (EAst.ind_ctors b)
                         | None => []
                         end.
Proof.
  intros hshape hlook.
  have := hshape (inductive_mind ind) _ ltac:(rewrite /erased_shape hlook; reflexivity).
  rewrite /template_shape /ctor_arities.
  destruct Ast.Env.lookup_env as [[|m]|] => //. intros [= heq].
  have := f_equal (fun l => nth_error l (inductive_ind ind)) heq. rewrite !nth_error_map.
  destruct (nth_error (Ast.Env.ind_bodies m) _), (nth_error (EAst.ind_bodies mdecl) _) => //=.
  congruence.
Qed.

Lemma ityp_arities_ibody (b : EAst.one_inductive_body) :
  ityp_arities (AstCommon.ibody_ityp b) = map EAst.cstr_nargs (EAst.ind_ctors b).
Proof. rewrite /ityp_arities /AstCommon.ibody_ityp /= map_map. reflexivity. Qed.

Lemma repr_val_constr_inv cenv unboxed ge F h m tag vs w :
  repr_val cenv unboxed ge F h m (Vconstr tag vs) w ->
  (exists ord, vs = [] /\ ctor_rep_of cenv tag = compM.Ret (Constant ord) /\
     w = Vlong (Int64.repr (constant_value ord))) \/
  (exists ord b ofs, ctor_rep_at cenv unboxed tag (length vs) = compM.Ret (Block ord (length vs)) /\
     w = Vptr b ofs /\
     Mem.load Mptr m b (Ptrofs.unsigned ofs - 8) =
       Some (Vlong (Int64.repr (block_header ord (Z.of_nat (length vs))))) /\
     repr_fields cenv unboxed ge F h m vs b (Ptrofs.unsigned ofs)) \/
  (exists ord v n, vs = [v] /\ ctor_rep_of cenv tag = compM.Ret (Block ord 1) /\
     is_unboxed unboxed tag = true /\ w = Vlong n /\ repr_val cenv unboxed ge F h m v w).
Proof.
  intros hr. inversion hr; subst.
  - left. eexists. split; [reflexivity|]. split; [eassumption|reflexivity].
  - right. left. do 3 eexists. split; [eassumption|]. split; [reflexivity|]. split; eassumption.
  - right. right. do 3 eexists. split; [reflexivity|]. split; [eassumption|].
    split; [eassumption|]. split; [reflexivity|eassumption].
Qed.

(* For a constructor of the environment, [ctor_rep_at] is [ctor_rep_of] *)
Lemma ctor_rep_at_get cenv unboxed tag n info :
  M.get tag cenv = Some info -> ctor_rep_at cenv unboxed tag n = ctor_rep_of cenv tag.
Proof. intros hget. rewrite /ctor_rep_at hget. reflexivity. Qed.

Lemma ctor_rep_of_info cenv tag info r :
  M.get tag cenv = Some info ->
  ctor_rep_of cenv tag = compM.Ret r ->
  (ctor_arity info = 0%N /\ r = Constant (Z.of_N (ctor_ordinal info))) \/
  (ctor_arity info <> 0%N /\ r = Block (Z.of_N (ctor_ordinal info)) (N.to_nat (ctor_arity info))).
Proof.
  intros hget. rewrite /ctor_rep_of hget.
  destruct (ctor_arity info =? 0)%N eqn:ha.
  - destruct (_ <=? _)%Z => //. intros [= <-]. left. split; [now apply N.eqb_eq|reflexivity].
  - destruct (_ <=? _)%Z => //. intros [= <-]. right. split; [now apply N.eqb_neq|reflexivity].
Qed.

Definition primitive_value_of_prim_val (p : EPrimitive.prim_val EAst.term) : option primitive_value :=
  match projT2 p with
  | EPrimitive.primIntModel i => Some (existT _ AstCommon.primInt i)
  | EPrimitive.primFloatModel f => Some (existT _ AstCommon.primFloat f)
  | EPrimitive.primStringModel s => Some (existT _ AstCommon.primString s)
  | EPrimitive.primArrayModel _ => None
  end.

Lemma prim_val_of_primitive_value_inj p p' :
  prim_val_of_primitive_value p = prim_val_of_primitive_value p' -> p = p'.
Proof.
  intros h. have := f_equal primitive_value_of_prim_val h.
  destruct p as [[] x], p' as [[] y]; cbn; congruence.
Qed.

Lemma prim_val_not_array p d vs :
  prim_val_of_primitive_value p <>
  EPrimitive.prim_array {| EPrimitive.array_default := d; EPrimitive.array_value := vs |}.
Proof. destruct p as [[] x]; cbn; discriminate. Qed.

Lemma obs_val_prim_inv tgm t p v :
  obs_val tgm t v -> t = EAst.tPrim (prim_val_of_primitive_value p) -> v = Vprim p.
Proof.
  intros [ind c args tag vs _ _ | t' clo rho fds f env hfun | t' clo rho fds f env g hfun | p'
         | d vs d' vs' _ _] e;
    try discriminate.
  1-2: subst t'; destruct hfun.
  - injection e as e. apply prim_val_of_primitive_value_inj in e. now subst.
  - injection e as e. exfalso. exact (prim_val_not_array p d vs (eq_sym e)).
Qed.

(* The value of an array is the block of its default value and its elements *)
Lemma obs_val_array_inv tgm t d vs v :
  obs_val tgm t v ->
  t = EAst.tPrim (EPrimitive.prim_array
        {| EPrimitive.array_default := d; EPrimitive.array_value := vs |}) ->
  exists d' vs', v = Vconstr array_ctor_tag (d' :: vs') /\ obs_val tgm d d' /\
    Forall2 (obs_val tgm) vs vs'.
Proof.
  intros [ind c args tag vs0 _ _ | t' clo rho fds f env hfun | t' clo rho fds f env g hfun | p'
         | d0 vs0 d' vs' hd hvs] e;
    try discriminate.
  1-2: subst t'; destruct hfun.
  - injection e as e. exfalso. exact (prim_val_not_array p' d vs e).
  - injection e as -> ->. exists d', vs'. now split.
Qed.

(* An erased value headed by a function is a closure with one or two fields after its code *)
Lemma obs_val_headed_fun tgm t v :
  obs_val tgm t v -> headed head_fun t ->
  exists clo rho fds f vs, v = Vconstr clo (Vfun rho fds f :: vs) /\ (#|vs| = 1 \/ #|vs| = 2).
Proof.
  intros [ind c args' tag vs _ _ | t' clo rho fds f env _ | t' clo rho fds f env g _ | p
         | d vs d' vs' _ _]
         (hd & args & e & hh).
  - destruct args as [|a args].
    + cbn in e. subst hd. destruct hh.
    + exfalso. apply (f_equal EAst.isApp) in e.
      rewrite (mkApps_nonnil_isApp hd (a :: args) ltac:(discriminate)) in e. discriminate.
  - exists clo, rho, fds, f, [env]. now split; [|left].
  - exists clo, rho, fds, f, [env; g]. now split; [|right].
  - destruct args as [|a args].
    + cbn in e. subst hd. destruct hh.
    + exfalso. apply (f_equal EAst.isApp) in e.
      rewrite (mkApps_nonnil_isApp hd (a :: args) ltac:(discriminate)) in e. discriminate.
  - destruct args as [|a args].
    + cbn in e. subst hd. destruct hh.
    + exfalso. apply (f_equal EAst.isApp) in e.
      rewrite (mkApps_nonnil_isApp hd (a :: args) ltac:(discriminate)) in e. discriminate.
Qed.

Lemma ctor_rep_of_block_ordinal cenv t ord n :
  ctor_rep_of cenv t = compM.Ret (Block ord n) -> (0 <= ord <= max_block_ordinal)%Z.
Proof.
  rewrite /ctor_rep_of. destruct (M.get t cenv) as [info|]; [|discriminate]. cbv zeta.
  destruct (ctor_arity info =? 0)%N; cbv beta iota.
  - destruct (_ <=? max_constant_ordinal)%Z; discriminate.
  - destruct (_ <=? max_block_ordinal)%Z eqn:hle; [|discriminate].
    intros [= <- _]. split; [lia|]. now apply Z.leb_le.
Qed.

Lemma ctor_rep_at_block_ordinal cenv unboxed t ord n m :
  ctor_rep_at cenv unboxed t m = compM.Ret (Block ord n) -> (0 <= ord <= max_block_ordinal)%Z.
Proof.
  rewrite /ctor_rep_at. destruct (M.get t cenv) eqn:hget.
  - apply ctor_rep_of_block_ordinal.
  - destruct (_ && _ && _).
    + intros [= <- _]. rewrite /max_block_ordinal. lia.
    + apply ctor_rep_of_block_ordinal.
Qed.

Lemma repr_val_closure cenv unboxed ge F h m clo rho fds f vs w :
  #|vs| = 1 \/ #|vs| = 2 ->
  repr_val cenv unboxed ge F h m (Vconstr clo (Vfun rho fds f :: vs)) w -> closure_layout ge m w.
Proof.
  intros hlen hr. inversion hr as [|? ? ord b ofs hrep _ _ _ _ hheader hfields| | | |]; subst;
    [| destruct hlen as [hl|hl]; discriminate hl].
  inversion hfields as [|? ? ? ? w1 hl1 hr1 _]; subst.
  inversion hr1 as [| | |? ? ? fb fd hfd _| |]; subst.
  have hord := ctor_rep_at_block_ordinal _ _ _ _ _ _ hrep. rewrite /max_block_ordinal in hord.
  exists b, ofs, (Z.of_nat #|Vfun rho fds f :: vs|), ord, fb, fd.
  split; [reflexivity|]. split; [cbn [length]; lia|]. split; [lia|].
  split; [|split; [exact hl1|exact hfd]].
  rewrite hheader. reflexivity.
Qed.

Lemma repr_val_prim cenv unboxed ge F h m p w :
  repr_val cenv unboxed ge F h m (Vprim p) w -> prim_layout m p w.
Proof.
  intros hr. inversion hr as [| | | |? n hn|? ord ws b ofs hb _ _ _ _ hheader hwords]; subst.
  - left. exists n. split; [exact hn|reflexivity].
  - right. exists ord, ws, b, ofs. split; [exact hb|]. split; [reflexivity|].
    split; [|exact hwords].
    rewrite hheader. do 3 f_equal.
    rewrite /block_header Z.shiftl_mul_pow2; [|lia]. change (2 ^ 10)%Z with 1024%Z. lia.
Qed.

(* The C value of the value of the erased program is the layout of the Rocq value [v] *)
Lemma vrel_layout {efl : EEnvFlags} (Σ0 : Ast.Env.global_env) Σe cenv ge h m :
  (forall kn sh, erased_shape Σe kn = Some sh -> template_shape Σ0 kn = Some sh) ->
  wf_glob Σe ->
  cenv_extends (top_cenv default_ctor_tag default_ind_tag (inductive_env_east Σe)) cenv ->
  (* The constructor of arrays is not in the table: array literals are blocks of ordinal 0 *)
  M.get array_ctor_tag cenv = None ->
  forall v t, vrel Σ0 (form_unboxed Σ0) (headed head_fun) v t ->
  forall v_tgt w,
    obs_val (top_tgm default_ctor_tag default_ind_tag (inductive_env_east Σe)) t v_tgt ->
    repr_val cenv (M.empty unit) ge (fun _ _ => True) h m v_tgt w ->
    layout Σ0 ge m v w.
Proof.
  intros hshape hwfg hext harr.
  apply (vrel_ind' Σ0 (form_unboxed Σ0) (headed head_fun) (fun v t => forall v_tgt w,
    obs_val (top_tgm default_ctor_tag default_ind_tag (inductive_env_east Σe)) t v_tgt ->
    repr_val cenv (M.empty unit) ge (fun _ _ => True) h m v_tgt w -> layout Σ0 ge m v w)).
  - (* A constructor of a data type *)
    intros ind c u params args ts t hd ha hargs IH hf v_tgt w hobs hrepr.
    have hlen := Forall2_length hargs.
    destruct hf as [[h1 ->] | [hn1 ->]];
      change (ind_arities Σ0 ind) with (ctor_arities Σ0 ind) in *.
    + (* Unboxed: the C value is that of the argument *)
      rewrite h1 in ha.
      destruct args as [|a [|]]; cbn in hlen; try discriminate.
      destruct c as [|[|c]]; cbn in ha; try discriminate.
      inversion IH as [|? ? ? ? hP _]; subst.
      apply layout_unboxed; [exact hd|exact h1|exact (hP v_tgt w hobs hrepr)].
    + (* A constant or a block *)
      inversion hobs as [? ? ? tag vs htag hvs| ? ? ? ? ? ? hfun| ? ? ? ? ? ? ? hfun| |]; subst;
        [|destruct hfun..].
      have hlenv := Forall2_length hvs.
      (* Its arity and its ordinal in the constructor table *)
      destruct (convert_env_ctor _ _ _ _ _ _ (wf_env_inductive _ hwfg) htag)
        as (pack & ity & k & info & hpack & hity & hk & hinfo & harity & hord).
      apply hext in hinfo.
      destruct (lookup_env_east_inductive _ _ _ hwfg hpack) as (mdecl & hlook & ->).
      rewrite /AstCommon.ibodies_itypPack nth_error_map in hity.
      destruct (nth_error (EAst.ind_bodies mdecl) (inductive_ind ind)) as [b|] eqn:hb;
        [|discriminate].
      injection hity as <-. rewrite ityp_arities_ibody in hk hord.
      have harities : ctor_arities Σ0 ind = map EAst.cstr_nargs (EAst.ind_ctors b).
      { rewrite (ctor_arities_erased _ _ _ _ hshape hlook) hb. reflexivity. }
      rewrite harities in ha. rewrite ha in hk. injection hk as <-.
      destruct (repr_val_constr_inv _ _ _ _ _ _ _ _ _ hrepr)
        as [(ord & -> & hrep & ->) | [(ord & b0 & ofs & hrep & -> & hheader & hfields) |
                                       (? & ? & ? & _ & _ & hunb & _)]];
        [| | discriminate hunb].
      * (* Without arguments *)
        destruct (ctor_rep_of_info _ _ _ _ hinfo hrep) as [[ha0 [= ->]] | [_ ?]]; [|discriminate].
        destruct args; [|cbn in hlen, hlenv; lia]. rewrite app_nil_r.
        have -> : constant_value (Z.of_N (ctor_ordinal info)) =
                  (2 * constants_before Σ0 ind c + 1)%Z.
        { rewrite /constant_value hord /constants_before harities /ordinal_after Nat.eqb_refl.
          cbv beta iota. lia. }
        apply layout_constant; [exact hd|]. rewrite harities. exact ha.
      * (* With arguments *)
        rewrite (ctor_rep_at_get _ _ _ _ _ hinfo) in hrep.
        destruct (ctor_rep_of_info _ _ _ _ hinfo hrep) as [[_ ?] | [hne [= -> hlenvs]]];
          [discriminate|].
        have hne' : #|args| <> 0.
        { intros h0. apply hne. rewrite harity h0. reflexivity. }
        destruct (repr_fields_words _ _ _ _ _ _ _ _ _ hfields) as (ws & hws & hloads).
        apply layout_block with (ws := ws).
        -- exact hd.
        -- exact hn1.
        -- rewrite harities. exact ha.
        -- intros ->. exact (hne' eq_refl).
        -- rewrite hheader. do 3 f_equal.
           rewrite /block_header Z.shiftl_mul_pow2; [|lia].
           change (2 ^ 10)%Z with 1024%Z.
           rewrite hord /blocks_before harities /ordinal_after.
           have -> : Nat.eqb #|args| 0 = false by apply Nat.eqb_neq.
           cbv beta iota. lia.
        -- exact hloads.
        -- (* The arguments *)
           clear -IH hvs hws.
           induction IH as [|a t0 args ts hP _ IHl] in vs, ws, hvs, hws |- *.
           ++ inversion hvs; subst. inversion hws; subst. constructor.
           ++ inversion hvs as [|? v1 ? vs' hv1 hvs']; subst.
              inversion hws as [|? w1 ? ws' hw1 hws']; subst.
              constructor; [exact (hP v1 w1 hv1 hw1)|exact (IHl _ hvs' _ hws')].
  - (* A primitive integer, float or string *)
    intros v p0 hp v_tgt w hobs hrepr.
    rewrite (obs_val_prim_inv _ _ p0 _ hobs eq_refl) in hrepr.
    exact (layout_prim _ _ _ _ _ _ hp (repr_val_prim _ _ _ _ _ _ _ _ hrepr)).
  - (* Any other value *)
    intros v t hnd hnp ho v_tgt w hobs hrepr.
    destruct (obs_val_headed_fun _ _ _ hobs ho) as (clo & rho & fds & f & vs & -> & hlen).
    exact (layout_closure _ _ _ _ _ hnd hnp
             (repr_val_closure _ _ _ _ _ _ _ _ _ _ _ _ hlen hrepr)).
  - (* A primitive array literal: the block of its default value and its elements *)
    intros u vs def ty def' vs' _ IHd _ IHvs v_tgt w hobs hrepr.
    destruct (obs_val_array_inv _ _ _ _ _ hobs eq_refl) as (d' & vs'' & -> & hd & hvs).
    destruct (repr_val_constr_inv _ _ _ _ _ _ _ _ _ hrepr)
      as [(ord & hnil & _ & _) | [(ord & b0 & ofs & hrep & -> & hheader & hfields) |
                                  (? & ? & ? & _ & hrep & _)]];
      [discriminate hnil| |rewrite /ctor_rep_of harr in hrep; discriminate hrep].
    rewrite /ctor_rep_at harr Pos.eqb_refl /= in hrep. injection hrep as <-.
    destruct (repr_fields_words _ _ _ _ _ _ _ _ _ hfields) as (ws & hws & hloads).
    apply layout_array with (ws := ws).
    + rewrite hheader. do 3 f_equal.
      have hl1 := Forall2_length IHvs. have hl2 := Forall2_length hvs.
      rewrite /block_header Z.shiftl_mul_pow2; [|lia].
      change (2 ^ 10)%Z with 1024%Z. cbn [length]. lia.
    + exact hloads.
    + inversion hws as [|? w1 ? ws' hw1 hws']; subst.
      constructor; [exact (IHd _ _ hd hw1)|].
      clear -IHvs hvs hws'.
      induction IHvs as [|a t0 vs ts hP _ IHl] in vs'', ws', hvs, hws' |- *.
      * inversion hvs; subst. inversion hws'; subst. constructor.
      * inversion hvs as [|? v1 ? vs2 hv1 hvs2]; subst.
        inversion hws' as [|? w1 ? ws2 hw1 hws2]; subst.
        constructor; [exact (hP v1 w1 hv1 hw1)|exact (IHl _ hvs2 _ hws2)].
Qed.

(** ** The theorem *)

(* For a Rocq program [p] that computes a value [v], the C function [body] returns the layout
   of [v], unless memory runs out. The constructors of [v] and of the
   environment are reordered by the inductive mapping of the options ([Extract Inductive]),
   as the C program numbers them ([reorder_term], [reorder_genv]). *)
Theorem CertiRocq_C_correct (o : Options) (p : Ast.Env.program) (pc : Clight.program)
    gc_inv tb tofs h m v
    (* [p] is well-typed *)
    (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥)
    (* The inductive mapping of [o] is well-formed *)
    (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o)) :
  (* CertiRocq, with the verified passes only, compiles [p] to [pc] *)
  verified_options o ->
  C_program o p hwt hmap = Some pc ->
  (* The collector and the pointer test of the runtime meet their specifications, and the
     thread info at [tb, tofs] is set up in the memory [m] *)
  (forall cenv, collector_ok cenv (M.empty unit) (globalenv pc) gc_inv (gc_oom (globalenv pc))) ->
  is_ptr_spec (globalenv pc) ->
  (forall cenv, tinfo_ok cenv (M.empty unit) (globalenv pc) gc_inv h [] m tb tofs) ->
  (* [p] evaluates to [v] *)
  TemplateProgram.eval_template_program p v ->
  (* [body] returns the layout of [v], or the collector reports that memory ran out *)
  let im := Pipeline_utils.inductives_mapping o in
  (exists w m', call_evaluates pc bodyId [Vptr tb (Ptrofs.repr tofs)] m w m' /\
                layout (reorder_genv im p.1) (globalenv pc) m' (reorder_term im v) w) \/
  collector_aborts_in pc (gc_oom (globalenv pc)) bodyId [Vptr tb (Ptrofs.repr tofs)] m.
Proof.
  intros [hdirect [hprims [htyped [hunsafe hunbox]]]] hC hgc hptr htinfo hev im.
  move: hC. rewrite /C_program.
  destruct (pipeline.compile o p hwt hmap) as [[msg|[[names header] prog]] log] eqn:hcomp;
    [intros [=]|].
  destruct (make_program bodyId composites (prog_defs prog)) as [msg|pc'] eqn:hmk;
    [intros [=]|].
  intros [= <-].
  destruct (compile_inv _ _ _ _ _ _ _ _ hprims hcomp) as (w & r & w' & w'' & hrun & hcl).
  have hwf := CertiRocq_pipeline_wf _ _ _ _ _ _ _ _ _ hdirect hrun.
  have hcenv := CertiRocq_pipeline_cenv _ _ _ _ _ _ _ _ _ hdirect hrun.
  have hunb : unboxed_tags (unboxed_ctors o) (anf_cenv r) = compM.Ret (M.empty unit)
    by rewrite hunbox.
  destruct (CertiRocq_pipeline_C_correct next_id false o p hwt hmap r (M.empty unit) hunb pc' gc_inv
              _ (hgc (anf_cenv r)) hptr tb tofs h [] m (htinfo (anf_cenv r)) w w' w'' names header
              prog hdirect (Pos.le_refl _) hrun hcl hmk v hev)
    as (v_er & v_tgt & _ & hev_er & hobs & [(w0 & m' & hcall & h' & hrepr) | habort]).
  - left. exists w0, m'. split; [exact hcall|].
    destruct (erased_value o p hwt hmap v htyped hunsafe hev) as (v_e & hev_e & hrel).
    destruct hev_er as [hev_er], hev_e as [hev_e].
    have heq := EWcbvEval.eval_deterministic hev_er hev_e. subst v_e.
    exact (vrel_layout (reorder_genv im p.1) (erased_program o p hwt hmap).1 (anf_cenv r)
             (globalenv pc') h' m'
             (fun kn sh => erased_program_shape o p hwt hmap kn sh htyped hunsafe)
             (proj1 hwf) hcenv (CertiRocq_pipeline_array_tag _ _ _ _ _ _ _ _ _ hdirect hrun)
             _ v_er hrel v_tgt w0 hobs hrepr).
  - right. exact habort.
Qed.
