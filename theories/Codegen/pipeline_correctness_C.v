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
From MetaRocq.Template Require Typing.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder.
From CertiRocq.Codegen Require Import toplevel LambdaANF_to_C LambdaANF_to_C_rel
  toplevel_theorems.
From MetaRocq.Template Require WfAst TypingWf.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC TemplateToPCUICWcbvEval.
From MetaRocq.PCUIC Require PCUICAstUtils.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env anf_cenv.
From CertiRocq Require Import erasure_inductives.

Import ListNotations.

(* What the C code generator ran on, when it succeeds on the LambdaANF program [r] *)
Lemma compile_Clight_inv prims (r : LambdaANF_FullTerm) (o : Options) w w' names header prog :
  runState (compile_Clight prims r) o w = (compM.Ret (names, header, prog), w') ->
  exists penv nenv names0,
    LambdaANF_to_C.compile (body_name o) bodyId [] (c_args o) penv (anf_exp r) (anf_cenv r) nenv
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
    (destruct (LambdaANF_to_C.compile _ _ _ _ _ _ _ _)
       as [msg | [[names0 header0] prog0]] eqn:hcomp; [discriminate |]);
    intros [= _ <- <- _]; exists penv, nenv, names0; exact hcomp.
Qed.

Section EndToEnd.

  (* The source program, the options, and the LambdaANF program that the pipeline produces *)
  Context (next_id : positive) (dbg : bool) (o : Options) (p : Ast.Env.program).
  Context (r : LambdaANF_FullTerm).

  (* The C program *)
  Context (pc : Clight.program).

  Local Notation ge := (globalenv pc).

  (* Its collector, with the invariant [gc_inv], and its pointer test meet their
     specifications. A call of the collector returns with room, or it aborts the program. *)
  Context (gc_inv : heap -> mem -> block -> Z -> Prop)
          (Hgc : collector_ok (anf_cenv r) ge gc_inv (gc_aborted pc))
          (Hptr : is_ptr_spec ge).

  (* The thread info at [tb, tofs] is set up in the memory [m] *)
  Context (tb : block) (tofs : Z) (h : heap) (fs : list frame) (m : mem)
          (Htinfo : tinfo_ok (anf_cenv r) ge gc_inv h fs m tb tofs).

  Local Notation tinfo := (Vptr tb (Ptrofs.repr tofs)).

  (* The function [body] of the C program returns the layout of [v] *)
  Definition body_evaluates (v : term.val) : Prop :=
    exists (w : Values.val) (m' : mem),
      call_evaluates pc bodyId [tinfo] m w m' /\
      value_ref_C (anf_cenv r) pc v m' w.

  (* The collector aborts the program during the call of [body] *)
  Definition collector_aborts : Prop := collector_aborts_in pc bodyId [tinfo] m.

  (* The C function computes every value that the LambdaANF program computes, unless the
     collector aborts the program *)
  Lemma pipeline_C_refines w w' w'' names header prog :
    direct o = true ->
    (100 <= next_id)%positive ->
    runState (CertiRocq_pipeline next_id [] dbg p) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v c t,
      @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
        (Res v) t ->
      body_evaluates v \/ collector_aborts.
  Proof.
    intros hdirect hid hrun hC hmk v c t hev.
    destruct (CertiRocq_pipeline_scoping _ _ _ _ _ _ _ hdirect hrun)
      as (henv & hcl & hub & habove).
    rewrite henv in hev.
    destruct (compile_Clight_inv _ _ _ _ _ _ _ _ hC) as (penv & nenv & names0 & hcomp).
    assert (hids : forall x, Ensembles.In var (bound_var (anf_exp r)) x -> (100 <= x)%positive).
    { intros x hx. apply habove in hx. lia. }
    exact (compile_top_correct (fuel := nat) (trace := nat * nat) (anf_cenv r) pc gc_inv Hgc Hptr
             tb tofs h fs m Htinfo _ _ _ _ _ _ _ _ hcl hub hids hcomp hmk v c t hev).
  Qed.

  Theorem CertiRocq_pipeline_C_correct w w' w'' names header prog :
    (* The source program is well-typed *)
    wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o) ->
    ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
    (* We use the ANF translation, and do not register primitives *)
    direct o = true ->
    (* The identifiers below 100 are those of the C code *)
    (100 <= next_id)%positive ->
    (* The pipeline and the C code generator succeed *)
    runState (CertiRocq_pipeline next_id [] dbg p) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      exists v_er v_tgt,
        erasure_obseq o p v v_er /\
        eval_eprogram final_wcbv_flags (erased_program o p) v_er /\
        obs_val (erased_tag_map o p) v_er v_tgt /\
        (body_evaluates v_tgt \/ collector_aborts).
  Proof.
    intros hmap hwt hdirect hid hrun hC hmk v hev.
    destruct (CertiRocq_pipeline_correct next_id dbg o p w w' r hmap hwt hdirect hrun v hev)
      as (v_er & v_tgt & c & t & hobs & hev_er & hev_tgt & hv).
    exists v_er, v_tgt. split; [exact hobs|]. split; [exact hev_er|]. split; [exact hv|].
    eapply pipeline_C_refines; eauto.
  Qed.

  (* For a program that computes a value of a first-order inductive type, the C function
     returns the layout of the tree of constructors of the source value, unless the
     collector aborts the program *)
  Theorem CertiRocq_pipeline_C_firstorder w w' w'' names header prog i u args :
    (* The source program is well-typed *)
    wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o) ->
    ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
    (* We use the ANF translation, and do not register primitives *)
    direct o = true ->
    (* The erased program has no axioms nor primitive arrays *)
    wf_eprogram (certirocq_flags env_flags) (erased_program o p) ->
    (* Only the verified erasure passes are used, without inductive mappings *)
    enable_typed_erasure (erasure_config o) = false ->
    enable_unsafe (erasure_config o) = no_unsafe_passes ->
    Pipeline_utils.inductives_mapping o = [] ->
    (* The source program computes a value of a first-order inductive type *)
    ErasureFirstorder.axiom_free p.1 ->
    ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
        (Ast.mkApps (Ast.tInd i u) args) ∥ ->
    ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
    (* The identifiers below 100 are those of the C code *)
    (100 <= next_id)%positive ->
    (* The pipeline and the C code generator succeed *)
    runState (CertiRocq_pipeline next_id [] dbg p) o w = (compM.Ret r, w') ->
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
    make_program bodyId composites (prog_defs prog) = compM.Ret pc ->
    forall v,
      eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) v ->
      exists v_tgt,
        fo_value_ref (erased_program o p).1 (erased_tag_map o p)
          (ErasureCorrectness.compile_value_box (pcuic_env p) (pcuic_term p v) []) v_tgt /\
        (body_evaluates v_tgt \/ collector_aborts).
  Proof.
    intros hmap hwt hdirect hwf htyped hunsafe himap hax hty hfo hid hrun hC hmk v hev.
    destruct (CertiRocq_pipeline_firstorder next_id dbg o p w i u args hmap hwt hdirect hwf
                htyped hunsafe himap hax hty hfo) as (r0 & w0 & hrun0 & hcorr).
    rewrite hrun in hrun0. injection hrun0 as <- <-.
    destruct (hcorr v hev) as (v_tgt & c & t & hev_tgt & hv).
    exists v_tgt. split; [exact hv|]. eapply pipeline_C_refines; eauto.
  Qed.

End EndToEnd.

(** * The theorem on the Rocq program and the C program only

    [CertiRocq_C_correct] states the end-to-end theorem without the intermediate programs: for
    a Rocq program that computes a value of a first-order inductive type, the C function [body]
    returns the layout of that value, computed from the declarations of the Rocq program,
    unless the collector aborts the program. *)

(** ** The layout of Rocq values in C *)

Section Layout.

  Context (Σ : Ast.Env.global_env) (m : mem).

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

  (* [w] represents the Rocq value [v] in the memory [m]. The value is the constructor [c] of
     [ind] applied to the parameters [params] and to the arguments [args]. *)
  Inductive layout : Ast.term -> Values.val -> Prop :=
  (* The only constructor of [ind] has one argument: the value is represented as the argument *)
  | layout_unboxed ind u params a w :
      ctor_arities ind = [1] ->
      layout a w ->
      layout (Ast.mkApps (Ast.tConstruct ind 0 u) (params ++ [a])) w
  (* A constructor without arguments is an odd integer *)
  | layout_constant ind c u params :
      nth_error (ctor_arities ind) c = Some 0 ->
      layout (Ast.mkApps (Ast.tConstruct ind c u) params)
             (Vlong (Int64.repr (2 * constants_before ind c + 1)))
  (* A constructor with arguments is a pointer to the words that represent the arguments.
     The word before them is a header. *)
  | layout_block ind c u params args b ofs ws :
      ctor_arities ind <> [1] ->
      nth_error (ctor_arities ind) c = Some #|args| ->
      args <> [] ->
      Mem.load Mptr m b (Ptrofs.unsigned ofs - 8) =
        Some (Vlong (Int64.repr (1024 * Z.of_nat #|args| + blocks_before ind c))) ->
      (forall i w, nth_error ws i = Some w ->
                   Mem.load Mptr m b (Ptrofs.unsigned ofs + 8 * Z.of_nat i) = Some w) ->
      Forall2 layout args ws ->
      layout (Ast.mkApps (Ast.tConstruct ind c u) (params ++ args)) (Vptr b ofs).

End Layout.

(** ** The options and the C program *)

(* The options that select only verified passes *)
Definition verified_options (o : Options) : Prop :=
  (* The ANF translation, not the CPS one *)
  direct o = true /\
  (* No constants implemented in C *)
  Pipeline_utils.prims o = [] /\
  (* No [Extract Inductive] *)
  Pipeline_utils.inductives_mapping o = [] /\
  (* The untyped erasure, without the unsafe passes *)
  enable_typed_erasure (erasure_config o) = false /\
  enable_unsafe (erasure_config o) = no_unsafe_passes.

(* The C program that CertiRocq produces for [p], with the structs of [gc_stack.h], which the
   printed program includes *)
Definition C_program (o : Options) (p : Ast.Env.program) : option Clight.program :=
  match pipeline.compile o p with
  | (compM.Ret (_, _, prog), _) =>
    match make_program bodyId composites (prog_defs prog) with
    | compM.Ret pc => Some pc
    | compM.Err _ => None
    end
  | (compM.Err _, _) => None
  end.

(** ** Lemmas *)

Lemma compile_inv o p names header prog log :
  Pipeline_utils.prims o = [] ->
  pipeline.compile o p = (compM.Ret (names, header, prog), log) ->
  exists w r w' w'',
    runState (CertiRocq_pipeline next_id [] false p) o w = (compM.Ret r, w') /\
    runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'').
Proof.
  intros hprims hcomp.
  unfold pipeline.compile, run_pipeline in hcomp.
  destruct (runState (pipeline p) o _) as [res cinfo] eqn:hrun.
  injection hcomp as -> _.
  unfold pipeline, register_prims in hrun.
  cbv beta iota zeta delta [Monad.bind Monad.ret compM.MonadErrorT compM.MonadState compM.ask
    compM.get compM.put Pipeline_utils.ret compM.runState compM.compM compM.errorT
    Pipeline_utils.get_options] in hrun.
  rewrite hprims in hrun. cbn [pick_prim_ident] in hrun.
  destruct (CertiRocq_pipeline next_id [] false p) as [rcp] eqn:hcp.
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

(* A tree of constructors that [compile_value_box] computes comes from a constructor applied
   to arguments *)
Lemma compile_value_box_construct Σ t acc ind c args :
  ErasureCorrectness.compile_value_box Σ t acc = EAst.tConstruct ind c args ->
  exists u l npars,
    t = PCUICAst.mkApps (PCUICAst.tConstruct ind c u) l /\
    ErasureCorrectness.pcuic_lookup_inductive_pars Σ ind = Some npars /\
    args = skipn npars (map (fun a => ErasureCorrectness.compile_value_box Σ a []) l ++ acc).
Proof.
  induction t in acc |- *; cbn; try discriminate.
  - intros h. destruct (IHt1 _ h) as (u & l & npars & -> & hnp & ->).
    exists u, (l ++ [t2])%list, npars. rewrite PCUICAstUtils.mkApps_app /=. split; [reflexivity|].
    split; [exact hnp|]. now rewrite map_app /= -app_assoc.
  - destruct ErasureCorrectness.pcuic_lookup_inductive_pars as [npars|] eqn:hnp; [|discriminate].
    intros [= <- <- <-]. eexists _, [], npars. split; [reflexivity|]. split; [exact hnp|reflexivity].
Qed.

(* A Template term that is translated to a constructor applied to arguments *)
Lemma trans_construct Σ0 Σt t ind c u l :
  WfAst.wf Σ0 t ->
  TemplateToPCUIC.trans Σt t = PCUICAst.mkApps (PCUICAst.tConstruct ind c u) l ->
  ∑ lt, (t = Ast.mkApps (Ast.tConstruct ind c u) lt) ×
    (l = map (TemplateToPCUIC.trans Σt) lt) × All (WfAst.wf Σ0) lt.
Proof.
  intros hwf heq.
  destruct t as [| | | | | | | | f args | | | i k u0 | | | | | | | |]; cbn in heq;
    try (apply (f_equal PCUICAstUtils.head) in heq;
         rewrite PCUICAstUtils.head_mkApps in heq; cbn in heq;
         try (match type of heq with
              | context [PCUICProgram.TransLookup.lookup_inductive ?a ?b] =>
                destruct (PCUICProgram.TransLookup.lookup_inductive a b) as [[]|]
              end; cbn in heq);
         discriminate).
  - (* An application: its head is the constructor *)
    apply WfAst.wf_inv in hwf as [[[hnapp hne] hwff] hwfargs].
    have hhead := f_equal PCUICAstUtils.head heq.
    rewrite !PCUICAstUtils.head_mkApps in hhead.
    destruct f as [| | | | | | | | f' args' | | | i k u0 | | | | | | | |];
      cbn in hhead, hnapp;
      try (match type of hhead with
           | context [PCUICProgram.TransLookup.lookup_inductive ?a ?b] =>
             destruct (PCUICProgram.TransLookup.lookup_inductive a b) as [[]|]
           end; cbn in hhead);
      try discriminate.
    injection hhead as -> -> ->.
    apply PCUICAstUtils.mkApps_eq_inj in heq as [_ <-]; [|reflexivity|reflexivity].
    exists args. destruct args as [|a args]; [now elim hne|].
    split; [reflexivity|]. split; [reflexivity|exact hwfargs].
  - (* A constructor without arguments *)
    induction l as [|a l _] using rev_ind.
    + cbn in heq. injection heq as -> -> ->.
      exists []. split; [reflexivity|]. split; [reflexivity|constructor].
    + rewrite PCUICAstUtils.mkApps_app in heq. cbn in heq. discriminate.
Qed.

Lemma repr_fields_words cenv ge F h m vs b o :
  repr_fields cenv ge F h m vs b o ->
  exists ws, Forall2 (repr_val cenv ge F h m) vs ws /\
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

Lemma ctor_arities_erased (p : Ast.Env.program) Σe ind mdecl :
  (forall kn sh, erased_shape Σe kn = Some sh -> template_shape p.1 kn = Some sh) ->
  EGlobalEnv.lookup_env Σe (inductive_mind ind) = Some (EAst.InductiveDecl mdecl) ->
  ctor_arities p.1 ind = match nth_error (EAst.ind_bodies mdecl) (inductive_ind ind) with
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

Ltac unfold_option_monad :=
  cbv beta iota zeta delta [ExtLib.Structures.Monad.bind ExtLib.Structures.Monad.ret
    ExtLib.Data.Monads.OptionMonad.Monad_option].

Ltac unfold_lookup_constructor :=
  rewrite /ErasureFirstorder.is_unboxable_ctor /EGlobalEnv.lookup_constructor
    /EGlobalEnv.lookup_inductive /EGlobalEnv.lookup_minductive;
  cbn -[EGlobalEnv.lookup_env]; unfold_option_monad.

Lemma is_unboxable_ctor_lookup Σe ind c :
  ErasureFirstorder.is_unboxable_ctor Σe ind c ->
  exists mdecl, EGlobalEnv.lookup_env Σe (inductive_mind ind) = Some (EAst.InductiveDecl mdecl).
Proof.
  destruct c as [|c]; [|done].
  unfold_lookup_constructor.
  destruct (EGlobalEnv.lookup_env Σe (inductive_mind ind)) as [[cb|mdecl]|];
    cbv beta iota; [done| |done].
  intros _. now exists mdecl.
Qed.

Lemma is_unboxable_ctor_true Σe ind c mdecl :
  EGlobalEnv.lookup_env Σe (inductive_mind ind) = Some (EAst.InductiveDecl mdecl) ->
  ErasureFirstorder.is_unboxable_ctor Σe ind c ->
  c = 0 /\ exists b, nth_error (EAst.ind_bodies mdecl) (inductive_ind ind) = Some b /\
    map EAst.cstr_nargs (EAst.ind_ctors b) = [1].
Proof.
  intros hlook hunb. destruct c as [|c]; [|discriminate hunb]. split; [reflexivity|].
  move: hunb. unfold_lookup_constructor. rewrite hlook. cbv beta iota.
  destruct (nth_error (EAst.ind_bodies mdecl) (inductive_ind ind)) as [b|]; cbv beta iota;
    [|done].
  destruct (EAst.ind_ctors b) as [|cd cds] eqn:hcs; cbv beta iota; [done|].
  rewrite /EUnboxing.unboxable hcs.
  destruct cds as [|cd' cds]; [|done].
  intros hu. exists b. split; [reflexivity|]. rewrite hcs /=.
  destruct (EAst.cstr_nargs cd) as [|[|n]]; [discriminate hu|reflexivity|discriminate hu].
Qed.

Lemma is_unboxable_ctor_one Σe ind mdecl b :
  EGlobalEnv.lookup_env Σe (inductive_mind ind) = Some (EAst.InductiveDecl mdecl) ->
  nth_error (EAst.ind_bodies mdecl) (inductive_ind ind) = Some b ->
  map EAst.cstr_nargs (EAst.ind_ctors b) = [1] ->
  ErasureFirstorder.is_unboxable_ctor Σe ind 0.
Proof.
  intros hlook hb hcs.
  unfold_lookup_constructor. rewrite hlook. cbv beta iota. rewrite hb. cbv beta iota.
  destruct (EAst.ind_ctors b) as [|cd [|cd' cds]] eqn:hcs'; cbn in hcs; try discriminate.
  injection hcs as hn. cbv beta iota.
  rewrite /EUnboxing.unboxable hcs' /= hn. reflexivity.
Qed.

Lemma ityp_arities_ibody (b : EAst.one_inductive_body) :
  ityp_arities (AstCommon.ibody_ityp b) = map EAst.cstr_nargs (EAst.ind_ctors b).
Proof. rewrite /ityp_arities /AstCommon.ibody_ityp /= map_map. reflexivity. Qed.

Lemma repr_val_constr_inv cenv ge F h m tag vs w :
  repr_val cenv ge F h m (Vconstr tag vs) w ->
  (exists ord, vs = [] /\ ctor_rep_of cenv tag = compM.Ret (Constant ord) /\
     w = Vlong (Int64.repr (constant_value ord))) \/
  (exists ord b ofs, ctor_rep_of cenv tag = compM.Ret (Block ord (length vs)) /\ w = Vptr b ofs /\
     Mem.load Mptr m b (Ptrofs.unsigned ofs - 8) =
       Some (Vlong (Int64.repr (block_header ord (Z.of_nat (length vs))))) /\
     repr_fields cenv ge F h m vs b (Ptrofs.unsigned ofs)).
Proof.
  intros hr. inversion hr; subst.
  - left. eexists. split; [reflexivity|]. split; [eassumption|reflexivity].
  - right. do 3 eexists. split; [eassumption|]. split; [reflexivity|]. split; eassumption.
Qed.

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

(* Induction on [fo_value_ref], with the property for the arguments of constructors *)
Lemma fo_value_ref_ind' Σ tgm (P : EAst.term -> val -> Prop) :
  (forall ind c a v, ErasureFirstorder.is_unboxable_ctor Σ ind c -> fo_value_ref Σ tgm a v ->
     P a v -> P (EAst.tConstruct ind c [a]) v) ->
  (forall ind c args tag vs,
     ~~ (ErasureFirstorder.is_unboxable_ctor Σ ind c && (#|args| =? 1)%nat) ->
     dcon_to_tag (dcon_of_con ind c) tgm = Some tag ->
     Forall2 (fo_value_ref Σ tgm) args vs -> Forall2 P args vs ->
     P (EAst.tConstruct ind c args) (Vconstr tag vs)) ->
  forall t v, fo_value_ref Σ tgm t v -> P t v.
Proof.
  intros hunb hcon. fix IH 3.
  intros t v [ind c a v' hu hfo | ind c args tag vs hnu htag hvs].
  - exact (hunb ind c a v' hu hfo (IH a v' hfo)).
  - apply (hcon ind c args tag vs hnu htag hvs).
    clear -IH hvs. revert args vs hvs. fix aux 3.
    intros args vs [|t0 v0 ts vs0 h0 hvs0]; [constructor|].
    constructor; [exact (IH t0 v0 h0)|exact (aux ts vs0 hvs0)].
Qed.

(* The C value of a first-order value is its layout. [t] is the erased value. *)
Lemma fo_value_ref_layout {efl : EEnvFlags} (p : Ast.Env.program) Σe cenv ge h m :
  (forall kn sh, erased_shape Σe kn = Some sh -> template_shape p.1 kn = Some sh) ->
  wf_glob Σe ->
  cenv_extends (top_cenv default_ctor_tag default_ind_tag (inductive_env_east Σe)) cenv ->
  forall t v_tgt,
    fo_value_ref Σe (top_tgm default_ctor_tag default_ind_tag (inductive_env_east Σe)) t v_tgt ->
  forall v w,
    WfAst.wf p.1 v ->
    ErasureCorrectness.compile_value_box (pcuic_env p) (pcuic_term p v) [] = t ->
    repr_val cenv ge (fun _ _ => True) h m v_tgt w ->
    layout p.1 m v w.
Proof.
  intros hshape hwfg hext.
  apply (fo_value_ref_ind' _ _ (fun t v_tgt => forall v w,
    WfAst.wf p.1 v ->
    ErasureCorrectness.compile_value_box (pcuic_env p) (pcuic_term p v) [] = t ->
    repr_val cenv ge (fun _ _ => True) h m v_tgt w ->
    layout p.1 m v w)).
  - (* An unboxed constructor *)
    intros ind c a v_tgt hunb _ IHa v w hwfv hcvb hrepr.
    destruct (compile_value_box_construct _ _ _ _ _ _ hcvb) as (u & l & npars & hv & hnp & hargs).
    destruct (trans_construct _ _ _ _ _ _ _ hwfv hv) as (lt & -> & -> & hwfl).
    rewrite app_nil_r map_map -map_skipn in hargs.
    have hwft := All_skipn (n := npars) hwfl.
    destruct (skipn npars lt) as [|a' [|]] eqn:hsk; cbn in hargs; try discriminate.
    injection hargs as ha.
    destruct (is_unboxable_ctor_lookup _ _ _ hunb) as [mdecl hlook].
    destruct (is_unboxable_ctor_true _ _ _ _ hlook hunb) as (-> & b & hb & hcs).
    rewrite -(firstn_skipn npars lt) hsk.
    apply layout_unboxed.
    + rewrite (ctor_arities_erased _ _ _ _ hshape hlook) hb. exact hcs.
    + inversion hwft as [|? ? hwfa].
      exact (IHa a' w hwfa (eq_sym ha) hrepr).
  - (* A constructor that is not unboxed *)
    intros ind c args tag vs hnunb htag hvs IHvs v w hwfv hcvb hrepr.
    destruct (compile_value_box_construct _ _ _ _ _ _ hcvb) as (u & l & npars & hv & hnp & hargs).
    destruct (trans_construct _ _ _ _ _ _ _ hwfv hv) as (lt & -> & -> & hwfl).
    rewrite app_nil_r map_map -map_skipn in hargs. subst args.
    have hwft := All_skipn (n := npars) hwfl.
    rewrite -(firstn_skipn npars lt).
    move: hnunb hvs IHvs hwft. generalize (skipn npars lt) as targs.
    intros targs hnunb hvs IHvs hwft.
    (* Its arity and its ordinal in the constructor table *)
    destruct (convert_env_ctor _ _ _ _ _ _ (wf_env_inductive _ hwfg) htag)
      as (pack & ity & k & info & hpack & hity & hk & hinfo & harity & hord).
    apply hext in hinfo.
    destruct (lookup_env_east_inductive _ _ _ hwfg hpack) as (mdecl & hlook & ->).
    rewrite /AstCommon.ibodies_itypPack nth_error_map in hity.
    destruct (nth_error (EAst.ind_bodies mdecl) (inductive_ind ind)) as [b|] eqn:hb;
      [|discriminate].
    injection hity as <-. rewrite ityp_arities_ibody in hk hord.
    have harities : ctor_arities p.1 ind = map EAst.cstr_nargs (EAst.ind_ctors b).
    { rewrite (ctor_arities_erased _ _ _ _ hshape hlook) hb. reflexivity. }
    have hlen := Forall2_length hvs. rewrite length_map in hlen.
    destruct (repr_val_constr_inv _ _ _ _ _ _ _ _ hrepr)
      as [(ord & -> & hrep & ->) | (ord & b0 & ofs & hrep & -> & hheader & hfields)].
    + (* Without arguments *)
      destruct (ctor_rep_of_info _ _ _ _ hinfo hrep) as [[ha0 [= ->]] | [_ ?]]; [|discriminate].
      rewrite ha0 in harity. have hk0 : k = 0 by lia. subst k.
      destruct targs; [|discriminate]. rewrite app_nil_r.
      have -> : constant_value (Z.of_N (ctor_ordinal info)) = (2 * constants_before p.1 ind c + 1)%Z.
      { rewrite /constant_value hord /constants_before harities /ordinal_after Nat.eqb_refl.
        cbv beta iota. lia. }
      apply layout_constant. now rewrite harities.
    + (* With arguments *)
      destruct (ctor_rep_of_info _ _ _ _ hinfo hrep) as [[_ ?] | [hne [= -> hlenvs]]];
        [discriminate|].
      have hkvs : k = #|vs| by lia.
      destruct (repr_fields_words _ _ _ _ _ _ _ _ hfields) as (ws & hws & hloads).
      apply layout_block with (ws := ws).
      * rewrite harities. intros h1.
        rewrite h1 in hk. destruct c as [|[|c]]; cbn in hk; try discriminate.
        injection hk as <-.
        have hunb := is_unboxable_ctor_one _ _ _ _ hlook hb h1.
        move: hnunb. rewrite hunb /=. rewrite length_map. move/negP. apply. apply/Nat.eqb_eq. lia.
      * rewrite harities hk. f_equal. lia.
      * destruct targs as [|t0 targs]; [exfalso; cbn in hlen; lia|discriminate].
      * rewrite hheader. do 3 f_equal.
        rewrite /block_header Z.shiftl_mul_pow2; [|lia].
        change (2 ^ 10)%Z with 1024%Z.
        rewrite hord /blocks_before harities /ordinal_after.
        have -> : Nat.eqb k 0 = false by apply Nat.eqb_neq; lia.
        cbv beta iota. lia.
      * exact hloads.
      * (* The arguments *)
        clear -IHvs hws hwft.
        induction targs as [|a targs IHt] in vs, ws, IHvs, hws, hwft |- *.
        -- inversion IHvs; subst. inversion hws. constructor.
        -- inversion IHvs as [|? v0 ? vs' hP IHvs']; subst.
           inversion hws as [|? w0 ? ws' hrep hws']; subst.
           inversion hwft as [|? ? hwfa hwft'].
           constructor; [exact (hP a w0 hwfa eq_refl hrep)|eapply IHt; eassumption].
Qed.


(** ** The theorem *)

(* For a Rocq program [p] that computes a value [v] of a first-order inductive type, the C
   function [body] returns the layout of [v], unless the collector aborts the program *)
Theorem CertiRocq_C_correct (o : Options) (p : Ast.Env.program) (pc : Clight.program) i u args
    gc_inv tb tofs h m v :
  (* [p] is well-typed, has no axioms, and its value has the first-order inductive type [i] *)
  ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥ ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Template.Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.mkApps (Ast.tInd i u) args) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) i ->
  (* CertiRocq, with the verified passes only, compiles [p] to [pc] *)
  verified_options o ->
  C_program o p = Some pc ->
  (* The collector and the pointer test of the runtime meet their specifications, and the
     thread info at [tb, tofs] is set up in the memory [m] *)
  (forall cenv, collector_ok cenv (globalenv pc) gc_inv (gc_aborted pc)) ->
  is_ptr_spec (globalenv pc) ->
  (forall cenv, tinfo_ok cenv (globalenv pc) gc_inv h [] m tb tofs) ->
  (* [p] evaluates to [v] *)
  TemplateProgram.eval_template_program p v ->
  (* [body] returns the layout of [v], or the collector aborts the program *)
  (exists w m', call_evaluates pc bodyId [Vptr tb (Ptrofs.repr tofs)] m w m' /\
                layout p.1 m' v w) \/
  collector_aborts_in pc bodyId [Vptr tb (Ptrofs.repr tofs)] m.
Proof.
  intros hwt hax hty hfo [hdirect [hprims [himap [htyped hunsafe]]]] hC hgc hptr htinfo hev.
  move: hC. rewrite /C_program.
  destruct (pipeline.compile o p) as [[msg|[[names header] prog]] log] eqn:hcomp;
    [intros [=]|].
  destruct (make_program bodyId composites (prog_defs prog)) as [msg|pc'] eqn:hmk;
    [intros [=]|].
  intros [= <-].
  destruct (compile_inv _ _ _ _ _ _ hprims hcomp) as (w & r & w' & w'' & hrun & hcl).
  have hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o).
  { rewrite himap. reflexivity. }
  have hwf := CertiRocq_pipeline_wf _ _ _ _ _ _ _ hdirect hrun.
  have hcenv := CertiRocq_pipeline_cenv _ _ _ _ _ _ _ hdirect hrun.
  have hwfv : ∥ WfAst.wf p.1 v ∥.
  { destruct hwt as [[hwfe [T hT]]]. destruct hev as [hev].
    destruct (TypingWf.typing_wf _ hwfe.1 _ _ _ hT) as [hwfp _].
    constructor. exact (TemplateToPCUICWcbvEval.eval_wf (wfΣ := hwfe.1) hwfp hev). }
  destruct hwfv as [hwfv].
  destruct (CertiRocq_pipeline_C_firstorder next_id false o p r pc' gc_inv (hgc (anf_cenv r)) hptr
              tb tofs h [] m (htinfo (anf_cenv r)) w w' w'' names header prog i u args
              hmap hwt hdirect hwf htyped hunsafe himap hax hty hfo (Pos.le_refl _) hrun hcl hmk
              v hev)
    as (v_tgt & hfov & [(w0 & m' & hcall & h' & hrepr) | habort]).
  - left. exists w0, m'. split; [exact hcall|].
    exact (fo_value_ref_layout p (erased_program o p).1 (anf_cenv r) (globalenv pc') h' m'
             (fun kn sh => erased_program_shape o p kn sh hwt htyped hunsafe himap)
             (proj1 hwf) hcenv _ _ hfov v w0 hwfv eq_refl hrepr).
  - right. exact habort.
Qed.
