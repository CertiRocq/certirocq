(** * A bytestring program compiled to Asm prints the bytestring, unless out of memory *)

From Stdlib Require Import ZArith NArith List micromega.Lia.
From compcert Require Import lib.Integers common.Errors common.Events common.Globalenvs
  common.Behaviors cfrontend.Clight.
From compcert Require Ctypes Asm.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Erasure Require Import EAst EGlobalEnv EWellformed EProgram.
From MetaRocq.ErasurePlugin Require Import Erasure.
From MetaRocq.Template Require Typing TemplateProgram.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder.
Require Import LambdaANF.term LambdaANF.eval.
From CertiRocq.LambdaBox_to_LambdaANF Require Import anf_cenv.
From CertiRocq.Compiler Require Import metarocq_pipeline pipeline pipeline_correctness string_value
  string_layout.
From CertiRocq.Codegen Require Import toplevel Behaviors_determ LambdaANF_to_C_rel Harness
  Harness_correct Clight_to_Asm pipeline_correctness_C.

Import ListNotations.

Lemma str_val_string_val tE tS tb s : str_val tE tS tb s = string_val tE tS tb s.
Proof. induction s as [|b s IH]; simpl; [reflexivity|]. now rewrite IH. Qed.

(** Every behaviour of the Asm program prints [s] and returns 0, or runs out of memory. *)
Theorem certirocq_prints (next_id : positive) (dbg : bool) (o : Options) (p : Ast.Env.program)
  w u mdS idS mdB idB (s : String.t)
  (* The source program is well-typed, and computes a bytestring *)
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o))
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥) :
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.tInd string_ind u) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) string_ind ->
  string_env p ->
  (* ANF translation, verified erasure passes only, an inductive mapping that keeps the
     constructors of bytestrings in place *)
  direct o = true ->
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  string_mapping_id (Pipeline_utils.inductives_mapping o) ->
  (* The erased program: no axioms nor primitive arrays, and the bytestring inductives *)
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  declared_inductive (erased_program o p hwt hmap).1 string_ind mdS idS ->
  map cstr_nargs (ind_ctors idS) = [0; 2] ->
  declared_inductive (erased_program o p hwt hmap).1 byte_ind mdB idB ->
  map cstr_nargs (ind_ctors idB) = repeat 0 256 ->
  (* The identifiers below 100 are those of the C code *)
  (100 <= next_id)%positive ->
  (* [p] evaluates to [s] *)
  eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p) (tm_of_string s) ->
  exists r w',
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') /\
    forall w'' names header prog pc tp gc_inv unb,
      runState (compile_Clight [] r) o w' = (compM.Ret (names, header, prog), w'') ->
      make_harness_program (Ctypes.prog_defs prog) = compM.Ret pc ->
      transf_clight2_program pc = OK tp ->
      (* The runtime meets its specification for the constructors that the C code unboxes *)
      unboxed_tags (Pipeline_utils.unboxed_ctors o) (anf_cenv r) = compM.Ret unb ->
      runtime_spec (anf_cenv r) unb (globalenv pc) gc_inv ->
      forall beh, program_behaves (Asm.semantics tp) beh ->
        (exists rs, length rs = length (string_bytes s) /\
                    beh = Behaviors.Terminates (putchar_trace (string_bytes s) rs) Int.zero) \/
        (exists ev, oom_event ev /\ behavior_prefix [ev] beh).
Proof.
  intros hax hty hfo henv hdirect htyped hunsafe hsm hwf hS hSa hB hBa hid hev.
  destruct (CertiRocq_pipeline_firstorder next_id dbg o p w string_ind u [] hwt hmap hdirect
              hwf htyped hunsafe hax hty hfo) as (r & w' & hrun & hcorr).
  exists r, w'. split; [exact hrun|].
  intros w'' names header prog pc tp gc_inv unb hC hmk htp hunb0 hspec beh hbeh.
  destruct (pipeline_string_layout _ _ _ _ _ _ _ r w' _ _ _ _ hdirect hrun hS hSa hB hBa)
    as (tE & tS & htags & hlay).
  destruct (hcorr _ hev) as (v & c & t & hbs & hv).
  rewrite compile_value_box_mapping_string in hv by assumption.
  rewrite (fo_value_ref_string _ _ _ _ _ _ _ htags hv), <- str_val_string_val in hbs.
  destruct (CertiRocq_pipeline_scoping _ _ _ _ _ _ _ _ _ hdirect hrun) as (hempty & hcl & hub & habove).
  rewrite hempty in hbs.
  destruct (compile_Clight_inv _ _ _ _ _ _ _ _ hC) as (penv & nenv & names0 & unb1 & hunb & hcomp).
  rewrite hunb0 in hunb. injection hunb as <-.
  destruct (transf_clight2_program_preservation _ _ htp _ hbeh) as (beh' & hbeh' & himp).
  destruct (harness_behaves (fuel := nat) (trace := nat * nat) _ _ _ _ _ _ _ _ _ _ _ gc_inv
              tE tS _ s c t hcl hub (fun x hx => Pos.lt_le_incl _ _ (Pos.le_lt_trans _ _ _ hid (habove x hx)))
              hcomp hmk hspec (sl_empty _ _ _ _ hlay) (sl_cons _ _ _ _ hlay)
              (sl_byte _ _ _ _ hlay) hbs beh' hbeh')
    as [(rs & hlen & ->) | (ev & hoom & hpre)].
  - left. exists rs. split; [exact hlen|]. exact (improves_terminates _ _ _ _ himp eq_refl).
  - right. exists ev. split; [exact hoom|]. exact (improves_prefix _ _ _ hpre himp).
Qed.
