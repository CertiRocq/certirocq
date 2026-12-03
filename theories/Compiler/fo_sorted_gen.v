(** * Template-level wrapper of [fo_table.fo_den_sorted] *)

From Stdlib Require Import ssreflect ssrbool List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICFirstorderGen.
From MetaRocq.PCUIC Require PCUICClassification PCUICWcbvEval PCUICProgram PCUICClosedTyp.
From MetaRocq.Template Require Ast Typing TypingWf TemplateProgram.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC TemplateToPCUICCorrectness TemplateToPCUICWcbvEval.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorderGen.
From CertiRocq.Compiler Require pipeline_correctness erasure_fo_exact.
From CertiRocq.Compiler Require Import fo_sig fo_table.

Import ListNotations.
Import PCUICProgram.

Notation penv := pipeline_correctness.pcuic_env.
Notation pterm := pipeline_correctness.pcuic_term.

(** The PCUIC translation of a closed typing derivation, with a PCUIC value. *)
Lemma template_to_pcuic_eval {cf : checker_flags} (p : Ast.Env.program) T w :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  let Σ1 := TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1) in
  ∥ PCUICWcbvEval.eval Σ1 (pterm p p.2) w ∥ ->
  ∥ wf_ext Σ1 × (Σ1 ;;; [] |- pterm p p.2 : pterm p T) × (Σ1 ;;; [] |- w : pterm p T) ×
    PCUICWcbvEval.eval Σ1 (pterm p p.2) w ∥.
Proof.
  move=> [[wfp _]] [hty] Σ1 [hev0].
  have wfp1 : Template.Typing.wf p.1 by apply wfp.
  have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfp.
  have hty0 := TemplateToPCUICCorrectness.template_to_pcuic_typing
    (Σ := Ast.Env.empty_ext p.1) [] _ _ wfp1 hty.
  have htv := PCUICClassification.subject_reduction_eval (Σ := Σ1) (wfΣ := wfΣ1.1) hty0 hev0.
  by sq.
Qed.

(** Template evaluation in the PCUIC translation *)
Lemma template_eval_pcuic {cf : checker_flags} (p : Ast.Env.program) T v :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  TemplateProgram.eval_template_program p v ->
  ∥ PCUICWcbvEval.eval (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p p.2)
      (pterm p v) ∥.
Proof.
  move=> [[wfp _]] [hty] [hev].
  have wfp1 : Template.Typing.wf p.1 by apply wfp.
  have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfp.
  have [hwft _] := TypingWf.typing_wf (Ast.Env.empty_ext p.1) wfp1 _ _ _ hty.
  exact: sq (TemplateToPCUICWcbvEval.trans_wcbvEval (wfΣ := wfp1) _ _ wfΣ1.1 hwft hev).
Qed.

Lemma template_to_pcuic_value {cf : checker_flags} (p : Ast.Env.program) T v :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  TemplateProgram.eval_template_program p v ->
  let Σ1 := TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1) in
  ∥ wf_ext Σ1 × (Σ1 ;;; [] |- pterm p p.2 : pterm p T) × (Σ1 ;;; [] |- pterm p v : pterm p T) ×
    PCUICWcbvEval.eval Σ1 (pterm p p.2) (pterm p v) ∥.
Proof.
  move=> hwt hty hev. exact: template_to_pcuic_eval hwt hty (template_eval_pcuic p T v hwt hty hev).
Qed.

(** [root_ok] types are first-order in the sense of MetaRocq. *)
Lemma template_root_fo_type_inst {cf : checker_flags} (p : Ast.Env.program) T :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  fo_den (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p T) (root_key (penv p) (pterm p T)) /\
  fo_type_inst (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p T).
Proof.
  move=> [[wfp hp]] [hty] hok.
  have wfp1 : Template.Typing.wf p.1 by apply wfp.
  have wfΣ1 := TemplateToPCUICCorrectness.template_to_pcuic_env_ext _ wfp.
  have hty0 := TemplateToPCUICCorrectness.template_to_pcuic_typing
    (Σ := Ast.Env.empty_ext p.1) [] _ _ wfp1 hty.
  have cl := PCUICClosedTyp.type_closed (wfΣ := wfΣ1.1) hty0.
  have hd := root_key_den (wfΣ := wfΣ1.1) _ cl hok.
  split; first exact hd.
  exact (fo_den_type_inst _ _ hd).
Qed.

Lemma pcuic_value_fo_gen {cf : checker_flags} (p : Ast.Env.program) T w :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  ∥ PCUICWcbvEval.eval (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p p.2) w ∥ ->
  firstorder_value_gen (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) w.
Proof.
  move=> hwt hty hok hev.
  have [hd hfo] := template_root_fo_type_inst p T hwt hty hok.
  have [[wfΣ1 [_ [htv hev0]]]] := template_to_pcuic_eval p T w hwt hty hev.
  refine (firstorder_value_gen_spec (wfΣ := wfΣ1.1) (wfe := wfΣ1) _ _ htv _ hfo).
  exact: PCUICWcbvEval.eval_to_value hev0.
Qed.

Lemma template_value_fo_gen {cf : checker_flags} (p : Ast.Env.program) T v :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  TemplateProgram.eval_template_program p v ->
  firstorder_value_gen (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p v).
Proof.
  move=> hwt hty hok hev.
  exact: pcuic_value_fo_gen hwt hty hok (template_eval_pcuic p T v hwt hty hev).
Qed.

(** Values of a type accepted by [root_ok] whose key is in a table computed by [entry_of] have
    no proof fields. *)
Lemma template_value_fo_nopf {cf : checker_flags} (p : Ast.Env.program) T v sig :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  sig_sound (penv p) sig -> sig_closed sig ->
  isSome (sig_lookup sig (root_key (penv p) (pterm p T))) ->
  TemplateProgram.eval_template_program p v ->
  firstorder_value_nopf (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p v).
Proof.
  move=> hwt hty hok hsound hcl hk hev.
  have [hd _] := template_root_fo_type_inst p T hwt hty hok.
  have [[wfΣ1 [_ [htv hev0]]]] := template_to_pcuic_value p T v hwt hty hev.
  have hval := template_value_fo_gen p T v hwt hty hok hev.
  have hv0 := PCUICWcbvEval.eval_to_value _ _ _ hev0.
  exact: (fo_den_nopf (wfΣ := wfΣ1.1) (wfe := wfΣ1) sig hsound hcl _ hval hv0 _ _ htv hd hk).
Qed.

Theorem template_value_sorted_gen {cf : checker_flags} (p : Ast.Env.program) T v sig :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  sig_sound (penv p) sig -> sig_closed sig ->
  isSome (sig_lookup sig (root_key (penv p) (pterm p T))) ->
  TemplateProgram.eval_template_program p v ->
  fo_sorted sig (root_key (penv p) (pterm p T))
    (ErasureCorrectness.compile_value_box (penv p) (pterm p v) []).
Proof.
  move=> hwt hty hok hsound hcl hk hev.
  have [hd _] := template_root_fo_type_inst p T hwt hty hok.
  have [[wfΣ1 [_ [htv hev0]]]] := template_to_pcuic_value p T v hwt hty hev.
  have hval := template_value_fo_gen p T v hwt hty hok hev.
  have hv0 := PCUICWcbvEval.eval_to_value _ _ _ hev0.
  exact: (fo_den_sorted (wfΣ := wfΣ1.1) (wfe := wfΣ1) sig hsound hcl _ hval hv0 _ _ htv hd hk).
Qed.

(** Values of output types, which may have proof fields: [compile_value_gen] tree. *)
Theorem pcuic_value_sorted_pf {cf : checker_flags} (p : Ast.Env.program) T w sig :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  sig_sound (penv p) sig -> sig_closed_gen sig ->
  isSome (sig_lookup sig (root_key (penv p) (pterm p T))) ->
  ∥ PCUICWcbvEval.eval (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p p.2) w ∥ ->
  fo_sorted_gen sig (root_key (penv p) (pterm p T))
    (ErasureFirstorderGen.compile_value_gen (penv p) w []).
Proof.
  move=> hwt hty hok hsound hcl hk hev.
  have [hd _] := template_root_fo_type_inst p T hwt hty hok.
  have [[wfΣ1 [_ [htv hev0]]]] := template_to_pcuic_eval p T w hwt hty hev.
  have hval := pcuic_value_fo_gen p T w hwt hty hok hev.
  have hv0 := PCUICWcbvEval.eval_to_value _ _ _ hev0.
  exact: (fo_den_sorted_gen (wfΣ := wfΣ1.1) (wfe := wfΣ1) sig hsound hcl _ hval hv0 _ _ htv hd hk).
Qed.

Theorem template_value_sorted_pf {cf : checker_flags} (p : Ast.Env.program) T v sig :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  sig_sound (penv p) sig -> sig_closed_gen sig ->
  isSome (sig_lookup sig (root_key (penv p) (pterm p T))) ->
  TemplateProgram.eval_template_program p v ->
  fo_sorted_gen sig (root_key (penv p) (pterm p T))
    (ErasureFirstorderGen.compile_value_gen (penv p) (pterm p v) []).
Proof.
  move=> hwt hty hok hsound hcl hk hev.
  exact: pcuic_value_sorted_pf hwt hty hok hsound hcl hk (template_eval_pcuic p T v hwt hty hev).
Qed.

(** Proof fields of such values are erasable proofs. *)
Theorem template_value_pval {cf : checker_flags} (p : Ast.Env.program) T v sig :
  ∥ TemplateProgram.wt_template_program p ∥ ->
  ∥ Template.Typing.typing (Ast.Env.empty_ext p.1) [] p.2 T ∥ ->
  root_ok (penv p) (pterm p T) ->
  sig_sound (penv p) sig -> sig_closed_gen sig ->
  isSome (sig_lookup sig (root_key (penv p) (pterm p T))) ->
  TemplateProgram.eval_template_program p v ->
  erasure_fo_exact.fo_pval (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) (pterm p v).
Proof.
  move=> hwt hty hok hsound hcl hk hev.
  have [hd _] := template_root_fo_type_inst p T hwt hty hok.
  have [[wfΣ1 [_ [htv hev0]]]] := template_to_pcuic_value p T v hwt hty hev.
  have hval := template_value_fo_gen p T v hwt hty hok hev.
  have hv0 := PCUICWcbvEval.eval_to_value _ _ _ hev0.
  exact: (fo_den_pval (wfΣ := wfΣ1.1) (wfe := wfΣ1) sig hsound hcl _ hval hv0 _ _ htv hd hk).
Qed.
