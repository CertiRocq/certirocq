(* CompCert from Clight with parameters-as-temporaries ([semantics2]) to Asm.
   The C backend emits [semantics2] Clight directly, so SimplLocals is skipped. *)

From compcert Require Import Coqlib Errors AST Linking Smallstep Behaviors Events.
From compcert Require Clight Csharpminor Cminor Asm.
From compcert Require Cshmgen Cminorgen Cshmgenproof Cminorgenproof.
From compcert Require Selection RTLgen Selectionproof RTLgenproof.
From compcert Require Tailcall Inlining Renumber Constprop CSE Deadcode Unusedglob
  Allocation Tunneling Linearize CleanupLabels Debugvar Stacking Asmgen.
From compcert Require Tailcallproof Inliningproof Renumberproof Constpropproof CSEproof
  Deadcodeproof Unusedglobproof Allocproof Tunnelingproof Linearizeproof
  CleanupLabelsproof Debugvarproof Stackingproof Asmgenproof0 Asmgenproof.
From compcert Require Import Compopts Compiler.

Local Open Scope string_scope.

Definition transf_clight2_program (p : Clight.program) : res Asm.program :=
  OK p
  @@@ Cshmgen.transl_program
  @@@ Cminorgen.transl_program
  @@@ transf_cminor_program.

Lemma transf_rtl_program_simulation (p : RTL.program) (tp : Asm.program) :
  transf_rtl_program p = OK tp ->
  forward_simulation (RTL.semantics p) (Asm.semantics tp).
Proof.
  intros T.
  unfold transf_rtl_program, time in T. rewrite ! compose_print_identity in T. simpl in T.
  set (p7 := total_if optim_tailcalls Tailcall.transf_program p) in *.
  destruct (Inlining.transf_program p7) as [p8|e] eqn:P8; simpl in T; try discriminate.
  set (p9 := Renumber.transf_program p8) in *.
  set (p10 := total_if optim_constprop Constprop.transf_program p9) in *.
  set (p11 := total_if optim_constprop Renumber.transf_program p10) in *.
  destruct (partial_if optim_CSE CSE.transf_program p11) as [p12|e] eqn:P12; simpl in T; try discriminate.
  destruct (partial_if optim_redundancy Deadcode.transf_program p12) as [p13|e] eqn:P13; simpl in T; try discriminate.
  destruct (Unusedglob.transform_program p13) as [p14|e] eqn:P14; simpl in T; try discriminate.
  destruct (Allocation.transf_program p14) as [p15|e] eqn:P15; simpl in T; try discriminate.
  set (p16 := Tunneling.tunnel_program p15) in *.
  destruct (Linearize.transf_program p16) as [p17|e] eqn:P17; simpl in T; try discriminate.
  set (p18 := CleanupLabels.transf_program p17) in *.
  destruct (partial_if debug Debugvar.transf_program p18) as [p19|e] eqn:P19; simpl in T; try discriminate.
  destruct (Stacking.transf_program p19) as [p20|e] eqn:P20; simpl in T; try discriminate.
  eapply compose_forward_simulations.
    eapply match_if_simulation. apply total_if_match. apply Tailcallproof.transf_program_match.
    exact Tailcallproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply Inliningproof.transf_program_correct. apply Inliningproof.transf_program_match; eauto.
  eapply compose_forward_simulations.
    eapply Renumberproof.transf_program_correct. apply Renumberproof.transf_program_match.
  eapply compose_forward_simulations.
    eapply match_if_simulation. apply total_if_match. apply Constpropproof.transf_program_match.
    exact Constpropproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply match_if_simulation. apply total_if_match. apply Renumberproof.transf_program_match.
    exact Renumberproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply match_if_simulation. eapply partial_if_match; eauto. apply CSEproof.transf_program_match.
    exact CSEproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply match_if_simulation. eapply partial_if_match; eauto. apply Deadcodeproof.transf_program_match.
    exact Deadcodeproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply Unusedglobproof.transf_program_correct. apply Unusedglobproof.transf_program_match; eauto.
  eapply compose_forward_simulations.
    eapply Allocproof.transf_program_correct. apply Allocproof.transf_program_match; eauto.
  eapply compose_forward_simulations.
    eapply Tunnelingproof.transf_program_correct. apply Tunnelingproof.transf_program_match.
  eapply compose_forward_simulations.
    eapply Linearizeproof.transf_program_correct. apply Linearizeproof.transf_program_match; eauto.
  eapply compose_forward_simulations.
    eapply CleanupLabelsproof.transf_program_correct. apply CleanupLabelsproof.transf_program_match.
  eapply compose_forward_simulations.
    eapply match_if_simulation. eapply partial_if_match; eauto. apply Debugvarproof.transf_program_match.
    exact Debugvarproof.transf_program_correct.
  eapply compose_forward_simulations.
    eapply Stackingproof.transf_program_correct with (return_address_offset := Asmgenproof0.return_address_offset).
    exact Asmgenproof.return_address_exists.
    apply Stackingproof.transf_program_match; eauto.
  eapply Asmgenproof.transf_program_correct. apply Asmgenproof.transf_program_match; eauto.
Qed.

Lemma transf_cminor_program_simulation (p : Cminor.program) (tp : Asm.program) :
  transf_cminor_program p = OK tp ->
  forward_simulation (Cminor.semantics p) (Asm.semantics tp).
Proof.
  intros T.
  unfold transf_cminor_program, time in T. rewrite ! compose_print_identity in T. simpl in T.
  destruct (Selection.sel_program p) as [p5|e] eqn:P5; simpl in T; try discriminate.
  destruct (RTLgen.transl_program p5) as [p6|e] eqn:P6; simpl in T; try discriminate.
  eapply compose_forward_simulations.
    eapply Selectionproof.transf_program_correct. apply Selectionproof.transf_program_match; eauto.
  eapply compose_forward_simulations.
    eapply RTLgenproof.transf_program_correct. apply RTLgenproof.transf_program_match; eauto.
  eapply transf_rtl_program_simulation; eauto.
Qed.

Theorem transf_clight2_program_forward (p : Clight.program) (tp : Asm.program) :
  transf_clight2_program p = OK tp ->
  forward_simulation (Clight.semantics2 p) (Asm.semantics tp).
Proof.
  intros T. unfold transf_clight2_program in T. simpl in T.
  destruct (Cshmgen.transl_program p) as [p3|e] eqn:P3; simpl in T; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|e] eqn:P4; simpl in T; try discriminate.
  eapply compose_forward_simulations.
    eapply Cshmgenproof.transl_program_correct. apply Cshmgenproof.transf_program_match; eauto.
  eapply compose_forward_simulations.
    eapply Cminorgenproof.transl_program_correct. apply Cminorgenproof.transf_program_match; eauto.
  eapply transf_cminor_program_simulation; eauto.
Qed.

(* Same proof as [Clight.semantics_receptive]: it never inspects function entry. *)
Lemma semantics2_receptive (p : Clight.program) : receptive (Clight.semantics2 p).
Proof.
  unfold Clight.semantics2.
  set (ge := Clight.globalenv p). constructor; simpl; intros.
  - assert (t1 = E0 -> exists s2, Clight.step2 ge s t2 s2).
    { intros. subst. inv H0. exists s1; auto. }
    inversion H; subst; auto.
    + exploit external_call_receptive; eauto. intros [vres2 [m2 EC2]].
      econstructor; econstructor; eauto.
    + exploit external_call_receptive; eauto. intros [vres2 [m2 EC2]].
      exists (Clight.Returnstate vres2 k m2). econstructor; eauto.
  - red; simpl; intros. inv H; simpl; try lia.
    + eapply external_call_trace_length; eauto.
    + eapply external_call_trace_length; eauto.
Qed.

Theorem transf_clight2_program_backward (p : Clight.program) (tp : Asm.program) :
  transf_clight2_program p = OK tp ->
  backward_simulation (Clight.semantics2 p) (Asm.semantics tp).
Proof.
  intros T. apply forward_to_backward_simulation.
  - now apply transf_clight2_program_forward.
  - apply semantics2_receptive.
  - apply Asm.semantics_determinate.
Qed.

(* Every Asm behaviour is an improvement of some Clight behaviour. *)
Theorem transf_clight2_program_preservation (p : Clight.program) (tp : Asm.program) :
  transf_clight2_program p = OK tp ->
  forall beh, program_behaves (Asm.semantics tp) beh ->
  exists beh', program_behaves (Clight.semantics2 p) beh' /\ behavior_improves beh' beh.
Proof.
  intros T. apply backward_simulation_behavior_improves.
  now apply transf_clight2_program_backward.
Qed.
