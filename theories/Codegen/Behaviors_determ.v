(* Behaviours of determinate semantics (determinacy up to [match_traces]). *)

From compcert Require Import Coqlib Events Globalenvs Smallstep Behaviors.
Import ListNotations.

Section BEHAVIORS_DETERM.

Variable L : semantics.
Hypothesis DET : determinate L.

Lemma final_star_E0 s r t s' : final_state L s r -> Star L s t s' -> t = E0 /\ s' = s.
Proof.
  intros F S. inv S; auto.
  exfalso. eapply (sd_final_nostep DET); eauto.
Qed.

(* A silent run is a prefix of every run, or extends it silently. *)
Lemma star_E0_split s s' : Star L s E0 s' ->
  forall t s'', Star L s t s'' -> Star L s' t s'' \/ (t = E0 /\ Star L s'' E0 s').
Proof.
  intros S. remember E0 as e eqn:Ee. revert Ee.
  induction S as [s1 | s1 t1 s2 t2 s3 t0 ST1 ST2 IH]; intros Ee t s'' S'.
  - auto.
  - subst t0. destruct (Eapp_E0_inv _ _ Ee) as [-> ->].
    inversion S' as [|? t3 x t4 ? ? ST3 ST4 ET']; subst.
    + right. split; auto. eapply star_step; eauto.
    + exploit (sd_determ_3 DET). eexact ST3. eexact ST1. intros [-> ->].
      rewrite E0_left. auto.
Qed.

Lemma forever_silent_star_E0 s s' : Star L s E0 s' -> Forever_silent L s -> Forever_silent L s'.
Proof.
  intros S. pattern s, s'. eapply star_E0_ind; [ | | exact S].
  - auto.
  - intros s1 s2 s3 STEP IH FS. inv FS.
  exploit (sd_determ_3 DET). eexact H. eexact STEP. intros [_ ->]. auto.
Qed.

Lemma forever_reactive_star_E0 s s' T :
  Star L s E0 s' -> Forever_reactive L s T -> Forever_reactive L s' T.
Proof.
  intros S FR. inv FR.
  destruct (star_E0_split _ _ S _ _ H) as [S' | [-> _]].
  - econstructor; eauto.
  - congruence.
Qed.

Lemma star_E0_behaves s s' beh :
  Star L s E0 s' -> state_behaves L s beh -> state_behaves L s' beh.
Proof.
  intros S B. inv B.
  - destruct (star_E0_split _ _ S _ _ H) as [S' | [-> S']].
    + econstructor; eauto.
    + destruct (final_star_E0 _ _ _ _ H0 S') as [_ ->]. econstructor; [apply star_refl | eauto].
  - destruct (star_E0_split _ _ S _ _ H) as [S' | [-> S']].
    + econstructor; eauto.
    + econstructor. apply star_refl. eapply forever_silent_star_E0; eauto.
  - constructor. eapply forever_reactive_star_E0; eauto.
  - destruct (star_E0_split _ _ S _ _ H) as [S' | [-> S']].
    + econstructor; eauto.
    + inv S'.
      * econstructor; [apply star_refl | eauto..].
      * exfalso. eapply H0; eauto.
Qed.

Lemma final_behaves s r beh :
  final_state L s r -> state_behaves L s beh -> beh = Terminates E0 r.
Proof.
  intros F B. inv B.
  - destruct (final_star_E0 _ _ _ _ F H) as [-> ->].
    f_equal. eapply (sd_final_determ DET); eauto.
  - destruct (final_star_E0 _ _ _ _ F H) as [-> ->].
    inv H0. exfalso. eapply (sd_final_nostep DET); eauto.
  - inv H. destruct (final_star_E0 _ _ _ _ F H0) as [-> _]. congruence.
  - destruct (final_star_E0 _ _ _ _ F H) as [-> ->]. exfalso. eapply H1; eauto.
Qed.

Lemma star_E0_final_behaves s s' r beh :
  Star L s E0 s' -> final_state L s' r -> state_behaves L s beh -> beh = Terminates E0 r.
Proof.
  intros S F B. eapply final_behaves; eauto. eapply star_E0_behaves; eauto.
Qed.

(* Decomposition at a state that can step. Determinacy only serves to exclude final states. *)
Lemma step_event_behaves s beh (P : trace -> state L -> Prop) :
  (exists t s', Step L s t s') ->
  (forall t s', Step L s t s' -> P t s') ->
  state_behaves L s beh ->
  exists t s' beh', P t s' /\ beh = behavior_app t beh' /\ state_behaves L s' beh'.
Proof.
  intros (t0 & s0 & STEP0) HP B.
  assert (NF : forall r, ~ final_state L s r).
  { intros r F. eapply (sd_final_nostep DET); eauto. }
  inv B.
  - inv H.
    + exfalso. eapply NF; eauto.
    + exists t1, s2, (Terminates t2 r). repeat split; eauto.
      econstructor; eauto.
  - inv H.
    + inv H0. exists E0, s2, (Diverges E0). repeat split; eauto.
      econstructor; eauto. apply star_refl.
    + exists t1, s2, (Diverges t2). repeat split; eauto.
      econstructor; eauto.
  - inversion H as [? s2 t T0 ST NE FR]; subst.
    inversion ST as [|? t1 s3 t2 ? ? ST1 ST2]; subst.
    + congruence.
    + exists t1, s3, (Reacts (t2 *** T0)). repeat split; auto.
      simpl. rewrite Eappinf_assoc. auto.
      constructor. eapply star_forever_reactive; eauto.
  - inv H.
    + exfalso. eapply H0; eauto.
    + exists t1, s2, (Goes_wrong t2). repeat split; eauto.
      econstructor; eauto.
Qed.

Lemma star_E0_step_event_behaves s0 s beh (P : trace -> state L -> Prop) :
  Star L s0 E0 s ->
  (exists t s', Step L s t s') ->
  (forall t s', Step L s t s' -> P t s') ->
  state_behaves L s0 beh ->
  exists t s' beh', P t s' /\ beh = behavior_app t beh' /\ state_behaves L s' beh'.
Proof.
  intros S EX HP B. eapply step_event_behaves; eauto. eapply star_E0_behaves; eauto.
Qed.

(* Decomposition from one known step: the actual step matches it. *)
Lemma step_match_behaves s t s1 beh :
  Step L s t s1 -> state_behaves L s beh ->
  exists t' s' beh', match_traces (symbolenv L) t t' /\ Step L s t' s' /\
    beh = behavior_app t' beh' /\ state_behaves L s' beh'.
Proof.
  intros STEP B.
  destruct (step_event_behaves s beh
              (fun t' s' => match_traces (symbolenv L) t t' /\ Step L s t' s'))
    as (t' & s' & beh' & [MT ST] & -> & B'); eauto.
  - intros t' s' ST. split; auto. eapply (sd_determ_1 DET); eauto.
  - exists t', s', beh'. auto.
Qed.

Lemma prefix_behaves_gen s beh (Q : trace -> Prop) :
  (exists t s', Step L s t s') ->
  (forall t s', Step L s t s' -> Q t) ->
  state_behaves L s beh -> exists t, Q t /\ behavior_prefix t beh.
Proof.
  intros EX HQ B.
  destruct (step_event_behaves s beh (fun t _ => Q t)) as (t & s' & beh' & Ht & -> & _); eauto.
  exists t. split; auto. exists beh'. auto.
Qed.

Lemma prefix_behaves s ev beh :
  (exists s', Step L s [ev] s') ->
  (forall t s', Step L s t s' -> t = [ev]) ->
  state_behaves L s beh -> behavior_prefix [ev] beh.
Proof.
  intros [s1 EX] HQ B.
  destruct (prefix_behaves_gen s beh (fun t => t = [ev])) as (t & -> & PR); eauto.
Qed.

Lemma star_E0_prefix_behaves s0 s ev beh :
  Star L s0 E0 s ->
  (exists s', Step L s [ev] s') ->
  (forall t s', Step L s t s' -> t = [ev]) ->
  state_behaves L s0 beh -> behavior_prefix [ev] beh.
Proof.
  intros S EX HQ B. eapply prefix_behaves; eauto. eapply star_E0_behaves; eauto.
Qed.

Lemma starN_all_forever_silent s :
  (forall n, exists s', starN (step L) (globalenv L) n s E0 s') -> Forever_silent L s.
Proof.
  revert s. cofix CIH. intros s H.
  destruct (H 1%nat) as (s1 & S1).
  inversion S1 as [|? ? ? t1 ? t2 ? ST1 S0 E1]; subst.
  inversion S0; subst. rewrite E0_right in E1. subst t1.
  apply forever_silent_intro with s1; auto.
  apply CIH. intros n. destruct (H (S n)) as (s' & Sn).
  inversion Sn as [|? ? ? t3 x t4 ? ST3 SN E3]; subst.
  destruct (Eapp_E0_inv _ _ (eq_sym E3)) as [-> ->].
  exploit (sd_determ_3 DET). eexact ST1. eexact ST3. intros [_ ->]. eauto.
Qed.

End BEHAVIORS_DETERM.

Lemma improves_terminates b b' t r :
  behavior_improves b b' -> b = Terminates t r -> b' = b.
Proof.
  intros [-> | (t' & -> & _)] E; congruence.
Qed.

Lemma improves_prefix t b b' :
  behavior_prefix t b -> behavior_improves b b' -> behavior_prefix t b'.
Proof.
  intros [beh ->] [<- | (t' & E & beh' & ->)].
  - exists beh. auto.
  - destruct beh; simpl in E; try discriminate. inv E.
    exists (behavior_app t0 beh'). rewrite <- behavior_app_assoc. auto.
Qed.
