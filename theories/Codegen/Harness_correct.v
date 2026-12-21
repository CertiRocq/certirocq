(* The harness of [Harness.v] prints the string that the compiled program computes:
   [walker_behaves] (the printing loop) and [harness_behaves] (the whole program). *)

From Stdlib Require Import ZArith.ZArith Lia Lists.List.
From Stdlib Require Strings.Byte.
From compcert Require Import lib.Coqlib lib.Maps lib.Integers common.AST common.Values
     common.Memory common.Events common.Globalenvs common.Smallstep common.Behaviors
     cfrontend.Ctypes cfrontend.Cop cfrontend.Clight Clightdefs.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require Import term identifiers algebra eval.
From CertiRocq.Codegen Require Import LambdaANF_to_C LambdaANF_to_C_rel LambdaANF_to_C_memory
     LambdaANF_to_C_correct Clight_determinism Behaviors_determ Harness.

Import ListNotations.
Local Open Scope Z_scope.

Local Notation ident := AST.ident.

(* [string_val] of [Compiler/string_value.v]; [tE], [tS], [tb n] are the tags. *)
Definition str_byte (tb : nat -> ctor_tag) (b : Byte.byte) : val :=
  Vconstr (tb (Byte.to_nat b)) [].

Fixpoint str_val (tE tS : ctor_tag) (tb : nat -> ctor_tag) (s : String.t) : val :=
  match s with
  | String.EmptyString => Vconstr tE []
  | String.String b s => Vconstr tS [str_byte tb b; str_val tE tS tb s]
  end.

Definition ret0 : statement := Sreturn (Some (Econst_int Int.zero tint)).

Definition lrest : statement :=
  Ssequence (Scall None (Evar putcharId putchar_ty) [byte_of (field (Etempvar hStrId tvalue) 0)])
            (Sset hStrId (field (Etempvar hStrId tvalue) 1)).

Definition lbody : statement :=
  Ssequence (Scall (Some hBoxedId) (Evar isPtrId is_ptr_ty) [Etempvar hStrId tvalue])
            (Ssequence (Sifthenelse (Etempvar hBoxedId tbool) Sskip Sbreak) lrest).

Lemma main_loop_eq : main_loop = Sloop lbody Sskip.
Proof. reflexivity. Qed.

(* The head of the printing loop *)
Definition loop_state_in (f : function) (le : temp_env) (m : mem) : Clight.state :=
  Clight.State f main_loop (Kseq ret0 Kstop) empty_env le m.

Definition loop_state : temp_env -> mem -> Clight.state := loop_state_in main_fn.

Lemma string_bytes_cons b s :
  string_bytes (String.String b s) = Z.of_nat (Byte.to_nat b) :: string_bytes s.
Proof.
  unfold string_bytes. simpl. f_equal. rewrite Byte.to_N_via_nat. apply nat_N_Z.
Qed.

Lemma putchar_trace_cons b bs n rs :
  putchar_trace (b :: bs) (n :: rs) = putchar_event b n :: putchar_trace bs rs.
Proof. reflexivity. Qed.

Section Walker.

  Context (p : Clight.program) (cenv : ctor_env) (unboxed : M.t unit) (gc_inv : heap -> mem -> block -> Z -> Prop).

  Local Notation ge := (globalenv p).
  Local Notation L := (semantics2 p).

  Context (Hspec : runtime_spec cenv unboxed ge gc_inv)
          (Hisptr : exists b, Genv.find_symbol ge isPtrId = Some b /\
                              Genv.find_funct_ptr ge b
                              = Some (External is_ptr_ef is_ptr_params tbool cc_default))
          (Hput : exists b, Genv.find_symbol ge putcharId = Some b /\
                            Genv.find_funct_ptr ge b
                            = Some (External putchar_ef putchar_params tint cc_default)).

  Context (tE tS : ctor_tag) (tb : nat -> ctor_tag)
          (HtE : ctor_rep_of cenv tE = Ret (Constant 0))
          (HtS : ctor_rep_of cenv tS = Ret (Block 0 2))
          (Htb : forall n, (n < 256)%nat -> ctor_rep_of cenv (tb n) = Ret (Constant (Z.of_nat n))).

  (* The function that runs the printing loop *)
  Context (mf : function) (Hmf : fn_return mf = type_int32s).

  Lemma eval_fun_var id b le m targs tres cc :
    Genv.find_symbol ge id = Some b ->
    eval_expr ge empty_env le m (Evar id (Tfunction targs tres cc)) (Vptr b Ptrofs.zero).
  Proof.
    intros Hb. eapply eval_Elvalue.
    - apply eval_Evar_global; [apply PTree.gempty | exact Hb].
    - apply deref_loc_reference. reflexivity.
  Qed.

  Lemma find_funct_zero b fd :
    Genv.find_funct_ptr ge b = Some fd -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.
  Proof. intros H. simpl. rewrite pred_dec_true by reflexivity. exact H. Qed.

  Local Notation K := (Kseq ret0 Kstop).

  (* From the loop head to the test of [is_boxed], where [certirocq_is_ptr(s)] gave [v] *)
  Lemma loop_test_star le m w v :
    le ! hStrId = Some w ->
    sem_cast w tvalue tvalue m = Some w ->
    external_call is_ptr_ef ge [w] m E0 v m ->
    Star L (loop_state_in mf le m) E0
         (Clight.State mf (Sifthenelse (Etempvar hBoxedId tbool) Sskip Sbreak)
                       (Kseq lrest (Kloop1 lbody Sskip K)) empty_env (PTree.set hBoxedId v le) m).
  Proof.
    intros Hw Hcast Hcall. destruct Hisptr as (bp & Hbp & Hfp).
    unfold loop_state_in. rewrite main_loop_eq.
    eapply star_step. { apply step_loop. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_call; [reflexivity | apply eval_fun_var; exact Hbp | |
                         apply find_funct_zero; exact Hfp | reflexivity].
      econstructor; [constructor; exact Hw | exact Hcast | constructor]. }
    eapply star_step. { apply step_external_function. exact Hcall. }
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    apply star_refl.
    all: reflexivity.
  Qed.

  Definition set_next : statement := Sset hStrId (field (Etempvar hStrId tvalue) 1).

  (* [is_boxed] is false: the loop exits and [main] returns 0 *)
  Lemma loop_exit_star le m :
    Star L (Clight.State mf (Sifthenelse (Etempvar hBoxedId tbool) Sskip Sbreak)
                         (Kseq lrest (Kloop1 lbody Sskip K)) empty_env
                         (PTree.set hBoxedId Vfalse le) m)
         E0 (Returnstate (Values.Vint Int.zero) Kstop m).
  Proof.
    eapply star_step.
    { eapply step_ifthenelse; [constructor; apply PTree.gss | reflexivity]. }
    eapply star_step. { apply step_break_seq. }
    eapply star_step. { apply step_break_loop1. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { eapply step_return_1; [constructor | rewrite Hmf; reflexivity | reflexivity]. }
    apply star_refl.
    all: reflexivity.
  Qed.

  (* [is_boxed] is true: up to the call of [putchar] *)
  Lemma loop_print_star le m ord :
    eval_expr ge empty_env (PTree.set hBoxedId Vtrue le) m
              (byte_of (field (Etempvar hStrId tvalue) 0)) (Values.Vint (Int.repr ord)) ->
    Star L (Clight.State mf (Sifthenelse (Etempvar hBoxedId tbool) Sskip Sbreak)
                         (Kseq lrest (Kloop1 lbody Sskip K)) empty_env
                         (PTree.set hBoxedId Vtrue le) m)
         E0 (Callstate (External putchar_ef putchar_params tint cc_default) [Values.Vint (Int.repr ord)]
                       (Kcall None mf empty_env (PTree.set hBoxedId Vtrue le)
                              (Kseq set_next (Kloop1 lbody Sskip K))) m).
  Proof.
    intros Hord. destruct Hput as (bp & Hbp & Hfp).
    eapply star_step.
    { eapply step_ifthenelse; [constructor; apply PTree.gss | reflexivity]. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_call; [reflexivity | apply eval_fun_var; exact Hbp | |
                         apply find_funct_zero; exact Hfp | reflexivity].
      econstructor; [exact Hord | reflexivity | constructor]. }
    apply star_refl.
    all: reflexivity.
  Qed.

  (* After [putchar]: [s = s[1]] and back to the loop head *)
  Lemma loop_back_star le m w1 n :
    eval_expr ge empty_env le m (field (Etempvar hStrId tvalue) 1) w1 ->
    Star L (Returnstate (Values.Vint n) (Kcall None mf empty_env le
                                        (Kseq set_next (Kloop1 lbody Sskip K))) m)
         E0 (loop_state_in mf (PTree.set hStrId w1 le) m).
  Proof.
    intros Hw1. unfold loop_state_in. rewrite main_loop_eq.
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_set. exact Hw1. }
    eapply star_step. { apply step_skip_or_continue_loop1. now left. }
    eapply star_step. { apply step_skip_loop2. }
    apply star_refl.
    all: reflexivity.
  Qed.

  (* A nonempty string is a block: [certirocq_is_ptr] says true *)
  Lemma str_cons_isptr F h m w b s :
    repr_val cenv unboxed ge F h m (str_val tE tS tb (String.String b s)) w ->
    external_call is_ptr_ef ge [w] m E0 Vtrue m.
  Proof.
    intros Hrep.
    simpl in Hrep. inversion Hrep as [| ? ? ord bl ofs Hrt _ _ Hbound _ Hhd Hfields | | | |];
      subst. rewrite (ctor_rep_of_at _ _ _ _ _ HtS) in Hrt. inversion Hrt; subst ord. clear Hrt.
    apply (proj1 (rs_isptr _ _ _ _ Hspec)).
    apply Mem.load_valid_access in Hhd. destruct Hhd as [_ Hal].
    unfold Mptr in Hal. rewrite ptr64 in Hal. simpl in Hal.
    replace (Ptrofs.unsigned ofs) with ((Ptrofs.unsigned ofs - 8) + 2 * 4) by lia.
    apply Z.divide_add_r; [| exists 4; lia].
    eapply Z.divide_trans; [| exact Hal]. exists 4; lia.
  Qed.

  Lemma walker_behaves s :
    forall F h m w le,
      le ! hStrId = Some w ->
      repr_val cenv unboxed ge F h m (str_val tE tS tb s) w ->
      forall beh, state_behaves L (loop_state_in mf le m) beh ->
      exists rs, length rs = length (string_bytes s) /\
                 beh = Terminates (putchar_trace (string_bytes s) rs) Int.zero.
  Proof.
    pose proof (semantics2_determinate p) as DET.
    induction s as [| b s IH]; intros F h m w le Hw Hrep beh Hbeh.
    - simpl in Hrep. inversion Hrep; subst; try rewrite (ctor_rep_of_at _ unboxed _ _ _ HtE) in *;
      try rewrite HtE in *; try discriminate.
      match goal with H : Ret (Constant 0) = Ret (Constant _) |- _ => inversion H; subst end.
      change (constant_value 0) with 1 in *.
      assert (Hcall : external_call is_ptr_ef ge [Vlong (Int64.repr 1)] m E0 Vfalse m)
        by (apply (proj2 (rs_isptr _ _ _ _ Hspec)); reflexivity).
      exists []. split; [reflexivity |].
      eapply (star_E0_final_behaves L DET); [| constructor | exact Hbeh].
      eapply star_trans; [eapply loop_test_star; eauto | apply loop_exit_star | reflexivity].
    - simpl in Hrep. inversion Hrep as [| ? ? ord bl ofs Hrt _ _ Hbound _ Hhd Hfields | | | |];
        subst. rewrite (ctor_rep_of_at _ _ _ _ _ HtS) in Hrt. inversion Hrt; subst ord. clear Hrt.
      inversion Hfields as [| ? ? ? ? w0 Hl0 Hr0 Hfields1]; subst.
      inversion Hfields1 as [| ? ? ? ? w1 Hl1 Hr1 _]; subst.
      set (n := Byte.to_nat b) in *.
      assert (Hn : (n < 256)%nat) by (pose proof (Byte.to_nat_bounded b); unfold n; lia).
      unfold str_byte in Hr0. fold n in Hr0.
      inversion Hr0; subst; try rewrite (ctor_rep_of_at _ unboxed _ _ _ (Htb n Hn)) in *;
        try rewrite (Htb n Hn) in *; try discriminate.
      match goal with H : Ret (Constant _) = Ret (Constant _) |- _ => inversion H; subst end.
      (* the block pointer is even: its header is an aligned word *)
      assert (Heven : (2 | Ptrofs.unsigned ofs)).
      { apply Mem.load_valid_access in Hhd. destruct Hhd as [_ Hal].
        unfold Mptr in Hal. rewrite ptr64 in Hal. simpl in Hal.
        replace (Ptrofs.unsigned ofs) with ((Ptrofs.unsigned ofs - 8) + 2 * 4) by lia.
        apply Z.divide_add_r; [| exists 4; lia].
        eapply Z.divide_trans; [| exact Hal]. exists 4; lia. }
      assert (Hcall : external_call is_ptr_ef ge [Vptr bl ofs] m E0 Vtrue m)
        by (apply (proj1 (rs_isptr _ _ _ _ Hspec)); exact Heven).
      set (le' := PTree.set hBoxedId Vtrue le).
      assert (Hs : eval_expr ge empty_env le' m (Etempvar hStrId tvalue) (Vptr bl ofs)).
      { constructor. unfold le'. rewrite PTree.gso by discriminate. exact Hw. }
      assert (Hf0 : eval_expr ge empty_env le' m (field (Etempvar hStrId tvalue) 0)
                                (Vlong (Int64.repr (2 * Z.of_nat n + 1)))).
      { eapply eval_field; [reflexivity | exact Hs |].
        rewrite Z.mul_0_r, Ptrofs.add_zero. exact Hl0. }
      assert (Hf1 : eval_expr ge empty_env le' m (field (Etempvar hStrId tvalue) 1) w1).
      { eapply eval_field; [reflexivity | exact Hs |].
        assert (Hmax : Ptrofs.max_unsigned = 18446744073709551615)
          by (unfold Ptrofs.max_unsigned; rewrite Ptrofs.modulus_eq64 by reflexivity; reflexivity).
        simpl length in Hbound. simpl. rewrite Ptrofs.add_unsigned.
        rewrite (Ptrofs.unsigned_repr 8) by lia.
        rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range ofs); lia).
        exact Hl1. }
      assert (Hord : 0 <= Z.of_nat n < 256) by lia.
      assert (Hb : eval_expr ge empty_env le' m (byte_of (field (Etempvar hStrId tvalue) 0))
                             (Values.Vint (Int.repr (Z.of_nat n)))).
      { apply eval_byte_of; [exact Hord | reflexivity | exact Hf0]. }
      set (kc := Kcall None mf empty_env le' (Kseq set_next (Kloop1 lbody Sskip K))).
      destruct (star_E0_step_event_behaves L DET (loop_state_in mf le m)
                  (Callstate (External putchar_ef putchar_params tint cc_default)
                             [Values.Vint (Int.repr (Z.of_nat n))] kc m) beh
                  (fun t s' => exists r, t = [putchar_event (Z.of_nat n) r] /\ s' = Returnstate (Values.Vint r) kc m))
        as (t & s' & beh' & (r & -> & ->) & -> & Hbeh').
      + eapply star_trans; [eapply loop_test_star; eauto; reflexivity |
                            apply loop_print_star; exact Hb | reflexivity].
      + destruct (rs_put _ _ _ _ Hspec (Z.of_nat n) m) as [r Hr].
        do 2 eexists. apply step_external_function. exact Hr.
      + intros t s' Hst. inversion Hst; subst.
        match goal with H : external_call _ _ _ _ _ _ _ |- _ =>
          destruct (rs_put_inv _ _ _ _ Hspec _ _ _ _ _ H) as (r & -> & -> & ->) end.
        exists r. auto.
      + exact Hbeh.
      + eapply (star_E0_behaves L DET) in Hbeh'; [| apply loop_back_star; exact Hf1].
        destruct (IH F h m w1 _ (PTree.gss _ _ _) Hr1 beh' Hbeh') as (rs & Hlen & ->).
        exists (r :: rs). rewrite string_bytes_cons. split; [simpl; congruence | reflexivity].
  Qed.

End Walker.

(* [make_program] sets [main] to [mainId] *)
Lemma make_program_main body_id types defs p :
  make_program body_id types defs = Ret p -> prog_main p = mainId.
Proof.
  unfold make_program.
  destruct (Ctypes.make_program types defs [body_id] mainId) as [p' | msg] eqn:H;
    intros Heq; inversion Heq; subst. clear Heq.
  revert H. unfold Ctypes.make_program.
  assert (G : forall (r : Errors.res composite_env) (e : r = build_composite_env types),
             match r as a return (a = build_composite_env types -> Errors.res (Ctypes.program function)) with
             | Errors.OK ce => fun Heq =>
                          Errors.OK {| prog_defs := defs; prog_public := [body_id]; prog_main := mainId;
                                prog_types := types; prog_comp_env := ce;
                                prog_comp_env_eq := Ctypes.make_program_obligation_1 types Heq |}
             | Errors.Error e => fun _ => Errors.Error e
             end e = Errors.OK p -> prog_main p = mainId).
  { intros r e. destruct r; intros Heq; inversion Heq; reflexivity. }
  exact (G _ eq_refl).
Qed.

Lemma translate_fundefs_gfun nparam prims cenv unboxed fenv tmp fds :
  forall funs, translate_fundefs nparam prims cenv unboxed fenv tmp fds = Ret funs ->
  forall id g, In (id, g) funs -> exists f, g = Gfun f.
Proof.
  induction fds as [f t ps e fds IH |]; simpl; intros funs Htr id g Hin.
  - bind_inv Htr. bind_inv Htr. injection Htr as <-.
    destruct Hin as [Hin | Hin]; [inversion Hin; eauto | eapply IH; eauto].
  - injection Htr as <-. destruct Hin.
Qed.

Lemma harness_ids_small id :
  In id (map fst harness_defs) -> (id < 100)%positive.
Proof. simpl. intros H. repeat (destruct H as [<- | H]; [reflexivity |]). destruct H. Qed.

(* The definitions of [compile] have distinct names, which are not those of the harness,
   the runtime among them, and no variables *)
Lemma compile_defs body_name nparam prims e cenv unboxed nenv names header prog :
  compile body_name bodyId [] nparam prims e cenv unboxed nenv = Ret (names, header, prog) ->
  (forall x, bound_var e x -> (100 <= x)%positive) ->
  unique_bindings e ->
  list_norepet (map fst (prog_defs prog ++ harness_defs)) /\
  incl runtime_defs (prog_defs prog) /\
  (forall id v, ~ In (id, Gvar v) (prog_defs prog ++ harness_defs)).
Proof.
  intros Hcomp Hid Hub.
  unfold compile in Hcomp. rewrite ptr64 in Hcomp.
  destruct (ctor_arities_ok cenv); [| discriminate]. cbv beta iota zeta in Hcomp.
  bind_inv_as Hcomp chk Hchk. bind_inv_as Hcomp defs Hdefs. bind_inv_as Hcomp prog' Hprog'. bind_inv_as Hcomp header' Hheader.
  apply Ret_inj in Hcomp. assert (Hprog_eq : prog' = prog) by congruence. subst prog'.
  destruct (make_program_inv _ _ _ _ Hprog') as [Hdefs_eq _]. rewrite Hdefs_eq.
  destruct (translate_program_names _ _ _ _ _ _ _ _ _ Hdefs Hub Hid (bodyId_ok e Hid))
    as [Hnr Hincl].
  unfold translate_program in Hdefs.
  replace (match e with Efun fds main => (fds, main) | _ => (Fnil, e) end)
    with (functions e, main_exp e) in Hdefs by (destruct e; reflexivity).
  bind_inv Hdefs. bind_inv Hdefs. injection Hdefs as Hdefs. subst defs.
  rename x into funs. rename E into Hfuns.
  split; [| split; [exact Hincl |]].
  - rewrite map_app. apply list_norepet_app. split; [exact Hnr |]. split.
    + simpl. repeat constructor; simpl; intros H; repeat (destruct H as [H | H]; [discriminate H |]);
        destruct H.
    + intros x y Hx Hy ->. pose proof (harness_ids_small _ Hy) as Hy'.
      simpl in Hx, Hy.
      destruct Hx as [<- | [<- | Hx]];
        [repeat (destruct Hy as [Hy | Hy]; [discriminate Hy |]); destruct Hy
        | repeat (destruct Hy as [Hy | Hy]; [discriminate Hy |]); destruct Hy |].
      rewrite map_app in Hx. apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      * erewrite translate_fundefs_names in Hx by exact Hfuns.
        apply all_fun_name_bound, functions_bound, Hid in Hx. lia.
      * destruct Hx as [<- | []].
        repeat (destruct Hy as [Hy | Hy]; [discriminate Hy |]); destruct Hy.
  - intros id v Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + destruct Hin as [Hin | [Hin | Hin]]; [discriminate | discriminate |].
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * destruct (translate_fundefs_gfun _ _ _ _ _ _ _ _ Hfuns _ _ Hin). discriminate.
      * destruct Hin as [Hin | []]. discriminate.
    + simpl in Hin. repeat (destruct Hin as [Hin | Hin]; [discriminate Hin |]). destruct Hin.
Qed.

(* The temps of [main] after [ti = make_tinfo()] *)
Definition main_le1 (v : Values.val) : temp_env :=
  PTree.set hTinfoId v (create_undef_temps (fn_temps main_fn)).

Definition body_kont (le : temp_env) : cont :=
  Kcall (Some hStrId) main_fn empty_env le (Kseq (Ssequence main_loop ret0) Kstop).

Section Main.

  Context (p : Clight.program) (cenv : ctor_env) (unboxed : M.t unit) (gc_inv : heap -> mem -> block -> Z -> Prop).

  Local Notation ge := (globalenv p).
  Local Notation L := (semantics2 p).

  (* From the start of [main] to the call of the body *)
  Lemma main_start_star m0 tb tofs m1 bt bb fn :
    Genv.find_symbol ge makeTinfoId = Some bt ->
    Genv.find_funct_ptr ge bt = Some (External make_tinfo_ef make_tinfo_params (tptr tinfoT) cc_default) ->
    external_call make_tinfo_ef ge [] m0 E0 (Vptr tb (Ptrofs.repr tofs)) m1 ->
    Genv.find_symbol ge bodyId = Some bb ->
    Genv.find_funct_ptr ge bb = Some (Internal fn) ->
    type_of_function fn = Tfunction [tptr tinfoT] tvalue cc_default ->
    Star L (Callstate (Internal main_fn) [] Kstop m0) E0
         (Callstate (Internal fn) [Vptr tb (Ptrofs.repr tofs)]
                    (body_kont (main_le1 (Vptr tb (Ptrofs.repr tofs)))) m1).
  Proof.
    intros Hbt Hft Hinit Hbb Hfb Hty.
    eapply star_step.
    { apply step_internal_function.
      econstructor; [constructor | constructor | intros ? ? [] | constructor | reflexivity]. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_call; [reflexivity | apply eval_fun_var; exact Hbt | constructor |
                         apply find_funct_zero; exact Hft | reflexivity]. }
    eapply star_step. { apply step_external_function. exact Hinit. }
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_call; [reflexivity | apply eval_fun_var; exact Hbb | |
                         apply find_funct_zero; exact Hfb | simpl; rewrite Hty; reflexivity].
      econstructor; [constructor; apply PTree.gss | reflexivity | constructor]. }
    apply star_refl.
    all: reflexivity.
  Qed.

  (* From the return of the body to the loop head *)
  Lemma body_return_star le w m :
    Star L (Returnstate w (body_kont le) m) E0 (loop_state (PTree.set hStrId w le) m).
  Proof.
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    apply star_refl.
    all: reflexivity.
  Qed.

End Main.

(* The harness prints the string that the compiled program computes, unless the collector
   runs out of memory *)
Theorem harness_behaves
        {fuel : Type} {Hf : @fuel_resource fuel} {trace : Type} {Ht : @trace_resource trace} :
  forall body_name nparam prims e cenv unboxed nenv names header prog p gc_inv tE tS tb s
         (c : fuel) (t : trace),
    closed_exp e ->
    unique_bindings e ->
    (forall x, bound_var e x -> (100 <= x)%positive) ->
    compile body_name bodyId [] nparam prims e cenv unboxed nenv = Ret (names, header, prog) ->
    make_harness_program (prog_defs prog) = Ret p ->
    runtime_spec cenv unboxed (globalenv p) gc_inv ->
    ctor_rep_of cenv tE = Ret (Constant 0) ->
    ctor_rep_of cenv tS = Ret (Block 0 2) ->
    (forall n, (n < 256)%nat -> ctor_rep_of cenv (tb n) = Ret (Constant (Z.of_nat n))) ->
    bstep_fuel cenv (M.empty val) e c (Res (str_val tE tS tb s)) t ->
    forall beh, program_behaves (semantics2 p) beh ->
      (exists rs, length rs = length (string_bytes s) /\
                  beh = Terminates (putchar_trace (string_bytes s) rs) Int.zero) \/
      (exists ev, oom_event ev /\ behavior_prefix [ev] beh).
Proof.
  intros body_name nparam prims e cenv unboxed nenv names header prog p gc_inv tE tS tb s c t
         Hcl Hub Hid Hcomp Hmk Hspec HtE HtS Htb Hstep beh Hbeh.
  pose proof (semantics2_determinate p) as DET.
  destruct (compile_defs _ _ _ _ _ _ _ _ _ _ Hcomp Hid Hub) as (Hnr & Hincl & Hnovar).
  pose proof Hmk as Hmk'. unfold make_harness_program in Hmk'.
  destruct (make_program_inv _ _ _ _ Hmk') as [Hpd _].
  pose proof (make_program_main _ _ _ _ Hmk') as Hmain.
  destruct (make_program_ok _ _ _ Hmk' Hnr) as [Hrt Hhas].
  { intros d Hd. apply in_or_app. left. auto. }
  assert (Hhas' : has_functions (globalenv p) (prog_defs prog)).
  { intros id fn Hin. apply Hhas. apply in_or_app. now left. }
  assert (Hnr' : list_norepet (map fst (prog_defs p))) by (rewrite Hpd; exact Hnr).
  assert (Hharness : forall id fd, In (id, Gfun fd) harness_defs ->
                     exists b, Genv.find_symbol (globalenv p) id = Some b /\
                               Genv.find_funct_ptr (globalenv p) b = Some fd).
  { intros id fd Hin. apply program_function; [exact Hnr' |].
    rewrite Hpd. apply in_or_app. now right. }
  destruct (Hharness mainId (Internal main_fn)) as (bm & Hbm & Hfm).
  { simpl. tauto. }
  destruct (Hharness makeTinfoId (External make_tinfo_ef make_tinfo_params (tptr tinfoT) cc_default))
    as (bt & Hbt & Hft).
  { simpl. tauto. }
  destruct (Hharness putcharId (External putchar_ef putchar_params tint cc_default))
    as (bpc & Hbpc & Hfpc).
  { simpl. tauto. }
  destruct (compile_program_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Hcomp Hrt Hhas') as (tmp & Htmp & _ & Hprog).
  destruct (program_correct (fuel := fuel) (trace := trace) nparam prims e cenv unboxed tmp (globalenv p)
                            gc_inv (gc_oom (globalenv p)) bodyId Hprog Htmp Hid Hub Hcl
                            (rs_gc _ _ _ _ Hspec) (rs_isptr _ _ _ _ Hspec))
    as (bb & fn & Hbb & Hfb & Hty & Hcorr).
  (* the initial state *)
  destruct (Genv.init_mem_exists p) as [m0 Hm0].
  { intros id v Hin. exfalso. change (In (id, Gvar v) (prog_defs p)) in Hin.
    rewrite Hpd in Hin. exact (Hnovar _ _ Hin). }
  assert (Hinit : initial_state p (Callstate (Internal main_fn) [] Kstop m0)).
  { econstructor; [exact Hm0 | rewrite Hmain; exact Hbm | exact Hfm | reflexivity]. }
  assert (Hbeh0 : state_behaves (semantics2 p) (Callstate (Internal main_fn) [] Kstop m0) beh).
  { inversion Hbeh as [s0 beh0 Hs0 Hb0 | Hnone]; subst.
    - rewrite <- (sd_initial_determ DET _ _ Hs0 Hinit). exact Hb0.
    - exfalso. exact (Hnone _ Hinit). }
  (* up to the call of the body *)
  destruct (rs_init _ _ _ _ Hspec m0) as (tib & tofs & h & m1 & Hti & Htinfo).
  pose proof (main_start_star p m0 tib tofs m1 bt bb fn Hbt Hft Hti Hbb Hfb Hty) as Hstart.
  set (kb := body_kont (main_le1 (Vptr tib (Ptrofs.repr tofs)))) in *.
  destruct (Hcorr _ c t Hstep 0%nat tib tofs h [] m1 Htinfo) as [Habort | Hret].
  - (* the collector runs out of memory *)
    right.
    destruct (Habort kb I) as (s' & Hstar & Hoom).
    assert (Hbeh' : state_behaves (semantics2 p) s' beh).
    { eapply (star_E0_behaves (semantics2 p) DET); [| exact Hbeh0].
      eapply star_trans; [exact Hstart | exact Hstar | reflexivity]. }
    destruct Hoom as (ef & tys & ty & cc & args & k & m & -> & Hex & Hall).
    destruct (prefix_behaves_gen (semantics2 p) DET (Callstate (External ef tys ty cc) args k m) beh (fun t => exists ev, t = [ev] /\ oom_event ev))
      as (t' & (ev & -> & Hev) & Hpre).
    + destruct Hex as (t' & v' & m' & Hx).
      exists t', (Returnstate v' k m'). apply step_external_function. exact Hx.
    + intros t' s'' Hst. inversion Hst; subst. eauto.
    + exact Hbeh'.
    + exists ev. auto.
  - (* the body returns the string *)
    left.
    destruct Hret as (w & h' & m' & Hsteps & Hpost).
    destruct (Hsteps kb I) as (j & _ & HN).
    assert (Hbeh' : state_behaves (semantics2 p) (loop_state (PTree.set hStrId w (main_le1 (Vptr tib (Ptrofs.repr tofs)))) m') beh).
    { eapply (star_E0_behaves (semantics2 p) DET); [| exact Hbeh0].
      eapply star_trans; [exact Hstart | |reflexivity].
      eapply star_trans; [eapply starN_star; exact HN | apply body_return_star | reflexivity]. }
    eapply (walker_behaves p cenv unboxed gc_inv Hspec) with (mf := main_fn); eauto.
    + destruct Hrt as [_ _ Hisptr]. exact Hisptr.
    + apply PTree.gss.
    + exact (proj1 Hpost).
Qed.
