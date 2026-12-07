(* [reader_behaves]: the reading loop; [harness_input_behaves]: the whole input harness. *)

From Stdlib Require Import ZArith.ZArith Lia Lists.List.
From Stdlib Require Strings.Byte Sets.Ensembles.
From compcert Require Import lib.Coqlib lib.Maps lib.Integers common.AST common.Values
     common.Memory common.Events common.Globalenvs common.Smallstep common.Behaviors
     cfrontend.Ctypes cfrontend.Cop cfrontend.Clight Clightdefs.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require Import term identifiers algebra eval.
From CertiRocq.Codegen Require Import LambdaANF_to_C LambdaANF_to_C_rel LambdaANF_to_C_memory
     LambdaANF_to_C_clight LambdaANF_to_C_correct LambdaANF_to_C_import Clight_determinism
     Behaviors_determ Harness Harness_input Harness_correct.

Import ListNotations.
Local Open Scope Z_scope.

(* The program runs out of memory after reading a prefix [l1] of [l] *)
Definition oom_after (l : list int) (beh : program_behavior) : Prop :=
  exists l1 l2 ev, l = (l1 ++ l2)%list /\ oom_event ev /\
                   behavior_prefix (getchar_trace l1 ++ [ev]) beh.

Lemma getchar_results_cons r t :
  getchar_results (getchar_event r :: t) = r :: getchar_results t.
Proof. reflexivity. Qed.

Lemma reads_cons l r beh :
  reads l (behavior_app [getchar_event r] beh) ->
  exists l', l = r :: l' /\ reads l' beh.
Proof.
  intros H. destruct (H [getchar_event r]) as [l0 Hl0]; [exists beh; reflexivity |].
  exists l0. split; [symmetry; exact Hl0 |].
  intros t [beh' ->]. destruct (H (getchar_event r :: t)) as [l1 Hl1].
  { exists beh'. rewrite <- behavior_app_assoc. reflexivity. }
  rewrite getchar_results_cons in Hl1. rewrite <- Hl0 in Hl1. simpl in Hl1.
  injection Hl1 as Hl1. eauto.
Qed.

Lemma oom_after_cons l r beh :
  oom_after l beh -> oom_after (r :: l) (behavior_app [getchar_event r] beh).
Proof.
  intros (l1 & l2 & ev & -> & Hev & [beh' ->]).
  exists (r :: l1), l2, ev. split; [reflexivity |]. split; [exact Hev |].
  exists beh'. rewrite <- behavior_app_assoc. reflexivity.
Qed.

Lemma repr_val_word cenv unboxed ge F h m v w : repr_val cenv unboxed ge F h m v w -> is_word w.
Proof. intros H. inversion H; exact I. Qed.

Section Reader.

  Context (p : Clight.program) (cenv : ctor_env) (unboxed : M.t unit) (gc_inv : heap -> mem -> block -> Z -> Prop).

  Local Notation ge := (globalenv p).
  Local Notation L := (semantics2 p).

  Context (Hspec : runtime_input_spec cenv unboxed ge gc_inv) (Hrt : runtime_ok ge)
          (Hget : exists b, Genv.find_symbol ge getcharId = Some b /\
                            Genv.find_funct_ptr ge b
                            = Some (External getchar_ef getchar_params tint cc_default)).

  Context (tE tS : ctor_tag) (tb : nat -> ctor_tag)
          (HtS : ctor_rep_of cenv tS = Ret (Block 0 2))
          (Htb : forall n, (n < 256)%nat -> ctor_rep_of cenv (tb n) = Ret (Constant (Z.of_nat n))).

  (* The enclosing function, the continuation after the loop and the thread info *)
  Context (f : function) (K : cont) (ti : block) (tofs : Z).

  Let Hcol : collector_ok cenv unboxed ge gc_inv (gc_oom ge) := rs_gc _ _ _ _ (rs_base _ _ _ _ Hspec).
  Let Hstructs : structs_ok ge := rt_structs _ Hrt.

  (* [acc] holds the reversed input read so far *)
  Definition rinv (acc : string) (le : temp_env) (h : heap) (m : mem) : Prop :=
    exists w, le ! tinfoId = Some (Vptr ti (Ptrofs.repr tofs)) /\ le ! hAccId = Some w /\
              repr_val cenv unboxed ge (fun _ _ => False) h m (str_val tE tS tb acc) w /\
              tinfo_ok cenv unboxed ge gc_inv h [] m ti tofs.

  Lemma rinv_set acc le h m x v :
    x <> tinfoId -> x <> hAccId -> rinv acc le h m -> rinv acc (PTree.set x v le) h m.
  Proof.
    intros H1 H2 (w & Hti & Hacc & Hw & Hok). exists w.
    rewrite !PTree.gso by auto. auto.
  Qed.

  Lemma check_correct acc le h m :
    rinv acc le h m ->
    stmt_aborts ge (gc_oom ge) f empty_env reader_check le m \/
    exists le1 h1 m1, runs ge f empty_env reader_check le m le1 m1 /\ rinv acc le1 h1 m1 /\
      le1 ! allocId = Some (Vptr (free_block h1) (Ptrofs.repr (free_start h1))) /\
      free_start h1 + 24 <= free_end h1 /\
      (forall x, x <> hAccId -> x <> allocId -> le1 ! x = le ! x).
  Proof.
    intros (w & Hti & Hacc & Hw & Hok).
    pose proof Hok as [Hwf Hsync].
    pose proof (wf_free _ _ _ _ _ _ _ _ _ Hwf) as [Hfh [Hfr1 Hfr2] Hfs Hfa Hfp].
    pose proof (wf_range _ _ _ _ _ _ _ _ _ Hwf) as (Ht0 & Htmax & Htal).
    assert (Haddr : forall d, 0 <= d <= tinfo_size ->
                              Ptrofs.unsigned (Ptrofs.repr (tofs + d)) = tofs + d).
    { intros d Hd. apply Ptrofs.unsigned_repr. lia. }
    set (le1 := PTree.set allocId (Vptr (free_block h) (Ptrofs.repr (free_start h))) le).
    assert (Hti1 : le1 ! tinfoId = Some (Vptr ti (Ptrofs.repr tofs))).
    { unfold le1. rewrite PTree.gso by discriminate. exact Hti. }
    assert (Hacc1 : le1 ! hAccId = Some w).
    { unfold le1. rewrite PTree.gso by discriminate. exact Hacc. }
    assert (Hrun1 : runs ge f empty_env (Sset allocId tinfo_alloc) le m le1 m).
    { apply runs_set. eapply eval_load.
      - apply eval_tinfo_alloc; [exact Hstructs | exact Hti].
      - reflexivity.
      - rewrite Haddr by ofs_lia. exact Hsync. }
    assert (Htest : eval_expr ge empty_env le1 m
              (Ebinop Olt (Ebinop Osub tinfo_limit alloc tintnat) (const 3 tintnat) tint)
              (Val.of_bool (if zlt ((free_end h - free_start h) / 8) 3 then true else false))).
    { apply eval_room_test with (ab := free_block h); try lia.
      - rewrite int64_max_signed. lia.
      - eapply eval_load.
        + apply eval_tinfo_limit; [exact Hstructs | exact Hti1].
        + reflexivity.
        + rewrite Haddr by ofs_lia. exact (wf_limit _ _ _ _ _ _ _ _ _ Hwf).
      - unfold le1. apply PTree.gss. }
    destruct (zlt ((free_end h - free_start h) / 8) 3) as [Hlt | Hge].
    2:{ (* there is room *)
      right. exists le1, h, m. split.
      - eapply runs_seq; [exact Hrun1 |].
        eapply runs_ifthenelse; [exact Htest | apply bool_val_of_bool | apply runs_skip].
      - split; [exists w; auto |]. split; [unfold le1; apply PTree.gss |]. split.
        + assert (8 * ((free_end h - free_start h) / 8) <= free_end h - free_start h)
            by (apply Z.mul_div_le; lia).
          lia.
        + intros x Hx1 Hx2. unfold le1. apply PTree.gso. auto. }
    (* acc is saved in args[0] *)
    set (a0 := tofs + args_ofs + 8 * Z.of_nat 0).
    destruct (Mem.valid_access_store m Mptr ti a0 w) as [m1 Hm1].
    { split.
      - intros o Ho. apply (wf_perm _ _ _ _ _ _ _ _ _ Hwf). change (size_chunk Mptr) with 8 in Ho.
        unfold a0 in Ho. ofs_lia.
      - unfold a0. change (align_chunk Mptr) with 8.
        apply Z.divide_add_r; [apply Z.divide_add_r; auto |];
          [exists 3; reflexivity | exists 0; reflexivity]. }
    assert (Ha0 : Ptrofs.unsigned (Ptrofs.repr a0) = a0).
    { unfold a0. apply Ptrofs.unsigned_repr. ofs_lia. }
    assert (Hrun_save : runs ge f empty_env (Sassign (arg 0) (Etempvar hAccId tvalue)) le1 m le1 m1).
    { eapply runs_assign.
      - apply eval_arg; [exact Hstructs | exact Hti1].
      - apply eval_Etempvar. exact Hacc1.
      - reflexivity.
      - reflexivity.
      - eapply repr_val_word. exact Hw.
      - unfold a0 in Ha0, Hm1. rewrite Ha0. exact Hm1. }
    destruct (tinfo_args_change _ _ _ _ _ Hcol h [] m m1 ti tofs Hok) as (Hok1 & Hk1 & _ & _).
    { eapply Mem.store_unchanged_on; [exact Hm1 |]. intros i Hi Hn. apply Hn.
      split; [reflexivity |]. change (size_chunk Mptr) with 8 in Hi. unfold a0 in Hi. ofs_lia. }
    { intros b. eapply store_keeps_perm. exact Hm1. }
    pose proof (repr_val_kept _ _ _ _ _ _ _ _ _ _ Hk1 Hw) as Hw1.
    (* the collector *)
    destruct (rt_gc _ Hrt) as (bgc & fdgc & Hbgc & Hfgc & Htygc).
    assert (Hev_gc : eval_expr ge empty_env le1 m1 (Evar gcRootsId gc_roots_ty) (Vptr bgc Ptrofs.zero)).
    { eapply eval_Elvalue.
      - apply eval_Evar_global; [reflexivity | exact Hbgc].
      - apply deref_loc_reference. reflexivity. }
    assert (Hargs_gc : forall m', eval_exprlist ge empty_env le1 m' [tinfo; const 1 tvalue; const 3 tvalue]
                         gc_roots_params
                         [Vptr ti (Ptrofs.repr tofs); Vlong (Int64.repr 1); Vlong (Int64.repr 3)]).
    { intros m'. econstructor; [apply eval_Etempvar; exact Hti1 | reflexivity |].
      econstructor; [apply eval_const | reflexivity |].
      econstructor; [apply eval_const | reflexivity |].
      constructor. }
    assert (Hfind_gc : Genv.find_funct ge (Vptr bgc Ptrofs.zero) = Some fdgc).
    { simpl. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Hfgc | congruence]. }
    destruct (gc_collect _ _ _ _ _ Hcol bgc fdgc ti tofs h [] m1 1 3 Hbgc Hfgc Hok1)
      as [Habort | (wg & h' & m2 & Hcall & Hroom' & Hok' & Hroots' & Hch')].
    { unfold max_args. lia. }
    { unfold nursery_size. lia. }
    { intros i Hi. assert (i = 0) by lia. subst i. exists w. split.
      - replace (tofs + args_ofs + 8 * 0) with a0 by (unfold a0; lia).
        rewrite (Mem.load_store_same _ _ _ _ _ _ Hm1). f_equal.
        eapply repr_val_load_result. exact Hw.
      - exists (str_val tE tS tb acc). eapply repr_val_mono; [| apply heap_le_refl | exact Hw1].
        auto. }
    { (* the collector aborts the program *)
      left.
      eapply stmt_aborts_seq; [exact Hrun1 |].
      eapply stmt_aborts_ifthenelse; [exact Htest | apply bool_val_of_bool |].
      eapply stmt_aborts_seq; [exact Hrun_save |].
      apply stmt_aborts_seq_l; [discriminate |].
      eapply stmt_aborts_call; [reflexivity | exact Hev_gc | apply Hargs_gc | exact Hfind_gc
                                | exact Htygc | exact Habort]. }
    (* acc is read back *)
    assert (Hrun_call : runs ge f empty_env
                          (Scall None (Evar gcRootsId gc_roots_ty) [tinfo; const 1 tvalue; const 3 tvalue])
                          le1 m1 le1 m2).
    { change le1 with (set_opttemp None wg le1).
      eapply runs_call; [reflexivity | exact Hev_gc | apply Hargs_gc | exact Hfind_gc | exact Htygc |].
      intros k Hk. eapply steps_star. apply (Hcall k Hk). }
    destruct (Hroots' ti a0) with (w := w) as (w' & Hw'l & Hw'r).
    { left. split; [reflexivity |]. exists 0. split; [lia | unfold a0; lia]. }
    { rewrite (Mem.load_store_same _ _ _ _ _ _ Hm1). f_equal.
      eapply repr_val_load_result. exact Hw. }
    pose proof Hok' as [Hwf' Hsync'].
    set (le2 := PTree.set hAccId w' le1).
    set (le3 := PTree.set allocId (Vptr (free_block h') (Ptrofs.repr (free_start h'))) le2).
    assert (Hrun_load : runs ge f empty_env (Sset hAccId (arg 0)) le1 m2 le2 m2).
    { apply runs_set. eapply eval_load.
      - apply eval_arg; [exact Hstructs | exact Hti1].
      - reflexivity.
      - unfold a0 in Ha0, Hw'l. rewrite Ha0. exact Hw'l. }
    assert (Hrun_alloc : runs ge f empty_env (Sset allocId tinfo_alloc) le2 m2 le3 m2).
    { apply runs_set. eapply eval_load.
      - apply eval_tinfo_alloc; [exact Hstructs |]. unfold le2. rewrite PTree.gso by discriminate.
        exact Hti1.
      - reflexivity.
      - rewrite Haddr by ofs_lia. exact Hsync'. }
    right. exists le3, h', m2. split; [| split; [| split; [| split]]].
    - eapply runs_seq; [exact Hrun1 |].
      eapply runs_ifthenelse; [exact Htest | apply bool_val_of_bool |].
      eapply runs_seq; [exact Hrun_save |].
      eapply runs_seq; [exact Hrun_call |].
      eapply runs_seq; [exact Hrun_load | exact Hrun_alloc].
    - exists w'. unfold le3, le2. rewrite !PTree.gso by discriminate. rewrite PTree.gss.
      split; [exact Hti1 | split; [reflexivity | split; [apply Hw'r; exact Hw1 | exact Hok']]].
    - unfold le3. apply PTree.gss.
    - lia.
    - intros x Hx1 Hx2. unfold le3, le2, le1. rewrite !PTree.gso by auto. reflexivity.
  Qed.

  Lemma cons_correct c acc le h m :
    rinv acc le h m ->
    le ! hCharId = Some (Values.Vint (Int.repr (Z.of_nat (Byte.to_nat c)))) ->
    le ! allocId = Some (Vptr (free_block h) (Ptrofs.repr (free_start h))) ->
    free_start h + 24 <= free_end h ->
    exists le2 h2 m2, runs ge f empty_env reader_cons le m le2 m2 /\
                      rinv (String.String c acc) le2 h2 m2.
  Proof.
    intros (w & Hti & Hacc & Hw & Hok) Hch Hal Hroom.
    pose proof Hok as [Hwf Hsync].
    pose proof (wf_free _ _ _ _ _ _ _ _ _ Hwf) as [Hfh [Hfr1 Hfr2] Hfs Hfa Hfp].
    pose proof (wf_range _ _ _ _ _ _ _ _ _ Hwf) as (Ht0 & Htmax & Htal).
    set (n := Byte.to_nat c) in *.
    assert (Hn : (n < 256)%nat) by (pose proof (Byte.to_nat_bounded c); unfold n; lia).
    set (bw := Vlong (Int64.repr (2 * Z.of_nat n + 1))).
    set (le_a := PTree.set hByteId bw le).
    assert (Hrun_a : runs ge f empty_env (Sset hByteId byte_word) le m le_a m).
    { apply runs_set. apply eval_byte_word; [lia | exact Hch]. }
    destruct (Mem.valid_access_store m Mptr (free_block h) (free_start h)
                                     (Vlong (Int64.repr (block_header 0 2)))) as [m0 Hm0].
    { split; [| exact Hfa]. intros o Ho. change (size_chunk Mptr) with 8 in Ho. apply Hfp. lia. }
    set (ws := [bw; w]).
    destruct (store_words_exists ws m0 (free_block h) (free_start h + 8)) as [m' Hm'].
    { intros o Ho. eapply Mem.perm_store_1; [exact Hm0 |]. apply Hfp. simpl in Ho. lia. }
    { apply Z.divide_add_r; [exact Hfa | exists 1; reflexivity]. }
    set (vs := [str_byte tb c; str_val tE tS tb acc]).
    assert (Hrs : Forall2 (repr_val cenv unboxed ge (fun _ _ => False) h m) vs ws).
    { constructor; [| constructor; [exact Hw | constructor]].
      unfold str_byte, bw. fold n.
      change (2 * Z.of_nat n + 1) with (constant_value (Z.of_nat n)).
      apply Repr_constant. apply Htb. exact Hn. }
    destruct (new_block_repr _ _ _ _ _ Hcol (fun _ _ => False) h [] m m0 m' ti tofs tS vs ws 0
                             Hwf (ctor_rep_of_at _ _ _ _ _ HtS)) as (Hnew & Hk & Hwf'); auto.
    { unfold max_block_ordinal. lia. }
    { discriminate. }
    change (Z.of_nat (length vs)) with 2 in Hnew, Hk, Hwf'.
    set (h2 := alloc_block h 2) in *.
    set (wx := Vptr (free_block h) (Ptrofs.repr (free_start h + 8))) in *.
    set (le_b := PTree.set allocId (Vptr (free_block h) (Ptrofs.repr (free_start h + 8 * (2 + 1))))
                           (PTree.set hBlockId wx le_a)).
    assert (Hrun_b : runs ge f empty_env (new_block hBlockId (block_header 0 2) 2) le_a m le_b m0).
    { apply runs_new_block; try lia; [| discriminate | exact Hm0].
      unfold le_a. rewrite PTree.gso by discriminate. exact Hal. }
    assert (Hofs : Ptrofs.unsigned (Ptrofs.repr (free_start h + 8)) = free_start h + 8).
    { apply Ptrofs.unsigned_repr. lia. }
    assert (Hrun_c : runs ge f empty_env
                          (store_fields hBlockId 0 (map (var_expr 0 (M.empty nat)) [hByteId; hAccId]))
                          le_b m0 le_b m').
    { eapply runs_store_fields with (ws := ws) (b := free_block h)
                                    (ofs := Ptrofs.repr (free_start h + 8)).
      - unfold le_b. rewrite PTree.gso by discriminate. apply PTree.gss.
      - unfold le_b, le_a.
        constructor; [| constructor; [| constructor]]; unfold var_val; rewrite PTree.gempty;
          rewrite !PTree.gso by discriminate; [apply PTree.gss | exact Hacc].
      - constructor; [exact I | constructor; [eapply repr_val_word; exact Hw | constructor]].
      - intros y _ Hy. exfalso. apply Hy. apply PTree.gempty.
      - rewrite Hofs. simpl. lia.
      - rewrite Hofs. replace (free_start h + 8 + 8 * Z.of_nat 0) with (free_start h + 8) by lia.
        exact Hm'. }
    set (va := Vptr (free_block h) (Ptrofs.repr (free_start h + 8 * (2 + 1)))).
    destruct (Mem.valid_access_store m' Mptr ti (tofs + alloc_ofs) va) as [m'' Hm''].
    { split.
      - intros o Ho. apply (wf_perm _ _ _ _ _ _ _ _ _ Hwf'). change (size_chunk Mptr) with 8 in Ho.
        ofs_lia.
      - change (align_chunk Mptr) with 8. unfold alloc_ofs. rewrite Z.add_0_r. exact Htal. }
    assert (Hrun_d : runs ge f empty_env (Sassign tinfo_alloc alloc) le_b m' le_b m'').
    { eapply runs_assign.
      - apply eval_tinfo_alloc; [exact Hstructs |]. unfold le_b, le_a.
        rewrite !PTree.gso by discriminate. exact Hti.
      - apply eval_Etempvar. unfold le_b. apply PTree.gss.
      - reflexivity.
      - reflexivity.
      - exact I.
      - rewrite Ptrofs.unsigned_repr by ofs_lia. exact Hm''. }
    set (le2 := PTree.set hAccId wx le_b).
    assert (Hrun_e : runs ge f empty_env (Sset hAccId (Etempvar hBlockId tvalue)) le_b m'' le2 m'').
    { apply runs_set. apply eval_Etempvar. unfold le_b. rewrite PTree.gso by discriminate.
      apply PTree.gss. }
    exists le2, h2, m''. split.
    - eapply runs_seq; [exact Hrun_a |].
      eapply runs_seq; [exact Hrun_b |].
      eapply runs_seq; [exact Hrun_c |].
      eapply runs_seq; [exact Hrun_d | exact Hrun_e].
    - exists wx. split; [| split; [| split]].
      + unfold le2, le_b, le_a. rewrite !PTree.gso by discriminate. exact Hti.
      + apply PTree.gss.
      + eapply repr_val_unchanged; [| exact Hnew].
        eapply Mem.store_unchanged_on; [exact Hm'' |]. intros i _ [Hb _].
        exact (wf_block _ _ _ _ _ _ _ _ _ Hwf Hb).
      + split.
        * eapply tinfo_wf_store_tinfo; [exact Hcol | exact Hwf' | exact Hm'' |]. left. change (size_chunk Mptr) with 8. ofs_lia.
        * rewrite (Mem.load_store_same _ _ _ _ _ _ Hm''). reflexivity.
  Qed.

  Definition kloop : cont := Kloop1 reader_body Sskip K.
  Definition kget (le : temp_env) : cont :=
    Kcall (Some hCharId) f empty_env le
          (Kseq (Ssequence (Sifthenelse char_bad Sbreak Sskip) (Ssequence reader_check reader_cons))
                kloop).
  Definition getchar_fd : fundef := External getchar_ef getchar_params tint cc_default.

  Lemma loop_call_star le m :
    Star L (Clight.State f reader_loop K empty_env le m) E0 (Callstate getchar_fd [] (kget le) m).
  Proof.
    destruct Hget as (bg & Hbg & Hfg).
    eapply star_step. { apply step_loop. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_call with (vf := Vptr bg Ptrofs.zero).
      - reflexivity.
      - apply eval_fun_var. exact Hbg.
      - constructor.
      - apply find_funct_zero. exact Hfg.
      - reflexivity. }
    apply star_refl.
    all: reflexivity.
  Qed.

  Lemma getchar_exists k m : exists t s', Step L (Callstate getchar_fd [] k m) t s'.
  Proof.
    destruct (rs_get _ _ _ _ Hspec m) as [r Hr].
    exists [getchar_event r], (Returnstate (Values.Vint r) k m).
    apply step_external_function. exact Hr.
  Qed.

  Lemma getchar_step k m t s' :
    Step L (Callstate getchar_fd [] k m) t s' ->
    exists r, t = [getchar_event r] /\ s' = Returnstate (Values.Vint r) k m.
  Proof.
    intros H. inversion H; subst.
    match goal with Hx : external_call _ _ _ _ _ _ _ |- _ =>
      destruct (rs_get_inv _ _ _ _ Hspec _ _ _ _ Hx) as (r & -> & -> & ->) end.
    eauto.
  Qed.

  Lemma after_eof_star le m :
    Star L (Returnstate (Values.Vint Int.mone) (kget le) m) E0
         (Clight.State f Sskip K empty_env (PTree.set hCharId (Values.Vint Int.mone) le) m).
  Proof.
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_ifthenelse; [apply eval_char_bad; apply PTree.gss | apply bool_val_of_bool]. }
    rewrite char_bad_eof.
    eapply star_step. { apply step_break_seq. }
    eapply star_step. { apply step_break_loop1. }
    apply star_refl.
    all: reflexivity.
  Qed.

  Lemma after_byte_star le m r :
    (255 <? Int.unsigned r) = false ->
    Star L (Returnstate (Values.Vint r) (kget le) m) E0
         (Clight.State f reader_check (Kseq reader_cons kloop) empty_env
                (PTree.set hCharId (Values.Vint r) le) m).
  Proof.
    intros Hr.
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_ifthenelse; [apply eval_char_bad; apply PTree.gss | apply bool_val_of_bool]. }
    rewrite Hr.
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    apply star_refl.
    all: reflexivity.
  Qed.

  Lemma loop_back_star le m :
    Star L (Clight.State f Sskip kloop empty_env le m) E0 (Clight.State f reader_loop K empty_env le m).
  Proof.
    eapply star_step. { apply step_skip_or_continue_loop1. left. reflexivity. }
    eapply star_step. { apply step_skip_loop2. }
    apply star_refl.
    all: reflexivity.
  Qed.

  (* The reader reads [s], then the loop exits with [String.rev acc s] in [acc] *)
  Lemma reader_behaves s : forall acc le h m beh,
    rinv acc le h m ->
    state_behaves L (Clight.State f reader_loop K empty_env le m) beh ->
    reads (in_ints (string_bytes s)) beh ->
    oom_after (in_ints (string_bytes s)) beh \/
    exists le' h' m' beh', rinv (String.rev acc s) le' h' m' /\
      beh = behavior_app (in_trace (string_bytes s)) beh' /\
      state_behaves L (Clight.State f Sskip K empty_env le' m') beh'.
  Proof.
    pose proof (semantics2_determinate p) as DET.
    induction s as [| c s IH]; intros acc le h m beh Hinv Hbeh Hreads;
      (destruct (star_E0_step_event_behaves L DET _ _ beh
                   (fun t s' => exists r, t = [getchar_event r] /\
                                          s' = Returnstate (Values.Vint r) (kget le) m)
                   (loop_call_star le m))
        as (t & s' & beh' & (r & -> & ->) & -> & Hbeh');
       [apply getchar_exists | apply getchar_step | exact Hbeh |]);
      destruct (reads_cons _ _ _ Hreads) as (l' & Hl & Hreads').
    - (* end of input *)
      simpl in Hl. injection Hl as <- <-.
      right. exists (PTree.set hCharId (Values.Vint Int.mone) le), h, m, beh'.
      split; [apply rinv_set; [discriminate | discriminate | exact Hinv] |].
      split; [reflexivity |].
      eapply (star_E0_behaves L DET); [apply after_eof_star | exact Hbeh'].
    - (* a byte *)
      rewrite string_bytes_cons in Hl |- *.
      set (b := Z.of_nat (Byte.to_nat c)) in *.
      assert (Hb : 0 <= b < 256) by (pose proof (Byte.to_nat_bounded c); unfold b; lia).
      simpl in Hl. injection Hl as <- <-.
      set (le0 := PTree.set hCharId (Values.Vint (Int.repr b)) le).
      assert (Hinv0 : rinv acc le0 h m).
      { apply rinv_set; [discriminate | discriminate | exact Hinv]. }
      pose proof (after_byte_star le m (Int.repr b) (char_bad_byte b Hb)) as Hst0.
      destruct (check_correct acc le0 h m Hinv0)
        as [Hab | (le1 & h1 & m1 & Hrun1 & Hinv1 & Hal1 & Hroom1 & Hle1)].
      + (* out of memory in the collector *)
        left.
        destruct (Hab (Kseq reader_cons kloop)) as (s'' & Hst & Hoom).
        assert (Hbeh'' : state_behaves L s'' beh').
        { eapply (star_E0_behaves L DET); [| exact Hbeh'].
          eapply star_trans; [exact Hst0 | exact Hst | reflexivity]. }
        destruct Hoom as (ef & tys & ty & cc & args & k & m' & -> & Hex & Hall).
        destruct (prefix_behaves_gen L DET (Callstate (External ef tys ty cc) args k m') beh'
                                     (fun t => exists ev, t = [ev] /\ oom_event ev))
          as (t' & (ev & -> & Hev) & [beh2 ->]).
        * destruct Hex as (t' & v' & m'' & Hx).
          exists t', (Returnstate v' k m''). apply step_external_function. exact Hx.
        * intros t' s3 Hs3. inversion Hs3; subst. eauto.
        * exact Hbeh''.
        * exists [Int.repr b], (in_ints (string_bytes s)), ev.
          split; [reflexivity |]. split; [exact Hev |].
          exists beh2. rewrite <- behavior_app_assoc. reflexivity.
      + assert (Hch1 : le1 ! hCharId = Some (Values.Vint (Int.repr b))).
        { rewrite Hle1 by discriminate. apply PTree.gss. }
        destruct (cons_correct c acc le1 h1 m1 Hinv1 Hch1 Hal1 Hroom1)
          as (le2 & h2 & m2 & Hrun2 & Hinv2).
        assert (Hbeh2 : state_behaves L (Clight.State f reader_loop K empty_env le2 m2) beh').
        { eapply (star_E0_behaves L DET); [| exact Hbeh'].
          eapply star_trans; [exact Hst0 | | reflexivity].
          eapply star_trans; [apply (proj1 Hrun1) | | reflexivity].
          eapply star_step; [apply step_skip_seq | | reflexivity].
          eapply star_trans; [apply (proj1 Hrun2) | apply loop_back_star | reflexivity]. }
        destruct (IH (String.String c acc) le2 h2 m2 beh' Hinv2 Hbeh2 Hreads')
          as [Hoom | (le' & h' & m' & beh'' & Hinv' & -> & Hb')].
        * left. apply oom_after_cons. exact Hoom.
        * right. exists le', h', m', beh''. split; [exact Hinv' |]. split; [| exact Hb'].
          rewrite <- behavior_app_assoc. reflexivity.
  Qed.

End Reader.

(* The temps of [main] after [ti = make_tinfo(); acc = 1] *)
Definition input_le1 (v : Values.val) : temp_env :=
  PTree.set hAccId (Vlong (Int64.repr 1))
            (PTree.set tinfoId v (create_undef_temps (fn_temps main_input_fn))).

Definition input_rest : statement :=
  Ssequence (Scall (Some hStrId) (Evar bodyId body_input_ty) [tinfo; Etempvar hAccId tvalue])
            (Ssequence empty_check (Ssequence main_loop ret0)).

Definition input_kont (le : temp_env) : cont :=
  Kcall (Some hStrId) main_input_fn empty_env le
        (Kseq (Ssequence empty_check (Ssequence main_loop ret0)) Kstop).

Section MainInput.

  Context (p : Clight.program).

  Local Notation ge := (globalenv p).
  Local Notation L := (semantics2 p).

  (* From the start of [main] to the reader loop *)
  Lemma input_start_star m0 tb tofs m1 bt :
    Genv.find_symbol ge makeTinfoId = Some bt ->
    Genv.find_funct_ptr ge bt = Some (External make_tinfo_ef make_tinfo_params (tptr tinfoT) cc_default) ->
    external_call make_tinfo_ef ge [] m0 E0 (Vptr tb (Ptrofs.repr tofs)) m1 ->
    Star L (Callstate (Internal main_input_fn) [] Kstop m0) E0
         (Clight.State main_input_fn reader_loop (Kseq input_rest Kstop) empty_env
                       (input_le1 (Vptr tb (Ptrofs.repr tofs))) m1).
  Proof.
    intros Hbt Hft Hinit.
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
    eapply star_step. { apply step_set. apply eval_acc_init. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    apply star_refl.
    all: reflexivity.
  Qed.

  (* From the end of the reader to the call of the body *)
  Lemma input_call_star le m tb tofs w bb fn :
    le ! tinfoId = Some (Vptr tb (Ptrofs.repr tofs)) -> le ! hAccId = Some w -> is_word w ->
    Genv.find_symbol ge bodyId = Some bb ->
    Genv.find_funct_ptr ge bb = Some (Internal fn) ->
    type_of_function fn = Tfunction [tptr tinfoT; tvalue] tvalue cc_default ->
    Star L (Clight.State main_input_fn Sskip (Kseq input_rest Kstop) empty_env le m) E0
         (Callstate (Internal fn) [Vptr tb (Ptrofs.repr tofs); w] (input_kont le) m).
  Proof.
    intros Hti Hacc Hw Hbb Hfb Hty.
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_call; [reflexivity | apply eval_fun_var; exact Hbb | |
                         apply find_funct_zero; exact Hfb | simpl; rewrite Hty; reflexivity].
      econstructor; [constructor; exact Hti | reflexivity |].
      econstructor; [constructor; exact Hacc | apply sem_cast_word; [reflexivity | exact Hw] |].
      constructor. }
    apply star_refl.
    all: reflexivity.
  Qed.

  (* From the return of the body, through [empty_check] on a nonempty result, to the printing
     loop *)
  Lemma input_return_star le w m bp :
    Genv.find_symbol ge isPtrId = Some bp ->
    Genv.find_funct_ptr ge bp = Some (External is_ptr_ef is_ptr_params tbool cc_default) ->
    is_word w ->
    external_call is_ptr_ef ge [w] m E0 Vtrue m ->
    Star L (Returnstate w (input_kont le) m) E0
         (loop_state_in main_input_fn (PTree.set hBoxedId Vtrue (PTree.set hStrId w le)) m).
  Proof.
    intros Hbp Hfp Hw Hcall.
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    eapply star_step. { apply step_seq. }
    eapply star_step.
    { eapply step_call; [reflexivity | apply eval_fun_var; exact Hbp | |
                         apply find_funct_zero; exact Hfp | reflexivity].
      econstructor; [constructor; apply PTree.gss | apply sem_cast_word; [reflexivity | exact Hw] |].
      constructor. }
    eapply star_step. { apply step_external_function. exact Hcall. }
    eapply star_step. { apply step_returnstate. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step.
    { apply step_ifthenelse with (v1 := Vtrue) (b := true); [constructor; apply PTree.gss | reflexivity]. }
    eapply star_step. { apply step_skip_seq. }
    eapply star_step. { apply step_seq. }
    apply star_refl.
    all: reflexivity.
  Qed.

End MainInput.

(* Reads [s] and prints the result on [String.rev EmptyString s], unless out of memory. *)
Theorem harness_input_behaves
        {fuel : Type} {Hf : @fuel_resource fuel} {trace : Type} {Ht : @trace_resource trace} :
  forall body_name nparam prims e cenv unboxed nenv names header prog p gc_inv tE tS tb x s out
         (c : fuel) (t : trace),
    (0 < nparam)%nat ->
    unique_bindings e ->
    (forall y, bound_var e y -> (100 <= y)%positive) ->
    Ensembles.Included _ (occurs_free e) (Ensembles.Singleton _ x) ->
    closed_fundefs (functions e) ->
    (100 <= x)%positive ->
    ~ bound_var e x ->
    compile body_name bodyId [x] nparam prims e cenv unboxed nenv = Ret (names, header, prog) ->
    make_harness_input_program (prog_defs prog) = Ret p ->
    runtime_input_spec cenv unboxed (globalenv p) gc_inv ->
    ctor_rep_of cenv tE = Ret (Constant 0) ->
    ctor_rep_of cenv tS = Ret (Block 0 2) ->
    (forall n, (n < 256)%nat -> ctor_rep_of cenv (tb n) = Ret (Constant (Z.of_nat n))) ->
    bstep_fuel cenv (M.set x (str_val tE tS tb (String.rev String.EmptyString s)) (M.empty val))
               e c (Res (str_val tE tS tb out)) t ->
    out <> String.EmptyString ->
    forall beh, program_behaves (semantics2 p) beh ->
      reads (in_ints (string_bytes s)) beh ->
      (exists rs, length rs = length (string_bytes out) /\
                  beh = Terminates (in_trace (string_bytes s) ++ putchar_trace (string_bytes out) rs)
                                   Int.zero) \/
      oom_after (in_ints (string_bytes s)) beh.
Proof.
  intros body_name nparam prims e cenv unboxed nenv names header prog p gc_inv tE tS tb x s out c t
         Hnp Hub Hid Hfree Hclf Hx Hxb Hcomp Hmk Hspec HtE HtS Htb Hstep Hne beh Hbeh Hreads.
  pose proof (semantics2_determinate p) as DET.
  pose proof (rs_base _ _ _ _ Hspec) as Hbase.
  destruct harness_input_defs_ok as [Hnre Hext].
  pose proof Hmk as Hmk'. unfold make_harness_input_program in Hmk'.
  destruct (compile_extra_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcomp Hmk' Hid Hub (bodyId_ok e Hid) Hnre Hext)
    as (Hpd & Hnr & Hrt & Hhas & Hnovar).
  pose proof (make_program_main _ _ _ _ Hmk') as Hmain.
  assert (Hhas' : has_functions (globalenv p) (prog_defs prog)).
  { intros id fn Hin. apply Hhas. apply in_or_app. now left. }
  assert (Hnr' : list_norepet (map fst (prog_defs p))) by (rewrite Hpd; exact Hnr).
  assert (Hharness : forall id fd, In (id, Gfun fd) harness_input_defs ->
                     exists b, Genv.find_symbol (globalenv p) id = Some b /\
                               Genv.find_funct_ptr (globalenv p) b = Some fd).
  { intros id fd Hin. apply program_function; [exact Hnr' |].
    rewrite Hpd. apply in_or_app. now right. }
  destruct (Hharness mainId (Internal main_input_fn)) as (bm & Hbm & Hfm).
  { unfold harness_input_defs. apply in_or_app. right. simpl. tauto. }
  destruct (Hharness makeTinfoId (External make_tinfo_ef make_tinfo_params (tptr tinfoT) cc_default))
    as (bt & Hbt & Hft).
  { unfold harness_input_defs. apply in_or_app. right. simpl. tauto. }
  assert (Hput : exists b, Genv.find_symbol (globalenv p) putcharId = Some b /\
                           Genv.find_funct_ptr (globalenv p) b
                           = Some (External putchar_ef putchar_params tint cc_default)).
  { apply Hharness. unfold harness_input_defs. apply in_or_app. right. simpl. tauto. }
  assert (Hget : exists b, Genv.find_symbol (globalenv p) getcharId = Some b /\
                           Genv.find_funct_ptr (globalenv p) b
                           = Some (External getchar_ef getchar_params tint cc_default)).
  { apply Hharness. unfold harness_input_defs. apply in_or_app. right. simpl. tauto. }
  destruct (compile_import_correct_fo (fuel := fuel) (trace := trace) body_name bodyId nparam prims
              e cenv unboxed nenv names header prog (globalenv p) gc_inv (gc_oom (globalenv p)) x
              Hcomp Hrt Hhas' Hnp Hid Hub Hfree Hclf Hx Hxb (rs_gc _ _ _ _ Hbase) (rs_isptr _ _ _ _ Hbase))
    as (bb & fn & Hbb & Hfb & Hty & Hcorr).
  (* the initial state *)
  destruct (Genv.init_mem_exists p) as [m0 Hm0].
  { intros id v Hin. exfalso. change (In (id, Gvar v) (prog_defs p)) in Hin.
    rewrite Hpd in Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - exact (Hnovar _ _ Hin).
    - unfold harness_input_defs in Hin. simpl in Hin.
      repeat (destruct Hin as [Hin | Hin]; [discriminate Hin |]). destruct Hin. }
  assert (Hinit : initial_state p (Callstate (Internal main_input_fn) [] Kstop m0)).
  { econstructor; [exact Hm0 | rewrite Hmain; exact Hbm | exact Hfm | reflexivity]. }
  assert (Hbeh0 : state_behaves (semantics2 p) (Callstate (Internal main_input_fn) [] Kstop m0) beh).
  { inversion Hbeh as [s0 beh0 Hs0 Hb0 | Hnone]; subst.
    - rewrite <- (sd_initial_determ DET _ _ Hs0 Hinit). exact Hb0.
    - exfalso. exact (Hnone _ Hinit). }
  (* the reader *)
  destruct (rs_init _ _ _ _ Hbase m0) as (tib & tofs & h & m1 & Hti & Htinfo).
  pose proof (input_start_star p m0 tib tofs m1 bt Hbt Hft Hti) as Hstart.
  assert (Hinv : rinv p cenv unboxed gc_inv tE tS tb tib tofs String.EmptyString
                      (input_le1 (Vptr tib (Ptrofs.repr tofs))) h m1).
  { exists (Vlong (Int64.repr 1)). split; [reflexivity |]. split; [reflexivity |].
    split; [| exact Htinfo].
    change (Vlong (Int64.repr 1)) with (Vlong (Int64.repr (constant_value 0))).
    apply Repr_constant. exact HtE. }
  destruct (reader_behaves p cenv unboxed gc_inv Hspec Hrt Hget tE tS tb HtS Htb main_input_fn
              (Kseq input_rest Kstop) tib tofs s String.EmptyString _ h m1 beh Hinv)
    as [Hoom | (le' & h' & m' & beh' & Hinv' & -> & Hbeh')].
  { eapply (star_E0_behaves (semantics2 p) DET); [exact Hstart | exact Hbeh0]. }
  { exact Hreads. }
  { right. exact Hoom. }
  (* the body *)
  destruct Hinv' as (w & Htw & Haw & Hrw & Htok).
  pose proof (input_call_star p le' m' tib tofs w bb fn Htw Haw (repr_val_word _ _ _ _ _ _ _ _ Hrw)
                              Hbb Hfb Hty) as Hcall.
  set (kb := input_kont le') in *.
  destruct (Hcorr _ _ c t Hstep 0%nat w tib tofs h' [] m' Htok Hrw) as [Habort | Hret].
  - (* the collector runs out of memory *)
    right.
    destruct (Habort kb I) as (s' & Hstar & Hoom).
    assert (Hbeh'' : state_behaves (semantics2 p) s' beh').
    { eapply (star_E0_behaves (semantics2 p) DET); [| exact Hbeh'].
      eapply star_trans; [exact Hcall | exact Hstar | reflexivity]. }
    destruct Hoom as (ef & tys & ty & cc & args & k & m & -> & Hex & Hall).
    destruct (prefix_behaves_gen (semantics2 p) DET (Callstate (External ef tys ty cc) args k m) beh'
                                 (fun t => exists ev, t = [ev] /\ oom_event ev))
      as (t' & (ev & -> & Hev) & [beh2 ->]).
    + destruct Hex as (t' & v' & m'' & Hxc).
      exists t', (Returnstate v' k m''). apply step_external_function. exact Hxc.
    + intros t' s'' Hst. inversion Hst; subst. eauto.
    + exact Hbeh''.
    + exists (in_ints (string_bytes s)), [], ev. rewrite app_nil_r.
      split; [reflexivity |]. split; [exact Hev |].
      exists beh2. rewrite <- behavior_app_assoc. reflexivity.
  - (* the body returns the string *)
    left.
    destruct Hret as (w' & h'' & m'' & Hsteps & Hpost).
    destruct (Hsteps kb I) as (j & _ & HN).
    destruct Hrt as [_ _ Hisptr]. destruct Hisptr as (bp & Hbp & Hfp).
    assert (Htrue : external_call is_ptr_ef (globalenv p) [w'] m'' E0 Vtrue m'').
    { destruct out as [|b out']; [contradiction |].
      eapply str_cons_isptr; [exact Hbase | exact HtS | exact (proj1 Hpost)]. }
    assert (Hbeh2 : state_behaves (semantics2 p)
                      (loop_state_in main_input_fn
                         (PTree.set hBoxedId Vtrue (PTree.set hStrId w' le')) m'') beh').
    { eapply (star_E0_behaves (semantics2 p) DET); [| exact Hbeh'].
      eapply star_trans; [exact Hcall | | reflexivity].
      eapply star_trans; [eapply starN_star; exact HN | | reflexivity].
      eapply input_return_star; [exact Hbp | exact Hfp | | exact Htrue].
      exact (repr_val_word _ _ _ _ _ _ _ _ (proj1 Hpost)). }
    destruct (walker_behaves p cenv unboxed gc_inv Hbase) with (mf := main_input_fn)
      (s := out) (beh := beh') (le := PTree.set hBoxedId Vtrue (PTree.set hStrId w' le'))
      (m := m'') (w := w')
      (F := fun_rel cenv unboxed (globalenv p) nparam (fuel_ratio e) gc_inv (gc_oom (globalenv p)) 0%nat)
      (h := h'') (tE := tE) (tS := tS) (tb := tb)
      as (rs & Hlen & ->); auto.
    + exists bp. split; [exact Hbp | exact Hfp].
    + rewrite PTree.gso by discriminate. apply PTree.gss.
    + exact (proj1 Hpost).
    + exists rs. split; [exact Hlen | reflexivity].
Qed.
