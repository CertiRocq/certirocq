(* The C function of a program with one import [x], a C parameter: the analogue of
   [compile_correct] for [compile ... [x] nparam ...] with [0 < nparam]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Sets.Ensembles micromega.Lia.
From compcert Require Import lib.Coqlib lib.Maps lib.Integers common.AST common.Values
     common.Errors common.Memory common.Events common.Globalenvs common.Smallstep
     cfrontend.Ctypes cfrontend.Cop cfrontend.Clight Clightdefs.
From ExtLib Require Import Structures.Monads.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM Pipeline_utils.
From CertiRocq.LambdaANF Require Import Ensembles_util List_util map_util set_util term term_util
     identifiers algebra eval.
From CertiRocq.Codegen Require Import LambdaANF_to_C LambdaANF_to_C_static LambdaANF_to_C_rel
     LambdaANF_to_C_memory LambdaANF_to_C_clight LambdaANF_to_C_correct.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma fun_ty_one nparam :
  (0 < nparam)%nat -> fun_ty nparam 1 = Tfunction [tptr tinfoT; tvalue] tvalue cc_default.
Proof. intros H. unfold fun_ty. destruct nparam; [lia |]. reflexivity. Qed.

(* [body_id] called with [w] for the import [x] behaves as [e] with [x] bound to [v]. *)
Theorem compile_import_correct
        {fuel : Type} {Hf : @fuel_resource fuel} {trace : Type} {Ht : @trace_resource trace} :
  forall body_name body_id nparam prims e cenv unboxed nenv names header prog ge gc_inv aborted x,
    compile body_name body_id [x] nparam prims e cenv unboxed nenv = Ret (names, header, prog) ->
    runtime_ok ge ->
    has_functions ge (prog_defs prog) ->
    (* [x] is a C argument *)
    (0 < nparam)%nat ->
    (* the source program, which uses [x] in its main expression only *)
    (forall y, bound_var e y -> (100 <= y)%positive) ->
    unique_bindings e ->
    occurs_free e \subset [set x] ->
    closed_fundefs (functions e) ->
    (100 <= x)%positive ->
    ~ bound_var e x ->
    (* the runtime *)
    collector_ok cenv unboxed ge gc_inv aborted ->
    is_ptr_spec ge ->
    exists b fn,
      Genv.find_symbol ge body_id = Some b /\
      Genv.find_funct_ptr ge b = Some (Internal fn) /\
      type_of_function fn = Tfunction [tptr tinfoT; tvalue] tvalue cc_default /\
      forall v r (c : fuel) (t : trace),
        bstep_fuel cenv (M.set x v (M.empty val)) e c r t ->
        forall k w tb tofs h fs m,
          tinfo_ok cenv unboxed ge gc_inv h fs m tb tofs ->
          val_rel cenv unboxed ge nparam (fuel_ratio e) gc_inv aborted (k + to_nat c) h m v w ->
          call_outcome cenv unboxed ge gc_inv aborted r (to_nat c / fuel_ratio e) (fun _ _ => False)
                       (fun v' h' m' w' =>
                          val_rel cenv unboxed ge nparam (fuel_ratio e) gc_inv aborted k h' m' v' w')
                       0 tb tofs fs h m
                       (Internal fn) [Vptr tb (Ptrofs.repr tofs); w].
Proof.
  intros body_name body_id nparam prims e cenv unboxed nenv names header prog ge gc_inv aborted x
         Hcomp Hrt Hhas Hnparam Hids Hub Hfree Hfuns Hx Hxb Hgc Hisptr.
  destruct (compile_program_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Hcomp Hrt Hhas)
    as (tmp & Htmp & Hxtmp & Hprog).
  assert (Hxt : (x < tmp)%positive) by (apply Hxtmp; now left).
  destruct (prog_body _ _ _ _ _ _ _ _ _ _ Hprog) as (b & fn & Hb & Hfn & _).
  assert (Hcall : forall v,
    exists b' fn',
      Genv.find_symbol ge body_id = Some b' /\
      Genv.find_funct_ptr ge b' = Some (Internal fn') /\
      type_of_function fn' = fun_ty nparam (length [x]) /\
      forall r (c : fuel) (t : trace),
        bstep_fuel cenv (M.set x v (M.empty val)) e c r t ->
        forall k ws tb tofs h fs m,
          tinfo_ok cenv unboxed ge gc_inv h fs m tb tofs ->
          Forall2 (val_rel cenv unboxed ge nparam (fuel_ratio e) gc_inv aborted (k + to_nat c) h m)
                  [v] ws ->
          args_in_tinfo nparam m tb tofs ws ->
          call_outcome cenv unboxed ge gc_inv aborted r (to_nat c / fuel_ratio e) (fun _ _ => False)
                       (fun v h' m' w =>
                          val_rel cenv unboxed ge nparam (fuel_ratio e) gc_inv aborted k h' m' v w)
                       0 tb tofs fs h m
                       (Internal fn') (Vptr tb (Ptrofs.repr tofs) :: firstn nparam ws)).
  { intros v.
    apply (unit_correct nparam prims e cenv unboxed tmp ge gc_inv aborted body_id [x] (fuel_ratio e)
                        (M.set x v (M.empty val)) [v] Hprog Htmp (Nat.le_refl _) Hids Hub);
      auto.
    - intros y Hy. apply Hfree in Hy. inv Hy. now left.
    - constructor; [intros [] | constructor].
    - intros y [<- | []]. split; [split; [exact Hx | exact Hxt] | exact Hxb].
    - cbn [get_list]. rewrite M.gss. reflexivity. }
  destruct (Hcall (Vconstr 1%positive [])) as (b0 & fn0 & Hb0 & Hfn0 & Hty & _).
  assert (b0 = b) by congruence. subst b0. assert (fn0 = fn) by congruence. subst fn0.
  exists b, fn. split; [exact Hb |]. split; [exact Hfn |].
  split; [rewrite Hty; apply fun_ty_one; exact Hnparam |].
  intros v r c t Hstep k w tb tofs h fs m Hti Hv.
  destruct (Hcall v) as (b' & fn' & Hb' & Hfn' & _ & Hc).
  assert (b' = b) by congruence. subst b'. assert (fn' = fn) by congruence. subst fn'.
  specialize (Hc r c t Hstep k [w] tb tofs h fs m Hti).
  replace (firstn nparam [w]) with [w] in Hc
    by (destruct nparam; [lia |]; simpl; now rewrite firstn_nil).
  apply Hc.
  - constructor; [exact Hv | constructor].
  - intros i w' Hi Hw. destruct i; [lia |]. destruct i; discriminate.
Qed.

(* For a value without functions, laid out with [F] empty, the step index does not matter *)
Corollary compile_import_correct_fo
          {fuel : Type} {Hf : @fuel_resource fuel} {trace : Type} {Ht : @trace_resource trace} :
  forall body_name body_id nparam prims e cenv unboxed nenv names header prog ge gc_inv aborted x,
    compile body_name body_id [x] nparam prims e cenv unboxed nenv = Ret (names, header, prog) ->
    runtime_ok ge ->
    has_functions ge (prog_defs prog) ->
    (0 < nparam)%nat ->
    (forall y, bound_var e y -> (100 <= y)%positive) ->
    unique_bindings e ->
    occurs_free e \subset [set x] ->
    closed_fundefs (functions e) ->
    (100 <= x)%positive ->
    ~ bound_var e x ->
    collector_ok cenv unboxed ge gc_inv aborted ->
    is_ptr_spec ge ->
    exists b fn,
      Genv.find_symbol ge body_id = Some b /\
      Genv.find_funct_ptr ge b = Some (Internal fn) /\
      type_of_function fn = Tfunction [tptr tinfoT; tvalue] tvalue cc_default /\
      forall v r (c : fuel) (t : trace),
        bstep_fuel cenv (M.set x v (M.empty val)) e c r t ->
        forall k w tb tofs h fs m,
          tinfo_ok cenv unboxed ge gc_inv h fs m tb tofs ->
          repr_val cenv unboxed ge (fun _ _ => False) h m v w ->
          call_outcome cenv unboxed ge gc_inv aborted r (to_nat c / fuel_ratio e) (fun _ _ => False)
                       (fun v' h' m' w' =>
                          val_rel cenv unboxed ge nparam (fuel_ratio e) gc_inv aborted k h' m' v' w')
                       0 tb tofs fs h m
                       (Internal fn) [Vptr tb (Ptrofs.repr tofs); w].
Proof.
  intros body_name body_id nparam prims e cenv unboxed nenv names header prog ge gc_inv aborted x
         Hcomp Hrt Hhas Hnparam Hids Hub Hfree Hfuns Hx Hxb Hgc Hisptr.
  destruct (compile_import_correct body_name body_id nparam prims e cenv unboxed nenv names header prog
                                   ge gc_inv aborted x Hcomp Hrt Hhas Hnparam Hids Hub Hfree
                                   Hfuns Hx Hxb Hgc Hisptr)
    as (b & fn & Hb & Hfn & Hty & Hc).
  exists b, fn. split; [exact Hb |]. split; [exact Hfn |]. split; [exact Hty |].
  intros v r c t Hstep k w tb tofs h fs m Hti Hv.
  apply (Hc v r c t Hstep k w tb tofs h fs m Hti).
  unfold val_rel. eapply repr_val_mono; [| apply heap_le_refl | exact Hv]. intros _ _ [].
Qed.

Lemma translate_fundefs_gfun' nparam prims cenv unboxed fenv tmp fds :
  forall funs, translate_fundefs nparam prims cenv unboxed fenv tmp fds = Ret funs ->
  forall id g, In (id, g) funs -> exists f, g = Gfun f.
Proof.
  induction fds as [f t ps e fds IH |]; simpl; intros funs Htr id g Hin.
  - bind_inv Htr. bind_inv Htr. injection Htr as <-.
    destruct Hin as [Hin | Hin]; [inversion Hin; eauto | eapply IH; eauto].
  - injection Htr as <-. destruct Hin.
Qed.

(* The program of [compile] plus definitions [extra] (ids below 100, disjoint from the runtime). *)
Lemma compile_extra_ok body_name body_id imports nparam prims e cenv unboxed nenv names header prog
      extra p :
  compile body_name body_id imports nparam prims e cenv unboxed nenv = Ret (names, header, prog) ->
  make_program body_id composites (prog_defs prog ++ extra) = Ret p ->
  (forall y, bound_var e y -> (100 <= y)%positive) ->
  unique_bindings e ->
  body_id_ok e body_id ->
  list_norepet (map fst extra) ->
  (forall id, In id (map fst extra) ->
              (id < 100)%positive /\ id <> gcRootsId /\ id <> isPtrId /\ id <> body_id) ->
  prog_defs p = prog_defs prog ++ extra /\
  list_norepet (map fst (prog_defs prog ++ extra)) /\
  runtime_ok (globalenv p) /\
  has_functions (globalenv p) (prog_defs prog ++ extra) /\
  (forall id v, ~ In (id, Gvar v) (prog_defs prog)).
Proof.
  intros Hcomp Hmk Hids Hub Hbid Hnre Hextra.
  unfold compile in Hcomp. rewrite ptr64 in Hcomp.
  destruct (ctor_arities_ok cenv); [| discriminate]. cbv beta iota zeta in Hcomp.
  bind_inv_as Hcomp chk Hchk. bind_inv_as Hcomp defs Hdefs. bind_inv_as Hcomp prog' Hprog'. bind_inv_as Hcomp header' Hheader.
  apply Ret_inj in Hcomp. assert (Hprog_eq : prog' = prog) by congruence. subst prog'.
  destruct (make_program_inv _ _ _ _ Hprog') as [Hdefs_eq _]. rewrite Hdefs_eq.
  destruct (make_program_inv _ _ _ _ Hmk) as [Hpd _]. rewrite Hdefs_eq in Hpd.
  destruct (translate_program_names _ _ _ _ _ _ _ _ _ Hdefs Hub Hids Hbid) as [Hnr Hincl].
  unfold translate_program in Hdefs.
  replace (match e with Efun fds main => (fds, main) | _ => (Fnil, e) end)
    with (functions e, main_exp e) in Hdefs by (destruct e; reflexivity).
  bind_inv_as Hdefs funs Hfuns. bind_inv_as Hdefs body Hbody. injection Hdefs as Hdefs.
  assert (Hnr' : list_norepet (map fst (defs ++ extra))).
  { rewrite map_app. apply list_norepet_app. split; [exact Hnr |]. split; [exact Hnre |].
    intros a c Ha Hc ->. destruct (Hextra c Hc) as (Hlt & Hgc & Hptr & Hbd).
    rewrite <- Hdefs in Ha. cbn [map fst app runtime_defs] in Ha.
    destruct Ha as [<- | [<- | Ha]]; [congruence | congruence |].
    rewrite map_app in Ha. apply in_app_or in Ha. destruct Ha as [Ha | [Ha | []]].
    - erewrite translate_fundefs_names in Ha by exact Hfuns.
      apply all_fun_name_bound, functions_bound, Hids in Ha. lia.
    - cbn in Ha. congruence. }
  destruct (make_program_ok _ _ _ Hmk) as [Hrt Hhas].
  { rewrite Hdefs_eq. exact Hnr'. }
  { intros d Hd. apply in_or_app. left. rewrite Hdefs_eq. auto. }
  rewrite Hdefs_eq in Hhas.
  split; [exact Hpd |]. split; [exact Hnr' |]. split; [exact Hrt |]. split; [exact Hhas |].
  intros id v Hin. rewrite <- Hdefs in Hin.
  destruct Hin as [Hin | [Hin | Hin]]; [discriminate | discriminate |].
  apply in_app_or in Hin. destruct Hin as [Hin | [Hin | []]]; [| discriminate].
  destruct (translate_fundefs_gfun' _ _ _ _ _ _ _ _ Hfuns _ _ Hin). discriminate.
Qed.
