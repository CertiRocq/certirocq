(* Correctness of [specialize] *)

From Stdlib Require Import Lists.List NArith.BinNat PArith.BinPos micromega.Lia
     Sets.Ensembles Relations.Relations Arith.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.Ensembles_util
        LambdaANF.List_util LambdaANF.tactics LambdaANF.map_util LambdaANF.set_util
        LambdaANF.functions LambdaANF.term_util LambdaANF.algebra
        LambdaANF.logical_relations LambdaANF.alpha_conv LambdaANF.rename LambdaANF.bounds
        LambdaANF.case_inline_correct.
Require Import Common.compM.
Require ExtLib.Structures.Monad.
Require Import LambdaANF.state LambdaANF.freshen LambdaANF.case_inline LambdaANF.apply_n LambdaANF.specialize.
Require Import MetaRocq.Utils.bytestring.

Import ListNotations.

Close Scope Z_scope.
Local Open Scope alg_scope.

Transparent ExtLib.Structures.Monad.bind ExtLib.Structures.Monad.ret.


(** * A pure model of [freshen_term] *)

Fixpoint fresh_seq (n : positive) (len : nat) : list var :=
  match len with
  | O => []
  | S l => n :: fresh_seq (n + 1)%positive l
  end.

Fixpoint padd (n : positive) (len : nat) : positive :=
  match len with
  | O => n
  | S l => padd (n + 1)%positive l
  end.

Fixpoint fr (e : exp) (σ : M.t var) (n : positive) {struct e} : exp * positive :=
  match e with
  | Econstr x t ys e =>
    let (e', n') := fr e (M.set x n σ) (n + 1)%positive in
    (Econstr n t (apply_r_list σ ys) e', n')
  | Ecase v cl =>
    let (cl', n') :=
        (fix go (cl : list (ctor_tag * exp)) (n : positive) : list (ctor_tag * exp) * positive :=
           match cl with
           | [] => ([], n)
           | (t, e) :: cl =>
             let (e', n1) := fr e σ n in
             let (cl', n2) := go cl n1 in
             ((t, e') :: cl', n2)
           end) cl n in
    (Ecase (apply_r σ v) cl', n')
  | Eproj x t m y e =>
    let (e', n') := fr e (M.set x n σ) (n + 1)%positive in
    (Eproj n t m (apply_r σ y) e', n')
  | Eletapp x f ft ys e =>
    let (e', n') := fr e (M.set x n σ) (n + 1)%positive in
    (Eletapp n (apply_r σ f) ft (apply_r_list σ ys) e', n')
  | Efun fds e =>
    let names := all_fun_name fds in
    let names' := fresh_seq n (length names) in
    match set_lists names names' σ with
    | Some σ' =>
      let (fds', n1) := fr_fds fds σ' (padd n (length names)) in
      let (e', n2) := fr e σ' n1 in
      (Efun fds' e', n2)
    | None => (Efun Fnil e, padd n (length names))
    end
  | Eapp f t ys => (Eapp (apply_r σ f) t (apply_r_list σ ys), n)
  | Eprim_val x p e =>
    let (e', n') := fr e (M.set x n σ) (n + 1)%positive in
    (Eprim_val n p e', n')
  | Eprim x p ys e =>
    let (e', n') := fr e (M.set x n σ) (n + 1)%positive in
    (Eprim n p (apply_r_list σ ys) e', n')
  | Ehalt x => (Ehalt (apply_r σ x), n)
  end
with fr_fds (fds : fundefs) (σ : M.t var) (n : positive) {struct fds} : fundefs * positive :=
  match fds with
  | Fcons f t xs e fds =>
    let xs' := fresh_seq n (length xs) in
    match set_lists xs xs' σ with
    | Some σ' =>
      let (e', n1) := fr e σ' (padd n (length xs)) in
      let (fds', n2) := fr_fds fds σ n1 in
      (Fcons (apply_r σ f) t xs' e' fds', n2)
    | None => (Fnil, padd n (length xs))
    end
  | Fnil => (Fnil, n)
  end.

Lemma runState_bind {S A B} (m : @compM' S A) (f : A -> @compM' S B) r w x w' :
  runState m r w = (Ret x, w') -> runState (ExtLib.Structures.Monad.bind m f) r w = runState (f x) r w'.
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

Lemma runState_ret {S A} (x : A) r w :
  runState (@ExtLib.Structures.Monad.ret (@compM' S) _ _ x) r w = (Ret x, w).
Proof. reflexivity. Qed.

Lemma fr_Econstr x t ys e σ n :
  fr (Econstr x t ys e) σ n =
  let (e', n') := fr e (@M.set var x n σ) (n + 1)%positive in (Econstr n t (apply_r_list σ ys) e', n').
Proof. reflexivity. Qed.

Lemma fr_Eproj x t m y e σ n :
  fr (Eproj x t m y e) σ n =
  let (e', n') := fr e (@M.set var x n σ) (n + 1)%positive in (Eproj n t m (apply_r σ y) e', n').
Proof. reflexivity. Qed.

Lemma fr_Eletapp x f ft ys e σ n :
  fr (Eletapp x f ft ys e) σ n =
  let (e', n') := fr e (@M.set var x n σ) (n + 1)%positive in
  (Eletapp n (apply_r σ f) ft (apply_r_list σ ys) e', n').
Proof. reflexivity. Qed.

Lemma fr_Eprim_val x p e σ n :
  fr (Eprim_val x p e) σ n =
  let (e', n') := fr e (@M.set var x n σ) (n + 1)%positive in (Eprim_val n p e', n').
Proof. reflexivity. Qed.

Lemma fr_Eprim x p ys e σ n :
  fr (Eprim x p ys e) σ n =
  let (e', n') := fr e (@M.set var x n σ) (n + 1)%positive in (Eprim n p (apply_r_list σ ys) e', n').
Proof. reflexivity. Qed.

Lemma fr_Efun fds e σ n :
  fr (Efun fds e) σ n =
  match set_lists (all_fun_name fds) (fresh_seq n (length (all_fun_name fds))) σ with
  | Some σ' =>
    let (fds', n1) := fr_fds fds σ' (padd n (length (all_fun_name fds))) in
    let (e', n2) := fr e σ' n1 in
    (Efun fds' e', n2)
  | None => (Efun Fnil e, padd n (length (all_fun_name fds)))
  end.
Proof. reflexivity. Qed.

Lemma fr_Eapp f t ys σ n : fr (Eapp f t ys) σ n = (Eapp (apply_r σ f) t (apply_r_list σ ys), n).
Proof. reflexivity. Qed.

Lemma fr_Ehalt x σ n : fr (Ehalt x) σ n = (Ehalt (apply_r σ x), n).
Proof. reflexivity. Qed.

Lemma fr_fds_Fcons f t xs e fds σ n :
  fr_fds (Fcons f t xs e fds) σ n =
  match set_lists xs (fresh_seq n (length xs)) σ with
  | Some σ' =>
    let (e', n1) := fr e σ' (padd n (length xs)) in
    let (fds', n2) := fr_fds fds σ n1 in
    (Fcons (apply_r σ f) t (fresh_seq n (length xs)) e' fds', n2)
  | None => (Fnil, padd n (length xs))
  end.
Proof. reflexivity. Qed.

Lemma fr_fds_Fnil σ n : fr_fds Fnil σ n = (Fnil, n).
Proof. reflexivity. Qed.

Lemma get_name_run x suff (cd : comp_data) :
  exists cd', runState (get_name x suff) tt (cd, tt) = (Ret (next_var cd), (cd', tt)) /\
         next_var cd' = (next_var cd + 1)%positive.
Proof. destruct cd. eexists. split; reflexivity. Qed.

Lemma get_names_lst_run xs suff (cd : comp_data) :
  exists cd', runState (get_names_lst xs suff) tt (cd, tt) =
         (Ret (fresh_seq (next_var cd) (length xs)), (cd', tt)) /\
         next_var cd' = padd (next_var cd) (length xs).
Proof.
  revert cd. induction xs as [| x xs IH]; intros cd.
  - exists cd. split; reflexivity.
  - destruct (get_name_run x suff cd) as [cd1 [Hr1 Hn1]].
    destruct (IH cd1) as [cd2 [Hr2 Hn2]].
    exists cd2. unfold get_names_lst in *. cbn [mapM].
    erewrite runState_bind; [| exact Hr1 ]. erewrite runState_bind; [| exact Hr2 ]. rewrite runState_ret.
    rewrite Hn2, Hn1. split; reflexivity.
Qed.

Lemma runState_bind_inv {S A B} (m : @compM' S A) (f : A -> @compM' S B) r w y w'' :
  runState (ExtLib.Structures.Monad.bind m f) r w = (Ret y, w'') ->
  exists x w', runState m r w = (Ret x, w') /\ runState (f x) r w' = (Ret y, w'').
Proof.
  simpl. destruct (runState m r w) as [[s | x] w'] eqn:Hm; intros H.
  - simpl in H. discriminate.
  - exists x, w'. split; [ reflexivity | exact H ].
Qed.

Definition alpha_fr (σ : M.t positive) : list (ctor_tag * exp) -> freshM (list (ctor_tag * exp)) :=
  fix alpha_list (pats : list (ctor_tag * exp)) : freshM (list (ctor_tag * exp)) :=
    match pats with
    | nil => ExtLib.Structures.Monad.ret nil
    | pat :: pats =>
      let '(t, e) := pat in
      ExtLib.Structures.Monad.bind (freshen_term e σ)
        (fun e' => ExtLib.Structures.Monad.bind (alpha_list pats)
                    (fun pats' => ExtLib.Structures.Monad.ret ((t, e') :: pats')))
    end.

Lemma freshen_term_Ecase v cl σ :
  freshen_term (Ecase v cl) σ =
  ExtLib.Structures.Monad.bind (alpha_fr σ cl) (fun cl' => ExtLib.Structures.Monad.ret (Ecase (apply_r σ v) cl')).
Proof. reflexivity. Qed.

Definition fr_go (σ : M.t var) :=
  fix go (cl : list (ctor_tag * exp)) (n : positive) : list (ctor_tag * exp) * positive :=
    match cl with
    | [] => ([], n)
    | (t, e) :: cl =>
      let (e', n1) := fr e σ n in
      let (cl', n2) := go cl n1 in
      ((t, e') :: cl', n2)
    end.

Lemma fr_Ecase v cl σ n :
  fr (Ecase v cl) σ n = let (cl', n') := fr_go σ cl n in (Ecase (apply_r σ v) cl', n').
Proof. reflexivity. Qed.

Lemma fr_go_nil σ n : fr_go σ [] n = ([], n).
Proof. reflexivity. Qed.

Lemma fr_go_cons σ t e cl n :
  fr_go σ ((t, e) :: cl) n = let (e', n1) := fr e σ n in let (cl', n2) := fr_go σ cl n1 in ((t, e') :: cl', n2).
Proof. reflexivity. Qed.

Lemma fr_run :
  (forall e (σ : M.t var) (cd : comp_data), exists cd',
      runState (freshen_term e σ) tt (cd, tt) = (Ret (fst (fr e σ (next_var cd))), (cd', tt)) /\
      next_var cd' = snd (fr e σ (next_var cd))) /\
  (forall B (σ : M.t var) (cd : comp_data), exists cd',
      runState (freshen_fun B σ) tt (cd, tt) = (Ret (fst (fr_fds B σ (next_var cd))), (cd', tt)) /\
      next_var cd' = snd (fr_fds B σ (next_var cd))).
Proof.
  exp_defs_induction IHe IHl IHB; intros σ cd.
  - (* Econstr *)
    cbn [freshen_term]. unfold freshM.
    destruct (get_name_run v ""%bs cd) as [cd1 [Hr1 Hn1]].
    erewrite runState_bind; [| exact Hr1 ]. cbv beta zeta.
    destruct (IHe (M.set v (next_var cd) σ) cd1) as [cd2 [Hr2 Hn2]].
    erewrite runState_bind; [| exact Hr2 ]. rewrite runState_ret.
    exists cd2. rewrite ?fr_Econstr, ?fr_Eproj, ?fr_Eprim_val, ?fr_Eprim. rewrite Hn1 in Hn2 |- *.
    destruct (fr e (M.set v (next_var cd) σ) (next_var cd + 1)) as [e' n'] eqn:Hfr.
    simpl in *. split; [ reflexivity | assumption ].
  - (* Ecase [] *)
    rewrite freshen_term_Ecase. unfold freshM. erewrite runState_bind; [| reflexivity ]. rewrite runState_ret.
    exists cd. split; reflexivity.
  - (* Ecase *)
    rewrite freshen_term_Ecase. cbn [alpha_fr]. unfold freshM.
    destruct (IHe σ cd) as [cd1 [Hr1 Hn1]].
    destruct (IHl σ cd1) as [cd2 [Hr2 Hn2]].
    rewrite freshen_term_Ecase in Hr2. unfold freshM in Hr2. apply runState_bind_inv in Hr2.
    destruct Hr2 as [cl' [w' [Ha Hret]]]. rewrite runState_ret in Hret.
    injection Hret as Hcl Hw. subst w'.
    change (Ecase (apply_r σ v) cl' = fst (fr (Ecase v l) σ (next_var cd1))) in Hcl.
    rewrite fr_Ecase in Hcl.
    assert (Hin : runState (ExtLib.Structures.Monad.bind (freshen_term e σ)
                     (fun e' => ExtLib.Structures.Monad.bind (alpha_fr σ l)
                                 (fun pats' => ExtLib.Structures.Monad.ret ((c, e') :: pats')))) tt (cd, tt) =
                  (Ret ((c, fst (fr e σ (next_var cd))) :: cl'), (cd2, tt))).
    { unfold freshM. erewrite runState_bind; [| exact Hr1 ]. erewrite runState_bind; [| exact Ha ].
      rewrite runState_ret. reflexivity. }
    erewrite runState_bind; [| exact Hin ]. rewrite runState_ret.
    exists cd2. rewrite !fr_Ecase in *. rewrite fr_go_cons.
    destruct (fr e σ (next_var cd)) as [e' n1] eqn:He. simpl in Hn1. rewrite Hn1 in *.
    destruct (fr_go σ l n1) as [cl'' n2] eqn:Hl.
    simpl in Hcl. inv Hcl. simpl in *. split; [ reflexivity | assumption ].
  - (* Eproj *)
    cbn [freshen_term]. unfold freshM.
    destruct (get_name_run v ""%bs cd) as [cd1 [Hr1 Hn1]].
    erewrite runState_bind; [| exact Hr1 ]. cbv beta zeta.
    destruct (IHe (M.set v (next_var cd) σ) cd1) as [cd2 [Hr2 Hn2]].
    erewrite runState_bind; [| exact Hr2 ]. rewrite runState_ret.
    exists cd2. rewrite ?fr_Econstr, ?fr_Eproj, ?fr_Eprim_val, ?fr_Eprim. rewrite Hn1 in Hn2 |- *.
    destruct (fr e (M.set v (next_var cd) σ) (next_var cd + 1)) as [e' n'] eqn:Hfr.
    simpl in *. split; [ reflexivity | assumption ].
  - (* Eletapp *)
    cbn [freshen_term]. unfold freshM.
    destruct (get_name_run x ""%bs cd) as [cd1 [Hr1 Hn1]].
    erewrite runState_bind; [| exact Hr1 ]. cbv beta zeta.
    destruct (IHe (M.set x (next_var cd) σ) cd1) as [cd2 [Hr2 Hn2]].
    erewrite runState_bind; [| exact Hr2 ]. rewrite runState_ret.
    exists cd2. rewrite fr_Eletapp. rewrite Hn1 in Hn2 |- *.
    destruct (fr e (M.set x (next_var cd) σ) (next_var cd + 1)) as [e' n'] eqn:Hfr.
    simpl in *. split; [ reflexivity | assumption ].
  - (* Efun *)
    cbn [freshen_term]. unfold freshM.
    destruct (get_names_lst_run (all_fun_name f2) ""%bs cd) as [cd1 [Hr1 Hn1]].
    erewrite runState_bind; [| exact Hr1 ]. cbv beta zeta. rewrite fr_Efun.
    destruct (set_lists (all_fun_name f2) (fresh_seq (next_var cd) (length (all_fun_name f2))) σ)
      as [σ' |] eqn:Hset.
    + destruct (IHB σ' cd1) as [cd2 [Hr2 Hn2]].
      erewrite runState_bind; [| exact Hr2 ].
      destruct (IHe σ' cd2) as [cd3 [Hr3 Hn3]].
      erewrite runState_bind; [| exact Hr3 ]. rewrite runState_ret.
      exists cd3. rewrite Hn1 in *. rewrite Hn2 in *.
      destruct (fr_fds f2 σ' (padd (next_var cd) (length (all_fun_name f2)))) as [B' n1] eqn:HB.
      simpl in *. destruct (fr e σ' n1) as [e' n2] eqn:He. simpl in *. split; [ reflexivity | assumption ].
    + rewrite runState_ret. exists cd1. split; [ reflexivity | assumption ].
  - (* Eapp *)
    cbn [freshen_term]. unfold freshM. rewrite runState_ret. exists cd. rewrite fr_Eapp. split; reflexivity.
  - (* Eprim_val *)
    cbn [freshen_term]. unfold freshM.
    destruct (get_name_run v ""%bs cd) as [cd1 [Hr1 Hn1]].
    erewrite runState_bind; [| exact Hr1 ]. cbv beta zeta.
    destruct (IHe (M.set v (next_var cd) σ) cd1) as [cd2 [Hr2 Hn2]].
    erewrite runState_bind; [| exact Hr2 ]. rewrite runState_ret.
    exists cd2. rewrite ?fr_Econstr, ?fr_Eproj, ?fr_Eprim_val, ?fr_Eprim. rewrite Hn1 in Hn2 |- *.
    destruct (fr e (M.set v (next_var cd) σ) (next_var cd + 1)) as [e' n'] eqn:Hfr.
    simpl in *. split; [ reflexivity | assumption ].
  - (* Eprim *)
    cbn [freshen_term]. unfold freshM.
    destruct (get_name_run v ""%bs cd) as [cd1 [Hr1 Hn1]].
    erewrite runState_bind; [| exact Hr1 ]. cbv beta zeta.
    destruct (IHe (M.set v (next_var cd) σ) cd1) as [cd2 [Hr2 Hn2]].
    erewrite runState_bind; [| exact Hr2 ]. rewrite runState_ret.
    exists cd2. rewrite ?fr_Econstr, ?fr_Eproj, ?fr_Eprim_val, ?fr_Eprim. rewrite Hn1 in Hn2 |- *.
    destruct (fr e (M.set v (next_var cd) σ) (next_var cd + 1)) as [e' n'] eqn:Hfr.
    simpl in *. split; [ reflexivity | assumption ].
  - (* Ehalt *)
    cbn [freshen_term]. unfold freshM. rewrite runState_ret. exists cd. rewrite fr_Ehalt. split; reflexivity.
  - (* Fcons *)
    cbn [freshen_fun]. unfold freshM.
    destruct (get_names_lst_run l ""%bs cd) as [cd1 [Hr1 Hn1]].
    erewrite runState_bind; [| exact Hr1 ]. cbv beta zeta. rewrite fr_fds_Fcons.
    destruct (set_lists l (fresh_seq (next_var cd) (length l)) σ) as [σ' |] eqn:Hset.
    + destruct (IHe σ' cd1) as [cd2 [Hr2 Hn2]].
      erewrite runState_bind; [| exact Hr2 ].
      destruct (IHB σ cd2) as [cd3 [Hr3 Hn3]].
      erewrite runState_bind; [| exact Hr3 ]. rewrite runState_ret.
      exists cd3. rewrite Hn1 in *. rewrite Hn2 in *.
      destruct (fr e σ' (padd (next_var cd) (length l))) as [e' n1] eqn:He.
      simpl in *. destruct (fr_fds f5 σ n1) as [B' n2] eqn:HB. simpl in *. split; [ reflexivity | assumption ].
    + rewrite runState_ret. exists cd1. split; [ reflexivity | assumption ].
  - (* Fnil *)
    cbn [freshen_fun]. unfold freshM. rewrite runState_ret. exists cd. split; reflexivity.
Qed.

Lemma freshen_fr e s c :
  exists c', freshen e s c = (fst (fr e s (next_var c)), c') /\ next_var c' = snd (fr e s (next_var c)).
Proof.
  destruct (proj1 fr_run e s c) as [c1 [Hr Hn]].
  unfold freshen, run_compM. rewrite Hr. exists c1. split; [ reflexivity | assumption ].
Qed.

(** * Names made by the pure model *)

Lemma padd_Z n l : Z.pos (padd n l) = (Z.pos n + Z.of_nat l)%Z.
Proof. revert n. induction l as [| l IH]; intros n; simpl; [ lia |]. rewrite IH. lia. Qed.

Lemma fresh_seq_length n l : length (fresh_seq n l) = l.
Proof. revert n. induction l; intros n; simpl; auto. Qed.

Lemma fresh_seq_In n l z : List.In z (fresh_seq n l) <-> (n <= z)%positive /\ (z < padd n l)%positive.
Proof.
  revert n. induction l as [| l IH]; intros n; simpl.
  - split; [ intros [] | lia ].
  - rewrite IH. assert (H1 := padd_Z (n + 1) l). split.
    + intros [-> | [Hz1 Hz2]]; split; lia.
    + intros [Hz1 Hz2]. destruct (Pos.eq_dec n z) as [-> | Hneq]; [ now left | right; split; lia ].
Qed.

Lemma fresh_seq_NoDup n l : NoDup (fresh_seq n l).
Proof.
  revert n. induction l as [| l IH]; intros n; simpl; constructor; [| auto ].
  intros Hin. apply fresh_seq_In in Hin. lia.
Qed.

Lemma padd_le n l : (n <= padd n l)%positive.
Proof. assert (H := padd_Z n l). lia. Qed.

Lemma set_lists_fresh_seq (xs : list var) n (σ : M.t var) :
  exists σ', set_lists xs (fresh_seq n (length xs)) σ = Some σ'.
Proof. eapply set_lists_length3. now rewrite fresh_seq_length. Qed.

Lemma apply_r_set x y (σ : M.t var) z : apply_r (M.set x y σ) z = if Pos.eq_dec z x then y else apply_r σ z.
Proof.
  unfold apply_r. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now rewrite M.gss | now rewrite M.gso ].
Qed.

Lemma apply_r_set_lists_In (xs ys : list var) (σ σ' : M.t var) z :
  set_lists xs ys σ = Some σ' -> List.In z xs -> List.In (apply_r σ' z) ys.
Proof.
  revert ys σ'. induction xs as [| x xs IH]; intros ys σ' Hs Hin; [ destruct Hin |].
  destruct ys as [| y ys]; [ discriminate |]. simpl in Hs.
  destruct (set_lists xs ys σ) as [σ1 |] eqn:Hs1; [| discriminate ]. inv Hs.
  rewrite apply_r_set. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now left |].
  right. destruct Hin as [-> | Hin]; [ congruence | eauto ].
Qed.

Lemma apply_r_set_lists_not_In (xs ys : list var) (σ σ' : M.t var) z :
  set_lists xs ys σ = Some σ' -> ~ List.In z xs -> apply_r σ' z = apply_r σ z.
Proof.
  intros Hs Hin. unfold apply_r. erewrite <- set_lists_not_In; [ reflexivity | eassumption | eassumption ].
Qed.

Lemma fr_range :
  (forall e σ n, (n <= snd (fr e σ n))%positive /\
     forall z, bound_var (fst (fr e σ n)) z -> (n <= z)%positive /\ (z < snd (fr e σ n))%positive) /\
  (forall B σ n, (n <= snd (fr_fds B σ n))%positive /\
     forall z, bound_var_fundefs (fst (fr_fds B σ n)) z ->
          ((n <= z)%positive /\ (z < snd (fr_fds B σ n))%positive) \/
          exists f, name_in_fundefs B f /\ z = apply_r σ f).
Proof.
  Ltac bv_k Hbv := match goal with H : bound_var ?e' ?z |- _ => specialize (Hbv z H) end; lia.
  exp_defs_induction IHe IHl IHB; intros σ nn.
  - rewrite fr_Econstr. destruct (IHe (@M.set var v nn σ) (nn + 1)%positive) as [Hle Hbv].
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    split; [ lia |]. intros z Hz. inv Hz; [ split; lia | bv_k Hbv ].
  - rewrite fr_Ecase. simpl. split; [ lia |]. intros z Hz. inv Hz.
    match goal with H : List.In _ [] |- _ => destruct H end.
  - rewrite fr_Ecase, fr_go_cons.
    destruct (IHe σ nn) as [Hle1 Hbv1].
    destruct (fr e σ nn) as [e' n1] eqn:He. simpl in Hle1, Hbv1.
    assert (IHl' : (n1 <= snd (fr (Ecase v l) σ n1))%positive /\
                   forall z, bound_var (fst (fr (Ecase v l) σ n1)) z ->
                        (n1 <= z)%positive /\ (z < snd (fr (Ecase v l) σ n1))%positive)
      by exact (IHl σ n1).
    rewrite fr_Ecase in IHl'. destruct IHl' as [Hle2 Hbv2].
    destruct (fr_go σ l n1) as [cl' n2] eqn:Hl. simpl in *.
    split; [ lia |]. intros z Hz. inv Hz.
    match goal with H : List.In _ ((_, _) :: _) |- _ => destruct H as [Heq | Hin] end.
    + inv Heq. bv_k Hbv1.
    + assert (Hz : bound_var (Ecase (apply_r σ v) cl') z) by (econstructor; eassumption).
      specialize (Hbv2 z Hz). lia.
  - rewrite fr_Eproj. destruct (IHe (@M.set var v nn σ) (nn + 1)%positive) as [Hle Hbv].
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    split; [ lia |]. intros z Hz. inv Hz; [ split; lia | bv_k Hbv ].
  - rewrite fr_Eletapp. destruct (IHe (@M.set var x nn σ) (nn + 1)%positive) as [Hle Hbv].
    destruct (fr e (@M.set var x nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    split; [ lia |]. intros z Hz. inv Hz; [ split; lia | bv_k Hbv ].
  - rewrite fr_Efun. destruct (set_lists_fresh_seq (all_fun_name f2) nn σ) as [σ' Hs]. rewrite Hs.
    destruct (IHB σ' (padd nn (length (all_fun_name f2)))) as [Hle1 Hbv1].
    destruct (fr_fds f2 σ' (padd nn (length (all_fun_name f2)))) as [B' n1] eqn:HB. simpl in Hle1, Hbv1.
    destruct (IHe σ' n1) as [Hle2 Hbv2].
    destruct (fr e σ' n1) as [e' n2] eqn:He. simpl in *.
    assert (Hp := padd_le nn (length (all_fun_name f2))).
    split; [ lia |]. intros z Hz. inv Hz.
    + match goal with H : bound_var_fundefs B' z |- _ => destruct (Hbv1 z H) as [Hr | [f [Hf ->]]] end; [ lia |].
      assert (Hin : List.In (apply_r σ' f) (fresh_seq nn (length (all_fun_name f2)))).
      { eapply apply_r_set_lists_In; [ eassumption |]. now apply Same_set_all_fun_name. }
      apply fresh_seq_In in Hin. lia.
    + bv_k Hbv2.
  - rewrite fr_Eapp. simpl. split; [ lia |]. intros z Hz. inv Hz.
  - rewrite fr_Eprim_val. destruct (IHe (@M.set var v nn σ) (nn + 1)%positive) as [Hle Hbv].
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    split; [ lia |]. intros z Hz. inv Hz; [ split; lia | bv_k Hbv ].
  - rewrite fr_Eprim. destruct (IHe (@M.set var v nn σ) (nn + 1)%positive) as [Hle Hbv].
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    split; [ lia |]. intros z Hz. inv Hz; [ split; lia | bv_k Hbv ].
  - rewrite fr_Ehalt. simpl. split; [ lia |]. intros z Hz. inv Hz.
  - rewrite fr_fds_Fcons. destruct (set_lists_fresh_seq l nn σ) as [σ' Hs]. rewrite Hs.
    destruct (IHe σ' (padd nn (length l))) as [Hle1 Hbv1].
    destruct (fr e σ' (padd nn (length l))) as [e' n1] eqn:He. simpl in Hle1, Hbv1.
    destruct (IHB σ n1) as [Hle2 Hbv2].
    destruct (fr_fds f5 σ n1) as [B' n2] eqn:HB. simpl in *.
    assert (Hp := padd_le nn (length l)).
    split; [ lia |]. intros z Hz. inv Hz.
    + match goal with H : Ensembles.In _ (_ :|: _) z |- _ => destruct H as [z Hz | z Hz] end.
      * inv Hz. right. exists v. split; [ now left | reflexivity ].
      * apply fresh_seq_In in Hz. left. lia.
    + match goal with H : bound_var_fundefs B' z |- _ => destruct (Hbv2 z H) as [Hr | [f [Hf ->]]] end;
        [ left; lia |]. right. exists f. split; [ now right | reflexivity ].
    + match goal with H : bound_var e' z |- _ => specialize (Hbv1 z H) end. left. lia.
  - simpl. split; [ lia |]. intros z Hz. inv Hz.
Qed.

Lemma In_apply_r_list (σ : M.t var) ys z : List.In z (apply_r_list σ ys) -> exists y, List.In y ys /\ z = apply_r σ y.
Proof. unfold apply_r_list. intros Hin. apply in_map_iff in Hin. destruct Hin as [y [<- Hin]]. eauto. Qed.

Lemma fr_fds_names B σ n f :
  name_in_fundefs B f -> name_in_fundefs (fst (fr_fds B σ n)) (apply_r σ f).
Proof.
  revert n. induction B as [g t xs e B IH |]; intros n Hf; [| simpl in Hf; inv Hf ].
  rewrite fr_fds_Fcons. destruct (set_lists_fresh_seq xs n σ) as [σ' Hs]. rewrite Hs.
  destruct (fr e σ' (padd n (length xs))) as [e' n1] eqn:He.
  specialize (IH n1). destruct (fr_fds B σ n1) as [B' n2] eqn:HB. simpl in *.
  destruct Hf as [z Hf | z Hf]; [ inv Hf; now left | right; now apply IH ].
Qed.

Lemma fr_fv :
  (forall e σ n z, occurs_free (fst (fr e σ n)) z -> exists y, occurs_free e y /\ z = apply_r σ y) /\
  (forall B σ n z, occurs_free_fundefs (fst (fr_fds B σ n)) z ->
     exists y, occurs_free_fundefs B y /\ z = apply_r σ y).
Proof.
  Ltac lst_k := match goal with H : List.In ?z (apply_r_list _ _) |- _ =>
                  destruct (In_apply_r_list _ _ _ H) as [y [Hy ->]] end.
  exp_defs_induction IHe IHl IHB; intros σ nn z Hz.
  - rewrite fr_Econstr in Hz.
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in Hz.
    inv Hz.
    + lst_k. exists y. split; [ now constructor | reflexivity ].
    + assert (Hz : occurs_free (fst (fr e (@M.set var v nn σ) (nn + 1)%positive)) z) by (rewrite He; assumption).
      destruct (IHe _ _ _ Hz) as [y [Hy ->]]. rewrite apply_r_set in *.
      destruct (Pos.eq_dec y v) as [-> | Hneq]; [ congruence |].
      exists y. split; [ constructor; [ congruence | assumption ] | reflexivity ].
  - rewrite fr_Ecase in Hz. simpl in Hz. inv Hz. exists v. split; [ constructor | reflexivity ].
  - rewrite fr_Ecase, fr_go_cons in Hz.
    destruct (fr e σ nn) as [e' n1] eqn:He.
    destruct (fr_go σ l n1) as [cl' n2] eqn:Hl. simpl in Hz.
    assert (IHl' : forall z, occurs_free (fst (fr (Ecase v l) σ n1)) z ->
                        exists y, occurs_free (Ecase v l) y /\ z = apply_r σ y)
      by exact (IHl σ n1).
    rewrite fr_Ecase, Hl in IHl'. simpl in IHl'.
    inv Hz.
    + exists v. split; [ constructor | reflexivity ].
    + assert (Hz : occurs_free (fst (fr e σ nn)) z) by (rewrite He; assumption).
      destruct (IHe _ _ _ Hz) as [y [Hy ->]]. exists y. split; [ now eapply Free_Ecase2 | reflexivity ].
    + destruct (IHl' z) as [y [Hy ->]]; [ assumption |].
      exists y. split; [ eapply Free_Ecase3; eassumption | reflexivity ].
  - rewrite fr_Eproj in Hz.
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in Hz.
    inv Hz.
    + exists v0. split; [ constructor | reflexivity ].
    + assert (Hz : occurs_free (fst (fr e (@M.set var v nn σ) (nn + 1)%positive)) z) by (rewrite He; assumption).
      destruct (IHe _ _ _ Hz) as [y [Hy ->]]. rewrite apply_r_set in *.
      destruct (Pos.eq_dec y v) as [-> | Hneq]; [ congruence |].
      exists y. split; [ constructor; [ congruence | assumption ] | reflexivity ].
  - rewrite fr_Eletapp in Hz.
    destruct (fr e (@M.set var x nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in Hz.
    inv Hz.
    + match goal with H : List.In z (_ :: _) |- _ => rename H into Hl end.
      destruct Hl as [Hl | Hl].
      * subst z. exists f. split; [ constructor; now left | reflexivity ].
      * destruct (In_apply_r_list _ _ _ Hl) as [y [Hy ->]]. exists y. split; [ constructor; now right | reflexivity ].
    + assert (Hz : occurs_free (fst (fr e (@M.set var x nn σ) (nn + 1)%positive)) z) by (rewrite He; assumption).
      destruct (IHe _ _ _ Hz) as [y [Hy ->]]. rewrite apply_r_set in *.
      destruct (Pos.eq_dec y x) as [-> | Hneq]; [ congruence |].
      exists y. split; [ eapply Free_Eletapp2; [ congruence | assumption ] | reflexivity ].
  - rewrite fr_Efun in Hz. destruct (set_lists_fresh_seq (all_fun_name f2) nn σ) as [σ' Hs]. rewrite Hs in Hz.
    assert (HB' := fun z => IHB σ' (padd nn (length (all_fun_name f2))) z).
    assert (Hnames := fun f => fr_fds_names f2 σ' (padd nn (length (all_fun_name f2))) f).
    destruct (fr_fds f2 σ' (padd nn (length (all_fun_name f2)))) as [B' n1] eqn:HB.
    assert (He' := fun z => IHe σ' n1 z).
    destruct (fr e σ' n1) as [e' n2] eqn:He. simpl in *.
    inv Hz.
    + destruct (He' z) as [y [Hy ->]]; [ assumption |].
      destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec y) as [Hn | Hn].
      * exfalso. match goal with H : ~ name_in_fundefs B' _ |- _ => apply H end. now apply Hnames.
      * rewrite (apply_r_set_lists_not_In _ _ _ _ _ Hs).
        2:{ intros Hc. apply Hn. now apply Same_set_all_fun_name. }
        exists y. split; [ now eapply Free_Efun1 | reflexivity ].
    + destruct (HB' z) as [y [Hy ->]]; [ assumption |].
      rewrite (apply_r_set_lists_not_In _ _ _ _ _ Hs).
      2:{ intros Hc. eapply fun_names_not_free_in_fundefs; [| eassumption ]. now apply Same_set_all_fun_name. }
      exists y. split; [ now eapply Free_Efun2 | reflexivity ].
  - rewrite fr_Eapp in Hz. simpl in Hz. inv Hz.
    + exists v. split; [ constructor | reflexivity ].
    + lst_k. exists y. split; [ now constructor | reflexivity ].
  - rewrite fr_Eprim_val in Hz.
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in Hz.
    inv Hz.
    assert (Hz : occurs_free (fst (fr e (@M.set var v nn σ) (nn + 1)%positive)) z) by (rewrite He; assumption).
    destruct (IHe _ _ _ Hz) as [y [Hy ->]]. rewrite apply_r_set in *.
    destruct (Pos.eq_dec y v) as [-> | Hneq]; [ congruence |].
    exists y. split; [ constructor; [ congruence | assumption ] | reflexivity ].
  - rewrite fr_Eprim in Hz.
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in Hz.
    inv Hz.
    + lst_k. exists y. split; [ now constructor | reflexivity ].
    + assert (Hz : occurs_free (fst (fr e (@M.set var v nn σ) (nn + 1)%positive)) z) by (rewrite He; assumption).
      destruct (IHe _ _ _ Hz) as [y [Hy ->]]. rewrite apply_r_set in *.
      destruct (Pos.eq_dec y v) as [-> | Hneq]; [ congruence |].
      exists y. split; [ eapply Free_Eprim2; [ congruence | assumption ] | reflexivity ].
  - rewrite fr_Ehalt in Hz. simpl in Hz. inv Hz. exists v. split; [ constructor | reflexivity ].
  - rewrite fr_fds_Fcons in Hz. destruct (set_lists_fresh_seq l nn σ) as [σ' Hs]. rewrite Hs in Hz.
    assert (He' := fun z => IHe σ' (padd nn (length l)) z).
    destruct (fr e σ' (padd nn (length l))) as [e' n1] eqn:He.
    assert (HB' := fun z => IHB σ n1 z).
    assert (Hnames := fun f => fr_fds_names f5 σ n1 f).
    destruct (fr_fds f5 σ n1) as [B' n2] eqn:HB. simpl in *.
    inv Hz.
    + destruct (He' z) as [y [Hy ->]]; [ assumption |].
      destruct (in_dec Pos.eq_dec y l) as [Hin | Hnin].
      * exfalso. match goal with H : ~ List.In _ (fresh_seq _ _) |- _ => apply H end.
        eapply apply_r_set_lists_In; eassumption.
      * rewrite (apply_r_set_lists_not_In _ _ _ _ _ Hs) in * by assumption.
        destruct (Pos.eq_dec y v) as [-> | Hneq]; [ congruence |].
        destruct (Decidable_name_in_fundefs f5) as [Hdec]. destruct (Hdec y) as [Hn | Hn].
        -- exfalso. match goal with H : ~ name_in_fundefs B' _ |- _ => apply H end. now apply Hnames.
        -- exists y. split; [ eapply Free_Fcons1; eassumption | reflexivity ].
    + destruct (HB' z) as [y [Hy ->]]; [ assumption |].
      destruct (Pos.eq_dec y v) as [-> | Hneq]; [ congruence |].
      exists y. split; [ eapply Free_Fcons2; eassumption | reflexivity ].
  - simpl in Hz. inv Hz.
Qed.

Lemma map_apply_r_set_lists (xs ys : list var) (σ σ' : M.t var) :
  NoDup xs -> set_lists xs ys σ = Some σ' -> map (apply_r σ') xs = ys.
Proof.
  revert ys σ'. induction xs as [| x xs IH]; intros ys σ' Hnd Hs.
  - destruct ys; [ reflexivity | discriminate ].
  - destruct ys as [| y ys]; [ discriminate |]. simpl in Hs.
    destruct (set_lists xs ys σ) as [σ1 |] eqn:Hs1; [| discriminate ]. inv Hs. inv Hnd.
    simpl. rewrite apply_r_set. destruct (Pos.eq_dec x x); [| congruence ]. f_equal.
    rewrite <- (IH ys σ1); [| assumption | assumption ].
    eapply map_ext_in. intros z Hz. rewrite apply_r_set. destruct (Pos.eq_dec z x); [ subst; contradiction | reflexivity ].
Qed.

Lemma NoDup_names B : unique_bindings_fundefs B -> NoDup (all_fun_name B).
Proof.
  induction B as [f t xs e B IH |]; intros Hun; simpl; constructor.
  - inv Hun. intros Hin. apply Same_set_all_fun_name in Hin.
    match goal with H : ~ bound_var_fundefs B f |- _ => apply H end.
    now apply name_in_fundefs_bound_var_fundefs.
  - inv Hun. auto.
Qed.

Lemma fr_ub :
  (forall e σ n, unique_bindings e -> unique_bindings (fst (fr e σ n))) /\
  (forall B σ n, unique_bindings_fundefs B ->
     NoDup (map (apply_r σ) (all_fun_name B)) ->
     (forall f, name_in_fundefs B f -> (apply_r σ f < n)%positive) ->
     unique_bindings_fundefs (fst (fr_fds B σ n))).
Proof.
  exp_defs_induction IHe IHl IHB.
  - intros σ nn Hun. rewrite fr_Econstr. inv Hun.
    assert (Hr := proj1 fr_range e (@M.set var v nn σ) (nn + 1)%positive).
    assert (Hu := IHe (@M.set var v nn σ) (nn + 1)%positive ltac:(assumption)).
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    destruct Hr as [_ Hbv]. constructor; [ intros Hb; specialize (Hbv _ Hb); lia | assumption ].
  - intros σ nn Hun. rewrite fr_Ecase. simpl. constructor.
  - intros σ nn Hun. inv Hun. rewrite fr_Ecase, fr_go_cons.
    assert (Hr1 := proj1 fr_range e σ nn).
    assert (Hu1 := IHe σ nn ltac:(assumption)).
    destruct (fr e σ nn) as [e' n1] eqn:He. simpl in Hr1, Hu1.
    assert (IHl' : unique_bindings (fst (fr (Ecase v l) σ n1))) by exact (IHl σ n1 ltac:(assumption)).
    assert (Hr2 := proj1 fr_range (Ecase v l) σ n1).
    rewrite fr_Ecase in IHl', Hr2.
    destruct (fr_go σ l n1) as [cl' n2] eqn:Hl. simpl in *.
    destruct Hr1 as [Hle1 Hbv1]. destruct Hr2 as [Hle2 Hbv2].
    eapply UBound_Ecase2; [ assumption | assumption |].
    constructor. intros z0 [z Hz1 Hz2]. specialize (Hbv1 _ Hz1). specialize (Hbv2 _ Hz2). lia.
  - intros σ nn Hun. rewrite fr_Eproj. inv Hun.
    assert (Hr := proj1 fr_range e (@M.set var v nn σ) (nn + 1)%positive).
    assert (Hu := IHe (@M.set var v nn σ) (nn + 1)%positive ltac:(assumption)).
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    destruct Hr as [_ Hbv]. constructor; [ intros Hb; specialize (Hbv _ Hb); lia | assumption ].
  - intros σ nn Hun. rewrite fr_Eletapp. inv Hun.
    assert (Hr := proj1 fr_range e (@M.set var x nn σ) (nn + 1)%positive).
    assert (Hu := IHe (@M.set var x nn σ) (nn + 1)%positive ltac:(assumption)).
    destruct (fr e (@M.set var x nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    destruct Hr as [_ Hbv]. constructor; [ intros Hb; specialize (Hbv _ Hb); lia | assumption ].
  - intros σ nn Hun. rewrite fr_Efun. inv Hun.
    destruct (set_lists_fresh_seq (all_fun_name f2) nn σ) as [σ' Hs]. rewrite Hs.
    assert (Hnd := NoDup_names f2 ltac:(assumption)).
    assert (Hmap := map_apply_r_set_lists _ _ _ _ Hnd Hs).
    assert (Hp := padd_le nn (length (all_fun_name f2))).
    assert (Hlt : forall f, name_in_fundefs f2 f -> (nn <= apply_r σ' f)%positive /\
                                               (apply_r σ' f < padd nn (length (all_fun_name f2)))%positive).
    { intros f Hf. apply fresh_seq_In. eapply apply_r_set_lists_In; [ eassumption |]. now apply Same_set_all_fun_name. }
    assert (Hr1 := proj2 fr_range f2 σ' (padd nn (length (all_fun_name f2)))).
    assert (Hu1 := IHB σ' (padd nn (length (all_fun_name f2))) ltac:(assumption)
                       ltac:(rewrite Hmap; apply fresh_seq_NoDup) ltac:(intros f Hf; apply Hlt; assumption)).
    destruct (fr_fds f2 σ' (padd nn (length (all_fun_name f2)))) as [B' n1] eqn:HB. simpl in Hr1, Hu1.
    assert (Hr2 := proj1 fr_range e σ' n1).
    assert (Hu2 := IHe σ' n1 ltac:(assumption)).
    destruct (fr e σ' n1) as [e' n2] eqn:He. simpl in *.
    destruct Hr1 as [Hle1 Hbv1]. destruct Hr2 as [Hle2 Hbv2].
    eapply UBound_Efun; [ assumption | assumption |].
    constructor. intros z0 [z Hz1 Hz2]. specialize (Hbv2 _ Hz1).
    destruct (Hbv1 _ Hz2) as [Hr | [f [Hf ->]]]; [ lia |]. specialize (Hlt f Hf). lia.
  - intros σ nn Hun. rewrite fr_Eapp. constructor.
  - intros σ nn Hun. rewrite fr_Eprim_val. inv Hun.
    assert (Hr := proj1 fr_range e (@M.set var v nn σ) (nn + 1)%positive).
    assert (Hu := IHe (@M.set var v nn σ) (nn + 1)%positive ltac:(assumption)).
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    destruct Hr as [_ Hbv]. constructor; [ intros Hb; specialize (Hbv _ Hb); lia | assumption ].
  - intros σ nn Hun. rewrite fr_Eprim. inv Hun.
    assert (Hr := proj1 fr_range e (@M.set var v nn σ) (nn + 1)%positive).
    assert (Hu := IHe (@M.set var v nn σ) (nn + 1)%positive ltac:(assumption)).
    destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He. simpl in *.
    destruct Hr as [_ Hbv]. constructor; [ intros Hb; specialize (Hbv _ Hb); lia | assumption ].
  - intros σ nn Hun. rewrite fr_Ehalt. constructor.
  - intros σ nn Hun HnoD Hlt. rewrite fr_fds_Fcons.
    inversion Hun as [? ? ? ? ? Hfe HfB Hxe HxB HeB Hfx Hnd Hue HuB |]; subst.
    destruct (set_lists_fresh_seq l nn σ) as [σ' Hs]. rewrite Hs.
    assert (Hp := padd_le nn (length l)).
    assert (Hr1 := proj1 fr_range e σ' (padd nn (length l))).
    assert (Hu1 := IHe σ' (padd nn (length l)) ltac:(assumption)).
    destruct (fr e σ' (padd nn (length l))) as [e' n1] eqn:He. simpl in Hr1, Hu1.
    destruct Hr1 as [Hle1 Hbv1].
    simpl in HnoD. inv HnoD.
    assert (Hltv : (apply_r σ v < nn)%positive) by (apply Hlt; now left).
    assert (Hlt5 : forall f, name_in_fundefs f5 f -> (apply_r σ f < nn)%positive) by (intros; apply Hlt; now right).
    assert (Hr2 := proj2 fr_range f5 σ n1).
    assert (Hu2 := IHB σ n1 ltac:(assumption) ltac:(assumption) ltac:(intros f Hf; specialize (Hlt5 f Hf); lia)).
    destruct (fr_fds f5 σ n1) as [B' n2] eqn:HB. simpl in *.
    destruct Hr2 as [Hle2 Hbv2].
    assert (HxsIn : forall z, List.In z (fresh_seq nn (length l)) -> (nn <= z)%positive /\ (z < padd nn (length l))%positive)
      by (intros z Hz; now apply fresh_seq_In).
    eapply UBound_Fcons.
    + intros Hb. specialize (Hbv1 _ Hb). lia.
    + intros Hb. destruct (Hbv2 _ Hb) as [Hr | [f [Hf Heq]]]; [ lia |].
      match goal with H : ~ List.In (apply_r σ v) _ |- _ => apply H end.
      rewrite Heq. apply in_map. now apply Same_set_all_fun_name.
    + constructor. intros z0 [z Hz1 Hz2]. specialize (Hbv1 _ Hz1). specialize (HxsIn _ Hz2). lia.
    + constructor. intros z0 [z Hz1 Hz2]. specialize (HxsIn _ Hz2).
      destruct (Hbv2 _ Hz1) as [Hr | [f [Hf ->]]]; [ lia |]. specialize (Hlt5 f Hf). lia.
    + constructor. intros z0 [z Hz1 Hz2]. specialize (Hbv1 _ Hz1).
      destruct (Hbv2 _ Hz2) as [Hr | [f [Hf ->]]]; [ lia |]. specialize (Hlt5 f Hf). lia.
    + intros Hc. specialize (HxsIn _ Hc). lia.
    + apply fresh_seq_NoDup.
    + assumption.
    + assumption.
  - intros σ nn Hun HnoD Hlt. simpl. constructor.
Qed.

(** * [drop_arg] *)

Section DropArg.

  Context (g' : var) (t' : fun_tag) (i : nat).

  Lemma drop_Econstr x c ys k : drop_arg g' t' i (Econstr x c ys k) = Econstr x c ys (drop_arg g' t' i k).
  Proof. reflexivity. Qed.
  Lemma drop_Ecase x bs :
    drop_arg g' t' i (Ecase x bs) = Ecase x (List.map (fun b => (fst b, drop_arg g' t' i (snd b))) bs).
  Proof. reflexivity. Qed.
  Lemma drop_Eproj x c n y k : drop_arg g' t' i (Eproj x c n y k) = Eproj x c n y (drop_arg g' t' i k).
  Proof. reflexivity. Qed.
  Lemma drop_Eletapp x f ft ys k :
    drop_arg g' t' i (Eletapp x f ft ys k) =
    if Pos.eqb f g' then Eletapp x f t' (remove_nth i ys) (drop_arg g' t' i k)
    else Eletapp x f ft ys (drop_arg g' t' i k).
  Proof. reflexivity. Qed.
  Lemma drop_Efun B k : drop_arg g' t' i (Efun B k) = Efun (drop_arg_fds g' t' i B) (drop_arg g' t' i k).
  Proof. reflexivity. Qed.
  Lemma drop_Eapp f ft ys :
    drop_arg g' t' i (Eapp f ft ys) = if Pos.eqb f g' then Eapp f t' (remove_nth i ys) else Eapp f ft ys.
  Proof. reflexivity. Qed.
  Lemma drop_Eprim_val x p k : drop_arg g' t' i (Eprim_val x p k) = Eprim_val x p (drop_arg g' t' i k).
  Proof. reflexivity. Qed.
  Lemma drop_Eprim x p ys k : drop_arg g' t' i (Eprim x p ys k) = Eprim x p ys (drop_arg g' t' i k).
  Proof. reflexivity. Qed.
  Lemma drop_Ehalt x : drop_arg g' t' i (Ehalt x) = Ehalt x.
  Proof. reflexivity. Qed.
  Lemma drop_Fcons f ft xs e B :
    drop_arg_fds g' t' i (Fcons f ft xs e B) = Fcons f ft xs (drop_arg g' t' i e) (drop_arg_fds g' t' i B).
  Proof. reflexivity. Qed.
  Lemma drop_Fnil : drop_arg_fds g' t' i Fnil = Fnil.
  Proof. reflexivity. Qed.

  Lemma remove_nth_In {A} (l : list A) n z : List.In z (remove_nth n l) -> List.In z l.
  Proof.
    revert n. induction l as [| a l IH]; intros n Hin; [ destruct n; simpl in Hin; contradiction |].
    destruct n; simpl in Hin; [ now right |]. destruct Hin as [-> | Hin]; [ now left | right; eauto ].
  Qed.

  Lemma drop_names B : name_in_fundefs (drop_arg_fds g' t' i B) <--> name_in_fundefs B.
  Proof. induction B as [f ft xs e B IH |]; simpl; [ rewrite IH |]; reflexivity. Qed.

  Lemma drop_bv :
    (forall e z, bound_var (drop_arg g' t' i e) z <-> bound_var e z) /\
    (forall B z, bound_var_fundefs (drop_arg_fds g' t' i B) z <-> bound_var_fundefs B z).
  Proof.
    exp_defs_induction IHe IHl IHB; intros z.
    - rewrite drop_Econstr. split; intros Hz; inv Hz; [ now constructor | constructor 2; now apply IHe
                                                    | now constructor | constructor 2; now apply IHe ].
    - rewrite drop_Ecase. simpl. reflexivity.
    - specialize (IHe z). specialize (IHl z). rewrite drop_Ecase in *. simpl.
      split; intros Hz; apply (proj1 (bound_var_Ecase_cons _ _ _ _)) in Hz;
        apply (proj2 (bound_var_Ecase_cons _ _ _ _));
        (destruct Hz as [z Hz | z Hz]; [ left; now apply IHe | right; now apply IHl ]).
    - rewrite drop_Eproj. split; intros Hz; inv Hz; [ now constructor | eapply Bound_Eproj2; now apply IHe
                                                 | now constructor | eapply Bound_Eproj2; now apply IHe ].
    - rewrite drop_Eletapp. match goal with |- context [ Pos.eqb ?f g' ] => destruct (Pos.eqb f g') end;
        (split; intros Hz; inv Hz; [ now constructor | eapply Bound_Eletapp2; now apply IHe
                                    | now constructor | eapply Bound_Eletapp2; now apply IHe ]).
    - rewrite drop_Efun. split; intros Hz; inv Hz;
        [ constructor; now apply IHB | eapply Bound_Efun2; now apply IHe
        | constructor; now apply IHB | eapply Bound_Efun2; now apply IHe ].
    - rewrite drop_Eapp. match goal with |- context [ Pos.eqb ?f g' ] => destruct (Pos.eqb f g') end; split; intros Hz; inv Hz.
    - rewrite drop_Eprim_val. split; intros Hz; inv Hz; [ now constructor | eapply Bound_Eprim_val2; now apply IHe
                                                      | now constructor | eapply Bound_Eprim_val2; now apply IHe ].
    - rewrite drop_Eprim. split; intros Hz; inv Hz; [ now constructor | eapply Bound_Eprim2; now apply IHe
                                                  | now constructor | eapply Bound_Eprim2; now apply IHe ].
    - rewrite drop_Ehalt. reflexivity.
    - rewrite drop_Fcons. split; intros Hz; inv Hz;
        [ now constructor | constructor 2; now apply IHB | constructor 3; now apply IHe
        | now constructor | constructor 2; now apply IHB | constructor 3; now apply IHe ].
    - rewrite drop_Fnil. reflexivity.
  Qed.

  Lemma drop_bv_incl e : bound_var (drop_arg g' t' i e) \subset bound_var e.
  Proof. intros z Hz. now apply (proj1 drop_bv). Qed.

  Lemma drop_bv_fds_incl B : bound_var_fundefs (drop_arg_fds g' t' i B) \subset bound_var_fundefs B.
  Proof. intros z Hz. now apply (proj2 drop_bv). Qed.

  Lemma drop_fv :
    (forall e z, occurs_free (drop_arg g' t' i e) z -> occurs_free e z) /\
    (forall B z, occurs_free_fundefs (drop_arg_fds g' t' i B) z -> occurs_free_fundefs B z).
  Proof.
    exp_defs_induction IHe IHl IHB; intros z Hz.
    - rewrite drop_Econstr in Hz. inv Hz; [ now constructor | constructor; [ assumption | now apply IHe ] ].
    - rewrite drop_Ecase in Hz. simpl in Hz. inv Hz. constructor.
    - rewrite drop_Ecase in Hz. simpl in Hz. inv Hz.
      + constructor.
      + eapply Free_Ecase2. now apply IHe.
      + eapply Free_Ecase3. apply IHl. rewrite drop_Ecase. assumption.
    - rewrite drop_Eproj in Hz. inv Hz; [ now constructor | eapply Free_Eproj2; [ assumption | now apply IHe ] ].
    - rewrite drop_Eletapp in Hz. match type of Hz with context [ Pos.eqb ?f g' ] => destruct (Pos.eqb f g') end.
      + inv Hz.
        * constructor. match goal with H : List.In z (_ :: _) |- _ => destruct H as [Hl | Hl] end;
            [ now left | right; eapply remove_nth_In; eassumption ].
        * eapply Free_Eletapp2; [ assumption | now apply IHe ].
      + inv Hz; [ now constructor | eapply Free_Eletapp2; [ assumption | now apply IHe ] ].
    - rewrite drop_Efun in Hz. inv Hz.
      + eapply Free_Efun1; [| now apply IHe ]. intros Hc. apply (proj2 (drop_names _)) in Hc. contradiction.
      + eapply Free_Efun2. now apply IHB.
    - rewrite drop_Eapp in Hz. match type of Hz with context [ Pos.eqb ?f g' ] => destruct (Pos.eqb f g') end.
      + inv Hz; [ constructor | eapply Free_Eapp2; eapply remove_nth_In; eassumption ].
      + exact Hz.
    - rewrite drop_Eprim_val in Hz. inv Hz. constructor; [ assumption | now apply IHe ].
    - rewrite drop_Eprim in Hz. inv Hz; [ now constructor | eapply Free_Eprim2; [ assumption | now apply IHe ] ].
    - rewrite drop_Ehalt in Hz. exact Hz.
    - rewrite drop_Fcons in Hz. inv Hz.
      + eapply Free_Fcons1; [ assumption | assumption | | now apply IHe ].
        intros Hc. apply (proj2 (drop_names _)) in Hc. contradiction.
      + eapply Free_Fcons2; [ now apply IHB | assumption ].
    - rewrite drop_Fnil in Hz. inv Hz.
  Qed.

  Lemma drop_ub :
    (forall e, unique_bindings e -> unique_bindings (drop_arg g' t' i e)) /\
    (forall B, unique_bindings_fundefs B -> unique_bindings_fundefs (drop_arg_fds g' t' i B)).
  Proof.
    exp_defs_induction IHe IHl IHB; intros Hun.
    - rewrite drop_Econstr. inv Hun. constructor; [ intros Hc; now apply drop_bv_incl in Hc | auto ].
    - rewrite drop_Ecase. simpl. constructor.
    - assert (IHl' := IHl). rewrite drop_Ecase in *. simpl. inv Hun.
      eapply UBound_Ecase2; [ auto | auto |].
      eapply Disjoint_Included; [| | eassumption ].
      + intros z Hz. apply (proj1 drop_bv (Ecase v l) z). rewrite drop_Ecase. exact Hz.
      + apply drop_bv_incl.
    - rewrite drop_Eproj. inv Hun. constructor; [ intros Hc; now apply drop_bv_incl in Hc | auto ].
    - rewrite drop_Eletapp. inv Hun. match goal with |- context [ Pos.eqb ?f g' ] => destruct (Pos.eqb f g') end;
        (constructor; [ intros Hc; now apply drop_bv_incl in Hc | auto ]).
    - rewrite drop_Efun. inv Hun. constructor; [ auto | auto |].
      eapply Disjoint_Included; [ apply drop_bv_fds_incl | apply drop_bv_incl | eassumption ].
    - rewrite drop_Eapp. match goal with |- context [ Pos.eqb ?f g' ] => destruct (Pos.eqb f g') end; constructor.
    - rewrite drop_Eprim_val. inv Hun. constructor; [ intros Hc; now apply drop_bv_incl in Hc | auto ].
    - rewrite drop_Eprim. inv Hun. constructor; [ intros Hc; now apply drop_bv_incl in Hc | auto ].
    - rewrite drop_Ehalt. constructor.
    - rewrite drop_Fcons. inv Hun. constructor.
      + intros Hc. now apply drop_bv_incl in Hc.
      + intros Hc. now apply drop_bv_fds_incl in Hc.
      + eapply Disjoint_Included_l; [ apply drop_bv_incl | eassumption ].
      + eapply Disjoint_Included_l; [ apply drop_bv_fds_incl | eassumption ].
      + eapply Disjoint_Included; [ apply drop_bv_fds_incl | apply drop_bv_incl | eassumption ].
      + assumption.
      + assumption.
      + auto.
      + auto.
    - rewrite drop_Fnil. constructor.
  Qed.

End DropArg.

(** * Calls of two closures whose bodies are related *)

Section CallGen.

  Context (cenv : ctor_env) (G : nat).

  Local Notation PG := (inline_bound G G).

  Definition call_rel (j : nat) rho1 f1 t1 ys1 rho2 f2 t2 ys2 :=
    forall rhoc1 B1 f1' xs1 e1 vs1 rho1',
      M.get f1 rho1 = Some (Vfun rhoc1 B1 f1') -> get_list ys1 rho1 = Some vs1 ->
      find_def f1' B1 = Some (t1, xs1, e1) -> set_lists xs1 vs1 (def_funs B1 B1 rhoc1 rhoc1) = Some rho1' ->
      exists rhoc2 B2 f2' xs2 e2 vs2 rho2',
        M.get f2 rho2 = Some (Vfun rhoc2 B2 f2') /\ get_list ys2 rho2 = Some vs2 /\
        find_def f2' B2 = Some (t2, xs2, e2) /\ set_lists xs2 vs2 (def_funs B2 B2 rhoc2 rhoc2) = Some rho2' /\
        preord_exp cenv PG PG j (e1, rho1') (e2, rho2').

  Lemma preord_exp_zero e1 rho1 e2 rho2 : preord_exp cenv PG PG 0 (e1, rho1) (e2, rho2).
  Proof.
    intros v1 c1 cout1 Hleq Hstep.
    assert (Hc : c1 = 0) by (unfold_all; simpl in *; lia). subst.
    inv Hstep.
    - exists OOT, 0, <0>. split; [ econstructor 1; unfold_all; simpl; lia |].
      split; [ unfold_all; simpl in *; ib_lia | exact I ].
    - exfalso. unfold_all. simpl in *. lia.
  Qed.

  Lemma app_gen k rho1 rho2 f1 t1 ys1 f2 t2 ys2 :
    call_rel (k - 1) rho1 f1 t1 ys1 rho2 f2 t2 ys2 ->
    preord_exp cenv PG PG k (Eapp f1 t1 ys1, rho1) (Eapp f2 t2 ys2, rho2).
  Proof.
    intros Hcall v1 c1 cout1 Hleq Hstep.
    assert (Hleq' : c1 <= k) by (unfold_all; simpl in *; lia). clear Hleq.
    inv Hstep.
    - exists OOT, 0, <0>. split; [ econstructor 1; unfold_all; simpl; lia |].
      split; [ unfold_all; simpl in *; ib_lia | exact I ].
    - match goal with H : bstep _ _ _ _ _ _ |- _ => inv H end.
      edestruct Hcall as [rhoc2 [B2 [f2' [xs2 [e2 [vs2 [rho2' [Hg2 [Hgl2 [Hf2 [Hs2 Hbody]]]]]]]]]]];
        [ eassumption | eassumption | eassumption | eassumption |].
      edestruct Hbody as [v2 [c2 [cout2 [Hs [Hpost Hres]]]]];
        [ | eassumption | ]; [ unfold_all; simpl in *; lia |].
      exists v2, (c2 + 1), (cout2 <+> (0, 1)). split.
      + eapply bstep_fuel_run_eq; [ econstructor; eassumption | unfold_all; simpl; lia | reflexivity ].
      + split.
        * destruct cout as [ta aa]. destruct cout2 as [tb ab]. unfold inline_bound in *. unfold_all. simpl in *. lia.
        * eapply preord_res_monotonic; [ eassumption | unfold_all; simpl in *; lia ].
  Qed.

  Lemma letapp_gen k rho1 rho2 x1 f1 t1 ys1 e1 x2 f2 t2 ys2 e2 :
    call_rel (k - 1) rho1 f1 t1 ys1 rho2 f2 t2 ys2 ->
    (forall j v1 v2, j < k -> preord_val cenv PG j v1 v2 ->
                preord_exp cenv PG PG j (e1, M.set x1 v1 rho1) (e2, M.set x2 v2 rho2)) ->
    preord_exp cenv PG PG k (Eletapp x1 f1 t1 ys1 e1, rho1) (Eletapp x2 f2 t2 ys2 e2, rho2).
  Proof.
    intros Hcall Hk v1 c1 cout1 Hleq Hstep.
    assert (Hleq' : c1 <= k) by (unfold_all; simpl in *; lia). clear Hleq.
    inv Hstep.
    - exists OOT, 0, <0>. split; [ econstructor 1; unfold_all; simpl; lia |].
      split; [ unfold_all; simpl in *; ib_lia | exact I ].
    - match goal with H : bstep _ _ _ _ _ _ |- _ => rename H into Hb end.
      edestruct (bstep_letapp_inv cenv) as [rhoc [fl [f' [vs [xs [eb [rhof [Hgf [Hgl [Hfd [Hset Hev]]]]]]]]]]];
        [ exact Hb |].
      edestruct Hcall as [rhoc2 [B2 [f2' [xs2 [eb2 [vs2 [rho2' [Hg2 [Hgl2 [Hf2 [Hs2 Hbody]]]]]]]]]]];
        [ eassumption | eassumption | eassumption | eassumption |].
      destruct Hev as [[v [cb [ck [coutb [coutk [Hb1 [Hk1 [-> ->]]]]]]]] | [Hb1 ->]].
      + edestruct Hbody as [r2 [cb2 [coutb2 [Hsb [Hpostb Hresb]]]]];
          [ | exact Hb1 | ]; [ unfold_all; simpl in *; lia |].
        destruct r2 as [| v2]; [ contradiction |]. simpl in Hresb.
        edestruct (Hk (k - 1 - cb)) as [r3 [ck2 [coutk2 [Hsk [Hpostk Hresk]]]]];
          [ unfold_all; simpl in *; lia | exact Hresb | | exact Hk1 | ]; [ unfold_all; simpl in *; lia |].
        exists r3, (cb2 + ck2 + 1), (coutb2 <+> coutk2 <+> (0, 1)). split.
        * eapply bstep_fuel_run_eq; [ econstructor; eassumption | unfold_all; simpl; lia | reflexivity ].
        * split.
          -- destruct coutb as [tb ab]. destruct coutk as [tk ak]. destruct coutb2 as [tb2 ab2].
             destruct coutk2 as [tk2 ak2]. unfold inline_bound in *. unfold_all. simpl in *. lia.
          -- eapply preord_res_monotonic; [ eassumption | unfold_all; simpl in *; lia ].
      + edestruct Hbody as [r2 [cb2 [coutb2 [Hsb [Hpostb Hresb]]]]];
          [ | exact Hb1 | ]; [ unfold_all; simpl in *; lia |].
        destruct r2 as [| v2]; [| contradiction ].
        exists OOT, (cb2 + 1), (coutb2 <+> (0, 1)). split.
        * eapply bstep_fuel_run_eq; [ eapply BStept_letapp_oot; eassumption | unfold_all; simpl; lia | reflexivity ].
        * split; [| exact I ].
          destruct cout as [ta aa]. destruct coutb2 as [tb2 ab2]. unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

End CallGen.

(** * Lists with one element removed *)

Lemma remove_nth_length {A} (l : list A) p : p < length l -> length (remove_nth p l) = length l - 1.
Proof.
  revert p. induction l as [| a l IH]; intros p Hp; simpl in *; [ lia |].
  destruct p; simpl; [ lia |]. rewrite IH by lia. lia.
Qed.

Lemma NoDup_remove_nth {A} (l : list A) p : NoDup l -> NoDup (remove_nth p l).
Proof.
  revert p. induction l as [| a l IH]; intros p Hnd; [ destruct p; constructor |].
  inv Hnd. destruct p; simpl; [ assumption |]. constructor; [| auto ].
  intros Hc. apply remove_nth_In in Hc. contradiction.
Qed.

Lemma In_remove_nth {A} (l : list A) p x z :
  NoDup l -> nth_error l p = Some x -> List.In z l -> z <> x -> List.In z (remove_nth p l).
Proof.
  revert p. induction l as [| a l IH]; intros p Hnd Hn Hin Hz; [ destruct Hin |].
  inv Hnd. destruct p; simpl in *.
  - inv Hn. destruct Hin as [-> | Hin]; [ congruence | assumption ].
  - destruct Hin as [-> | Hin]; [ now left | right; eauto ].
Qed.

Lemma get_list_remove_nth {A} (rho : M.t A) ys vs p :
  get_list ys rho = Some vs -> get_list (remove_nth p ys) rho = Some (remove_nth p vs).
Proof.
  revert vs p. induction ys as [| y ys IH]; intros vs p Hg.
  - inv Hg. destruct p; reflexivity.
  - simpl in Hg. destruct (M.get y rho) as [v |] eqn:Hy; [| discriminate ].
    destruct (get_list ys rho) as [vs' |] eqn:Hys; [| discriminate ]. inv Hg.
    destruct p; simpl; [ assumption |]. rewrite Hy, (IH vs' p eq_refl). reflexivity.
Qed.

Lemma get_list_nth_error {A} (rho : M.t A) ys vs p y :
  get_list ys rho = Some vs -> nth_error ys p = Some y -> M.get y rho = nth_error vs p.
Proof.
  revert vs p. induction ys as [| y0 ys IH]; intros vs p Hg Hn; [ destruct p; discriminate |].
  simpl in Hg. destruct (M.get y0 rho) as [v |] eqn:Hy; [| discriminate ].
  destruct (get_list ys rho) as [vs' |] eqn:Hys; [| discriminate ]. inv Hg.
  destruct p; simpl in *; [ inv Hn; assumption | eauto ].
Qed.

Lemma set_lists_nth_error {A} (rho rho' : M.t A) xs vs p x :
  NoDup xs -> set_lists xs vs rho = Some rho' -> nth_error xs p = Some x -> M.get x rho' = nth_error vs p.
Proof.
  revert vs p rho'. induction xs as [| x0 xs IH]; intros vs p rho' Hnd Hs Hn; [ destruct p; discriminate |].
  destruct vs as [| v vs]; [ discriminate |]. simpl in Hs.
  destruct (set_lists xs vs rho) as [r |] eqn:Hr; [| discriminate ]. inv Hs. inv Hnd.
  destruct p; simpl in *.
  - inv Hn. now rewrite M.gss.
  - rewrite M.gso; [ eauto |]. intros ->. apply nth_error_In in Hn. contradiction.
Qed.

Lemma set_lists_remove_nth {A} (rho rho' : M.t A) xs vs p x :
  NoDup xs -> nth_error xs p = Some x -> set_lists xs vs rho = Some rho' ->
  exists rho'', set_lists (remove_nth p xs) (remove_nth p vs) rho = Some rho'' /\
           forall z, z <> x -> M.get z rho' = M.get z rho''.
Proof.
  revert vs p rho'. induction xs as [| x0 xs IH]; intros vs p rho' Hnd Hn Hs; [ destruct p; discriminate |].
  destruct vs as [| v vs]; [ discriminate |]. simpl in Hs.
  destruct (set_lists xs vs rho) as [r |] eqn:Hr; [| discriminate ]. inv Hs. inv Hnd.
  destruct p; simpl in *.
  - inv Hn. exists r. split; [ assumption |]. intros z Hz. now rewrite M.gso.
  - edestruct (IH vs p r) as [r'' [Hs'' Heq]]; [ assumption | eassumption | eassumption |].
    exists (M.set x0 v r''). split; [ now rewrite Hs'' |].
    intros z Hz. destruct (Pos.eq_dec z x0) as [-> | Hneq]; [ now rewrite !M.gss | rewrite !M.gso by assumption; eauto ].
Qed.

Lemma apply_r_set_list_not_In ys ys' (σ : M.t var) z :
  ~ List.In z ys -> apply_r (set_list ys ys' σ) z = apply_r σ z.
Proof.
  revert ys' σ. induction ys as [| y ys IH]; intros ys' σ Hz; [ destruct ys'; reflexivity |].
  destruct ys' as [| y' ys']; [ reflexivity |]. simpl.
  rewrite IH by (intros Hc; apply Hz; now right). rewrite apply_r_set.
  destruct (Pos.eq_dec z y); [ subst; exfalso; apply Hz; now left | reflexivity ].
Qed.

Lemma apply_r_set_list_In ys ys' (σ : M.t var) z :
  NoDup ys -> length ys = length ys' -> List.In z ys -> List.In (apply_r (set_list ys ys' σ) z) ys'.
Proof.
  revert ys' σ. induction ys as [| y ys IH]; intros ys' σ Hnd Hlen Hz; [ destruct Hz |].
  destruct ys' as [| y' ys']; [ discriminate |]. simpl in *. inv Hnd.
  destruct Hz as [-> | Hz].
  - rewrite apply_r_set_list_not_In by assumption. rewrite apply_r_set.
    destruct (Pos.eq_dec z z); [ now left | congruence ].
  - right. eapply IH; eauto.
Qed.

(* The parameters of the copy *)
Lemma set_lists_corr {A B} (R : A -> B -> Prop) :
  forall ys ys' ws ws' (r1 r1' : M.t A) (r2 r2' : M.t B) (σ : M.t var),
    NoDup ys -> NoDup ys' -> length ys = length ys' -> Forall2 R ws ws' ->
    set_lists ys ws r1 = Some r1' -> set_lists ys' ws' r2 = Some r2' ->
    forall z, List.In z ys ->
         exists w w', M.get z r1' = Some w /\ M.get (apply_r (set_list ys ys' σ) z) r2' = Some w' /\ R w w'.
Proof.
  induction ys as [| y ys IH]; intros ys' ws ws' r1 r1' r2 r2' σ Hnd Hnd' Hlen Hall Hs1 Hs2 z Hz; [ destruct Hz |].
  destruct ys' as [| y' ys']; [ discriminate |]. destruct ws as [| w ws]; [ discriminate |].
  inv Hall. rename y0 into w'. simpl in Hs1, Hs2.
  destruct (set_lists ys ws r1) as [ra |] eqn:Hra; [| discriminate ].
  destruct (set_lists ys' l' r2) as [rb |] eqn:Hrb; [| discriminate ]. inv Hs1. inv Hs2.
  inv Hnd. inv Hnd'. simpl. assert (Hlen' : length ys = length ys') by (simpl in Hlen; lia).
  destruct Hz as [-> | Hz].
  - exists w, w'. rewrite apply_r_set_list_not_In by assumption. rewrite apply_r_set.
    destruct (Pos.eq_dec z z); [| congruence ]. rewrite !M.gss. auto.
  - edestruct (IH ys' ws l' r1 ra r2 rb (M.set y y' σ)) as [v [v' [Hv1 [Hv2 Hv3]]]];
      [ assumption | assumption | exact Hlen' | assumption | assumption | assumption | eassumption |].
    exists v, v'. split; [ rewrite M.gso; [ assumption | intros ->; contradiction ] |].
    split; [| assumption ]. rewrite M.gso; [ assumption |].
    intros Heq. assert (Hin := apply_r_set_list_In ys ys' (M.set y y' σ) z ltac:(assumption) Hlen' Hz).
    match goal with H : ~ List.In y' ys' |- _ => apply H end. rewrite <- Heq. exact Hin.
Qed.

Lemma drop_find_def g' t' i f B tf xs e :
  find_def f B = Some (tf, xs, e) -> find_def f (drop_arg_fds g' t' i B) = Some (tf, xs, drop_arg g' t' i e).
Proof.
  induction B as [h th ys eh B IH |]; intros Hf; [| discriminate ].
  rewrite drop_Fcons. simpl in *. destruct (M.elt_eq f h); [ inv Hf; reflexivity | auto ].
Qed.

Lemma fr_fds_find_def B σ m f tf xsf ef :
  NoDup (map (apply_r σ) (all_fun_name B)) ->
  find_def f B = Some (tf, xsf, ef) ->
  exists m1 σ'', (m <= m1)%positive /\
    set_lists xsf (fresh_seq m1 (length xsf)) σ = Some σ'' /\
    find_def (apply_r σ f) (fst (fr_fds B σ m)) =
    Some (tf, fresh_seq m1 (length xsf), fst (fr ef σ'' (padd m1 (length xsf)))).
Proof.
  revert m. induction B as [h th ys eh B IH |]; intros m Hnd Hf; [| discriminate ].
  rewrite fr_fds_Fcons. destruct (set_lists_fresh_seq ys m σ) as [σ' Hs]. rewrite Hs.
  assert (Hr := proj1 fr_range eh σ' (padd m (length ys))).
  destruct (fr eh σ' (padd m (length ys))) as [e' n1] eqn:He. simpl in Hr.
  destruct (fr_fds B σ n1) as [B' n2] eqn:HB.
  simpl in Hf, Hnd. inv Hnd. simpl.
  destruct (M.elt_eq f h) as [-> | Hneq].
  - inv Hf. exists m, σ'. split; [ lia | split; [ assumption |] ].
    destruct (M.elt_eq (apply_r σ h) (apply_r σ h)); [ now rewrite He | congruence ].
  - destruct (IH n1 ltac:(assumption) Hf) as [m1 [σ'' [Hle [Hs'' Hfd]]]].
    exists m1, σ''. split; [ destruct Hr as [Hr _]; assert (Hp := padd_le m (length ys)); lia |].
    split; [ assumption |]. rewrite HB in Hfd. simpl in Hfd.
    destruct (M.elt_eq (apply_r σ f) (apply_r σ h)) as [Heq | Hneq'].
    + exfalso. match goal with H : ~ List.In (apply_r σ h) _ |- _ => apply H end.
      rewrite <- Heq. apply in_map. apply Same_set_all_fun_name.
      eapply fun_in_fundefs_name_in_fundefs. eapply find_def_correct. eassumption.
    + assumption.
Qed.

Lemma fr_fds_names_inv B σ n y :
  name_in_fundefs (fst (fr_fds B σ n)) y -> exists f, name_in_fundefs B f /\ y = apply_r σ f.
Proof.
  revert n. induction B as [g t xs e B IH |]; intros n Hy.
  - rewrite fr_fds_Fcons in Hy. destruct (set_lists_fresh_seq xs n σ) as [σ' Hs]. rewrite Hs in Hy.
    destruct (fr e σ' (padd n (length xs))) as [e' n1] eqn:He.
    specialize (IH n1). destruct (fr_fds B σ n1) as [B' n2] eqn:HB. simpl in *.
    destruct Hy as [z Hy | z Hy].
    + inv Hy. exists g. split; [ now left | reflexivity ].
    + destruct (IH Hy) as [f [Hf ->]]. exists f. split; [ now right | reflexivity ].
  - simpl in Hy. inv Hy.
Qed.

Lemma set_lists_corr2 {A B} (R : A -> B -> Prop) :
  forall ys ys' ws ws' (r1 r1' : M.t A) (r2 r2' : M.t B) (σ σ' : M.t var),
    NoDup ys -> NoDup ys' -> set_lists ys ys' σ = Some σ' -> Forall2 R ws ws' ->
    set_lists ys ws r1 = Some r1' -> set_lists ys' ws' r2 = Some r2' ->
    forall z, List.In z ys ->
         exists w w', M.get z r1' = Some w /\ M.get (apply_r σ' z) r2' = Some w' /\ R w w'.
Proof.
  induction ys as [| y ys IH]; intros ys' ws ws' r1 r1' r2 r2' σ σ' Hnd Hnd' Hσ Hall Hs1 Hs2 z Hz; [ destruct Hz |].
  destruct ys' as [| y' ys']; [ discriminate |]. destruct ws as [| w ws]; [ discriminate |].
  inv Hall. rename y0 into w'. simpl in Hs1, Hs2, Hσ.
  destruct (set_lists ys ys' σ) as [σa |] eqn:Hσa; [| discriminate ].
  destruct (set_lists ys ws r1) as [ra |] eqn:Hra; [| discriminate ].
  destruct (set_lists ys' l' r2) as [rb |] eqn:Hrb; [| discriminate ]. inv Hs1. inv Hs2. inv Hσ.
  inv Hnd. inv Hnd'. destruct Hz as [-> | Hz].
  - exists w, w'. rewrite apply_r_set. destruct (Pos.eq_dec z z); [| congruence ]. rewrite !M.gss. auto.
  - edestruct (IH ys' ws l' r1 ra r2 rb σ σa) as [v [v' [Hv1 [Hv2 Hv3]]]];
      [ assumption | assumption | assumption | assumption | assumption | assumption | eassumption |].
    exists v, v'. rewrite apply_r_set. destruct (Pos.eq_dec z y) as [-> | Hzy]; [ contradiction |].
    split; [ rewrite M.gso; assumption |]. split; [| assumption ].
    rewrite M.gso; [ assumption |]. intros Heq.
    assert (Hin := apply_r_set_lists_In _ _ _ _ _ Hσa Hz).
    match goal with H : ~ List.In y' ys' |- _ => apply H end. rewrite <- Heq. exact Hin.
Qed.

Lemma Forall2_map_in {A B} (R : A -> B -> Prop) (f : A -> B) l :
  (forall z, List.In z l -> R z (f z)) -> Forall2 R l (map f l).
Proof.
  induction l as [| a l IH]; intros H; simpl; constructor; [ apply H; now left | apply IH; intros; apply H; now right ].
Qed.

Lemma invariant_Ecase_cons g n i xi v c e l :
  invariant g n i xi (Ecase v ((c, e) :: l)) = true ->
  v <> g /\ invariant g n i xi e = true /\ invariant g n i xi (Ecase v l) = true.
Proof.
  simpl. intros H. apply andb_prop in H. destruct H as [H1 H2]. apply andb_prop in H2. destruct H2 as [H2 H3].
  apply negb_true_iff, Pos.eqb_neq in H1. split; [ assumption | split; [ assumption |] ].
  simpl. apply andb_true_intro. split; [ apply negb_true_iff, Pos.eqb_neq; assumption | exact H3 ].
Qed.

(** * The copy of the specialized function *)

Lemma mem_false x l : specialize.mem x l = false -> ~ List.In x l.
Proof.
  unfold specialize.mem. intros H Hin. assert (Hex : existsb (Pos.eqb x) l = true).
  { apply existsb_exists. exists x. split; [ assumption | apply Pos.eqb_refl ]. }
  congruence.
Qed.

Lemma good_call_spec g n i xi f ys :
  good_call g n i xi f ys = true ->
  ~ List.In g ys /\ (f = g -> length ys = n /\ nth_error ys i = Some xi).
Proof.
  unfold good_call. intros H. apply andb_prop in H. destruct H as [H1 H2].
  apply negb_true_iff in H1. split; [ now apply mem_false |]. intros ->.
  rewrite Pos.eqb_refl in H2. apply andb_prop in H2. destruct H2 as [H2 H3].
  apply Nat.eqb_eq in H2. split; [ assumption |].
  destruct (nth_error ys i) as [y |]; [| discriminate ]. apply Pos.eqb_eq in H3. now subst.
Qed.

Lemma invariant_find_def g n i xi B f tf xs e :
  invariant_fds g n i xi B = true -> find_def f B = Some (tf, xs, e) -> invariant g n i xi e = true.
Proof.
  induction B as [h th ys eh B IH |]; intros Hinv Hf; [| discriminate ].
  simpl in Hinv. apply andb_prop in Hinv. destruct Hinv as [H1 H2].
  simpl in Hf. destruct (M.elt_eq f h); [ inv Hf; assumption | auto ].
Qed.

Lemma Forall2_fst_trans' (bs1 bs2 bs3 : list (ctor_tag * exp)) :
  Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') bs1 bs2 ->
  Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') bs2 bs3 ->
  Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') bs1 bs3.
Proof.
  intros H1. revert bs3. induction H1; intros bs3 H2; inv H2; constructor; [ congruence | eauto ].
Qed.

Lemma fr_go_fst σ l n : Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') l (fst (fr_go σ l n)).
Proof.
  revert n. induction l as [| [c e] l IH]; intros n; [ constructor |].
  rewrite fr_go_cons. destruct (fr e σ n) as [e' n1]. specialize (IH n1).
  destruct (fr_go σ l n1) as [cl' n2]. simpl in *. constructor; auto.
Qed.

Lemma map_remove_nth {A B} (f : A -> B) l p : map f (remove_nth p l) = remove_nth p (map f l).
Proof.
  revert p. induction l as [| a l IH]; intros p; [ destruct p; reflexivity |].
  destruct p; simpl; [ reflexivity | now rewrite IH ].
Qed.

Section Copy.

  Context (cenv : ctor_env) (G : nat).

  Local Notation PG := (inline_bound G G).

  Context (g g' xi : var) (t t' : fun_tag) (i n : nat) (xs xs' : list var) (body body'' : exp)
          (Bg' : fundefs) (rhoc rho2c : env) (vh1 : val) (K : nat).

  Local Notation Bg := (Fcons g t xs body Fnil).

  Context (Hfd' : find_def g' Bg' = Some (t', xs', body''))
          (Hlen : length xs = n) (Hlen' : length xs' = n - 1) (Hi : i < n).

  (* The calls of the copy behave as the calls of the function *)
  Definition g_rel (j : nat) :=
    forall vs1 vs2 rho1' rho2',
      length vs1 = n -> nth_error vs1 i = Some vh1 ->
      Forall2 (preord_val cenv PG j) (remove_nth i vs1) vs2 ->
      set_lists xs vs1 (def_funs Bg Bg rhoc rhoc) = Some rho1' ->
      set_lists xs' vs2 (def_funs Bg' Bg' rho2c rho2c) = Some rho2' ->
      preord_exp cenv PG PG j (body, rho1') (body'', rho2').

  Definition copy_pre (e : exp) (σ : M.t var) (nn : positive) :=
    unique_bindings e /\
    invariant g n i xi e = true /\
    ~ bound_var e g /\ ~ bound_var e xi /\
    apply_r σ g = g' /\
    (forall z, occurs_free e z -> (apply_r σ z < nn)%positive) /\
    (forall z, occurs_free e z -> z <> g -> apply_r σ z <> g') /\
    (g' < nn)%positive.

  Definition copy_rel (j : nat) :=
    forall e σ nn rho1 rho2,
      j <= K ->
      copy_pre e σ nn ->
      M.get g rho1 = Some (Vfun rhoc Bg g) ->
      M.get g' rho2 = Some (Vfun rho2c Bg' g') ->
      M.get xi rho1 = Some vh1 ->
      preord_env_P_inj cenv PG (occurs_free e \\ [set g]) j (apply_r σ) rho1 rho2 ->
      preord_exp cenv PG PG j (e, rho1) (drop_arg g' t' i (fst (fr e σ nn)), rho2).

  Lemma copy_pre_bind e e0 σ nn x :
    copy_pre e0 σ nn -> unique_bindings e -> invariant g n i xi e = true ->
    bound_var e \subset bound_var e0 -> bound_var e0 x ->
    (forall z, occurs_free e z -> z <> x -> occurs_free e0 z) ->
    copy_pre e (M.set x nn σ) (nn + 1)%positive.
  Proof.
    intros [Hun [Hinv [Hgb [Hxib [Hσg [Hlt [Hneq Hg']]]]]]] Hu Hi' Hb Hx Hf.
    assert (Hgx : g <> x) by (intros ->; contradiction).
    split; [ assumption |]. split; [ assumption |].
    split; [ intros Hc; apply Hgb; now apply Hb |]. split; [ intros Hc; apply Hxib; now apply Hb |].
    split; [ rewrite apply_r_set; destruct (Pos.eq_dec g x); [ congruence | assumption ] |].
    split; [| split ].
    - intros z Hz. rewrite apply_r_set. destruct (Pos.eq_dec z x) as [-> | Hzx]; [ lia |].
      specialize (Hlt z (Hf z Hz Hzx)). lia.
    - intros z Hz Hzg. rewrite apply_r_set. destruct (Pos.eq_dec z x) as [-> | Hzx]; [ lia |].
      now apply Hneq; [ apply Hf |].
    - lia.
  Qed.

  Lemma copy_pre_sub e e0 σ nn nn' :
    copy_pre e0 σ nn -> (nn <= nn')%positive -> unique_bindings e -> invariant g n i xi e = true ->
    bound_var e \subset bound_var e0 -> occurs_free e \subset occurs_free e0 ->
    copy_pre e σ nn'.
  Proof.
    intros [Hun [Hinv [Hgb [Hxib [Hσg [Hlt [Hneq Hg']]]]]]] Hle Hu Hi' Hb Hf.
    split; [ assumption |]. split; [ assumption |].
    split; [ intros Hc; apply Hgb; now apply Hb |]. split; [ intros Hc; apply Hxib; now apply Hb |].
    split; [ assumption |]. split; [| split ].
    - intros z Hz. specialize (Hlt z (Hf z Hz)). lia.
    - intros z Hz Hzg. now apply Hneq; [ apply Hf |].
    - lia.
  Qed.

  Lemma env_set_fresh S k (σ : M.t var) rho1 rho2 x y v1 v2 :
    preord_env_P_inj cenv PG (S \\ [set x]) k (apply_r σ) rho1 rho2 ->
    preord_val cenv PG k v1 v2 ->
    (forall z, S z -> z <> x -> apply_r σ z <> y) ->
    preord_env_P_inj cenv PG S k (apply_r (M.set x y σ)) (M.set x v1 rho1) (M.set y v2 rho2).
  Proof.
    intros Henv Hv Hfr z Hz w Hget. rewrite apply_r_set. destruct (Pos.eq_dec z x) as [-> | Hzx].
    - rewrite M.gss in Hget. inv Hget. rewrite M.gss. eauto.
    - rewrite M.gso in Hget by assumption.
      edestruct Henv as [w2 [Hget2 Hw]]; [ constructor; [ eassumption | intros Hc; inv Hc; congruence ] | eassumption |].
      rewrite M.gso; [ eauto | now apply Hfr ].
  Qed.

  Definition clos_pre (B : fundefs) (σ : M.t var) (m : positive) :=
    unique_bindings_fundefs B /\ invariant_fds g n i xi B = true /\
    ~ bound_var_fundefs B g /\ ~ bound_var_fundefs B xi /\
    apply_r σ g = g' /\ (g' < m)%positive /\
    NoDup (map (apply_r σ) (all_fun_name B)) /\
    (forall f, name_in_fundefs B f -> apply_r σ f <> g' /\ (apply_r σ f < m)%positive) /\
    (forall z, occurs_free_fundefs B z -> (apply_r σ z < m)%positive /\ (z <> g -> apply_r σ z <> g')) /\
    (forall z f, occurs_free_fundefs B z -> name_in_fundefs B f -> apply_r σ z <> apply_r σ f).

  Lemma copy_clos k B σ m rho1 rho2 :
    (forall j, j < k -> copy_rel j) -> k <= K -> clos_pre B σ m ->
    M.get g rho1 = Some (Vfun rhoc Bg g) -> M.get g' rho2 = Some (Vfun rho2c Bg' g') ->
    M.get xi rho1 = Some vh1 ->
    preord_env_P_inj cenv PG (occurs_free_fundefs B \\ [set g]) k (apply_r σ) rho1 rho2 ->
    forall f, name_in_fundefs B f ->
      preord_val cenv PG k (Vfun rho1 B f)
                 (Vfun rho2 (drop_arg_fds g' t' i (fst (fr_fds B σ m))) (apply_r σ f)).
  Proof.
    revert rho1 rho2. induction k as [k IHk] using lt_wf_rec1.
    intros rho1 rho2 Hrel HkK Hpre Hg1 Hg2 Hxi Henv f Hf.
    assert (Hpre' := Hpre).
    destruct Hpre' as [Hun [Hinv [Hgb [Hxib [Hσg [Hg'm [Hnd [Hnm [Hfv Hfvn]]]]]]]]].
    set (B'' := drop_arg_fds g' t' i (fst (fr_fds B σ m))).
    assert (HnB'' : forall y, name_in_fundefs B'' y -> exists f, name_in_fundefs B f /\ y = apply_r σ f).
    { intros y Hy. apply (proj1 (drop_names _ _ _ _)) in Hy. now apply fr_fds_names_inv in Hy. }
    rewrite preord_val_eq. intros vs1 vs2 j tf xsf ef rho1f Hlenv Hfd Hset1.
    destruct (fr_fds_find_def B σ m f tf xsf ef Hnd Hfd) as [m1 [σ'' [Hm1 [Hs'' Hfd2]]]].
    assert (Hfd3 := drop_find_def g' t' i _ _ _ _ _ Hfd2).
    assert (Hlx : length xsf = length vs1) by (eapply set_lists_length_eq; symmetry; eassumption).
    destruct (set_lists_length3 (def_funs B'' B'' rho2 rho2) (fresh_seq m1 (length xsf)) vs2) as [rho2f Hset2].
    { rewrite fresh_seq_length. lia. }
    eexists (fresh_seq m1 (length xsf)), _, rho2f.
    split; [ exact Hfd3 | split; [ now rewrite Hset2 |] ].
    intros Hj Hall.
    assert (Hin := find_def_correct _ _ _ _ _ Hfd).
    edestruct unique_bindings_fun_in_fundefs as [Hun1 [Hf1b [Hf1x [Hdn [Hdxn [Hdx Hndx]]]]]];
      [ eassumption | eassumption |].
    assert (Hbv := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hin).
    assert (Hp := padd_le m1 (length xsf)).
    assert (Hfresh : forall z, List.In z (fresh_seq m1 (length xsf)) ->
                          (m1 <= z)%positive /\ (z < padd m1 (length xsf))%positive)
      by (intros z Hz; now apply fresh_seq_In).
    assert (Hgx : ~ List.In g xsf) by (intros Hc; apply Hgb; apply Hbv; now right; left).
    assert (Hxix : ~ List.In xi xsf) by (intros Hc; apply Hxib; apply Hbv; now right; left).
    assert (HgB : ~ name_in_fundefs B g) by (intros Hc; apply Hgb; now apply name_in_fundefs_bound_var_fundefs).
    assert (HxiB : ~ name_in_fundefs B xi) by (intros Hc; apply Hxib; now apply name_in_fundefs_bound_var_fundefs).
    assert (Hg'B'' : ~ name_in_fundefs B'' g').
    { intros Hc. destruct (HnB'' _ Hc) as [f' [Hf' Heq]]. destruct (Hnm f' Hf') as [Hne _]. congruence. }
    assert (Hg'x : ~ List.In g' (fresh_seq m1 (length xsf))) by (intros Hc; specialize (Hfresh _ Hc); lia).
    eapply (Hrel j); [ lia | lia | | | | |].
    - (* the conditions *)
      split; [ assumption |]. split; [ eapply invariant_find_def; eassumption |].
      split; [ intros Hc; apply Hgb; apply Hbv; now right; right |].
      split; [ intros Hc; apply Hxib; apply Hbv; now right; right |].
      split; [ rewrite (apply_r_set_lists_not_In _ _ _ _ _ Hs'') by assumption; assumption |].
      split; [| split ].
      + intros z Hz. destruct (in_dec Pos.eq_dec z xsf) as [Hzx | Hzx].
        * specialize (Hfresh _ (apply_r_set_lists_In _ _ _ _ _ Hs'' Hzx)). lia.
        * rewrite (apply_r_set_lists_not_In _ _ _ _ _ Hs'') by assumption.
          eapply occurs_free_in_fun in Hz; [| eassumption ].
          destruct Hz as [z Hz | z Hz]; [ contradiction |]. destruct Hz as [z Hz | z Hz].
          -- specialize (Hnm z Hz). lia.
          -- specialize (Hfv z Hz). lia.
      + intros z Hz Hzg. destruct (in_dec Pos.eq_dec z xsf) as [Hzx | Hzx].
        * intros Heq. specialize (Hfresh _ (apply_r_set_lists_In _ _ _ _ _ Hs'' Hzx)). lia.
        * rewrite (apply_r_set_lists_not_In _ _ _ _ _ Hs'') by assumption.
          eapply occurs_free_in_fun in Hz; [| eassumption ].
          destruct Hz as [z Hz | z Hz]; [ contradiction |]. destruct Hz as [z Hz | z Hz].
          -- apply Hnm. assumption.
          -- now apply Hfv.
      + lia.
    - erewrite <- set_lists_not_In; [| symmetry; eassumption | assumption ].
      rewrite def_funs_neq by assumption. assumption.
    - erewrite <- set_lists_not_In; [| eassumption | assumption ].
      rewrite def_funs_neq by assumption. assumption.
    - erewrite <- set_lists_not_In; [| symmetry; eassumption | assumption ].
      rewrite def_funs_neq by assumption. assumption.
    - (* the environments *)
      intros z [Hz Hzg] w Hget.
      destruct (in_dec Pos.eq_dec z xsf) as [Hzx | Hzx].
      + edestruct (set_lists_corr2 (preord_val cenv PG j)) as [w1 [w2 [Hw1 [Hw2 Hw]]]];
          [ eassumption | apply fresh_seq_NoDup | eassumption | eassumption | symmetry; eassumption
          | eassumption | eassumption |].
        rewrite Hget in Hw1. inv Hw1. eexists. split; eassumption.
      + rewrite (apply_r_set_lists_not_In _ _ _ _ _ Hs'') by assumption.
        erewrite <- set_lists_not_In in Hget; [| symmetry; eassumption | assumption ].
        assert (Hσz : ~ List.In (apply_r σ z) (fresh_seq m1 (length xsf))).
        { intros Hc. specialize (Hfresh _ Hc).
          eapply occurs_free_in_fun in Hz; [| eassumption ].
          destruct Hz as [z Hz | z Hz]; [ contradiction |]. destruct Hz as [z Hz | z Hz].
          - specialize (Hnm z Hz). lia.
          - specialize (Hfv z Hz). lia. }
        erewrite <- set_lists_not_In; [| eassumption | assumption ].
        destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [HzB | HzB].
        * rewrite def_funs_eq in Hget by assumption. inv Hget.
          eexists. rewrite def_funs_eq.
          2:{ apply (proj2 (drop_names _ _ _ _)). now apply fr_fds_names. }
          split; [ reflexivity |].
          eapply IHk; [ assumption | intros; eapply Hrel; lia | lia | assumption | assumption | assumption
                      | assumption | eapply preord_env_P_inj_monotonic; [| eassumption ]; lia | assumption ].
        * rewrite def_funs_neq in Hget by assumption.
          assert (HzfB : occurs_free_fundefs B z).
          { eapply occurs_free_in_fun in Hz; [| eassumption ].
            destruct Hz as [z Hz | z Hz]; [ contradiction |]. destruct Hz as [z Hz | z Hz]; [ contradiction | assumption ]. }
          edestruct Henv as [w2 [Hget2 Hw]]; [ split; eassumption | eassumption |].
          eexists. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
          rewrite def_funs_neq; [ assumption |].
          intros Hc. destruct (HnB'' _ Hc) as [f' [Hf' Heq]]. eapply Hfvn; eassumption.
  Qed.

  Context (Hsetup : forall j vs1 vs2 rho1' rho2',
              j <= K -> length vs1 = n -> nth_error vs1 i = Some vh1 ->
              Forall2 (preord_val cenv PG j) (remove_nth i vs1) vs2 ->
              set_lists xs vs1 (def_funs Bg Bg rhoc rhoc) = Some rho1' ->
              set_lists xs' vs2 (def_funs Bg' Bg' rho2c rho2c) = Some rho2' ->
              exists s0 n0, body'' = drop_arg g' t' i (fst (fr body s0 n0)) /\ copy_pre body s0 n0 /\
                       M.get g rho1' = Some (Vfun rhoc Bg g) /\ M.get g' rho2' = Some (Vfun rho2c Bg' g') /\
                       M.get xi rho1' = Some vh1 /\
                       preord_env_P_inj cenv PG (occurs_free body \\ [set g]) j (apply_r s0) rho1' rho2').

  Lemma g_rel_of_copy j : j <= K -> copy_rel j -> g_rel j.
  Proof.
    intros HjK Hcopy vs1 vs2 rho1' rho2' Hl Hn Hall Hs1 Hs2.
    destruct (Hsetup j vs1 vs2 rho1' rho2' HjK Hl Hn Hall Hs1 Hs2)
      as [s0 [n0 [Hb [Hpre [Hg1 [Hg2 [Hxi Henv]]]]]]].
    rewrite Hb. eapply Hcopy; eassumption.
  Qed.

  Lemma copy_call j rho1 rho2 ys (σ : M.t var) ft :
    (forall j', j' < j -> copy_rel j') -> j <= K ->
    M.get g rho1 = Some (Vfun rhoc Bg g) -> M.get g' rho2 = Some (Vfun rho2c Bg' g') ->
    M.get xi rho1 = Some vh1 ->
    length ys = n -> nth_error ys i = Some xi ->
    (forall z, List.In z (remove_nth i ys) -> preord_var_env cenv PG j rho1 rho2 z (apply_r σ z)) ->
    call_rel cenv G (j - 1) rho1 g ft ys rho2 g' t' (remove_nth i (apply_r_list σ ys)).
  Proof.
    intros Hrel HjK Hg1 Hg2 Hxi Hlys Hnys Hvars rhoc1 B1 f1' xs1 e1 vs1 rho1' Hgf1 Hgl Hfd Hset.
    rewrite Hg1 in Hgf1. inv Hgf1. simpl in Hfd. destruct (M.elt_eq g g); [| congruence ]. inv Hfd.
    assert (Hlv : length vs1 = n) by (rewrite <- Hlys; symmetry; eapply get_list_length_eq; eassumption).
    assert (Hnv : nth_error vs1 i = Some vh1).
    { erewrite <- get_list_nth_error; [ exact Hxi | eassumption | eassumption ]. }
    assert (Hgl1 := get_list_remove_nth _ _ _ i Hgl).
    edestruct (preord_var_env_get_list cenv PG rho1 rho2 j (remove_nth i ys) (remove_nth i (apply_r_list σ ys)))
      as [vs2 [Hgl2 Hall2]]; [ | exact Hgl1 | ].
    { unfold apply_r_list. rewrite <- map_remove_nth.
      apply Forall2_map_in. exact Hvars. }
    destruct (set_lists_length3 (def_funs Bg' Bg' rho2c rho2c) xs' vs2) as [rho2'' Hs2].
    { transitivity (n - 1); [ exact Hlen' |].
      erewrite <- Forall2_length; [| eassumption ]. rewrite remove_nth_length; lia. }
    exists rho2c, Bg', g', xs', body'', vs2, rho2''.
    split; [ assumption | split; [ assumption | split; [ assumption | split; [ assumption |] ] ] ].
    destruct j as [| j]; [ apply preord_exp_zero |].
    eapply g_rel_of_copy; [ lia | eapply Hrel; lia | exact Hlv | exact Hnv | | eassumption | eassumption ].
    eapply Forall2_monotonic; [| eassumption ]. intros. eapply preord_val_monotonic; [ eassumption | lia ].
  Qed.

  Ltac env_mono := eapply preord_env_P_inj_antimon; [ eapply preord_env_P_inj_monotonic; [| eassumption ]; lia |].

  Lemma copy_rel_all j : copy_rel j.
  Proof.
    induction j as [j IHj] using lt_wf_rec1.
    intros e. revert j IHj. induction e using exp_ind'; intros j IHj σ nn rho1 rho2 HjK Hpre Hg1 Hg2 Hxi Henv;
      assert (Hprops := inline_bound_compat cenv G G (le_n G)); destruct Hprops;
      assert (Hpre' := Hpre); destruct Hpre' as [Hun [Hinv [Hgb [Hxib [Hσg [Hlt [Hneq Hg'nn]]]]]]].
    - (* Econstr *)
      inv Hun. rewrite fr_Econstr.
      destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He.
      assert (He' : e' = fst (fr e (@M.set var v nn σ) (nn + 1)%positive)) by (rewrite He; reflexivity).
      cbn [fst]. rewrite drop_Econstr.
      simpl in Hinv. apply andb_prop in Hinv. destruct Hinv as [Hgl Hinv].
      apply negb_true_iff in Hgl. apply mem_false in Hgl.
      eapply preord_exp_constr_compat; [ now eauto | now eauto | | ].
      + unfold apply_r_list. apply Forall2_map_in. intros z Hz. eapply Henv.
        split; [ now constructor | intros Hc; inv Hc; contradiction ].
      + intros j' vs1 vs2 Hj' Hall. try rewrite He'.
        eapply IHe; [ intros; eapply IHj; lia | lia | | | | | ].
        * eapply copy_pre_bind; [ eassumption | assumption | assumption | | now constructor | ].
          -- intros z Hz. now constructor.
          -- intros z Hz Hzv. constructor; [ congruence | assumption ].
        * rewrite M.gso; [ assumption | intros Hc; apply Hgb; subst; now constructor ].
        * rewrite M.gso; [ assumption | lia ].
        * rewrite M.gso; [ assumption | intros Hc; apply Hxib; subst; now constructor ].
        * eapply env_set_fresh.
          -- env_mono. intros z [[Hz Hzg] Hzv].
             split; [ constructor; [ intros Hc; subst; apply Hzv; constructor | assumption ] | assumption ].
          -- rewrite preord_val_eq. split; [ reflexivity | eassumption ].
          -- intros z [Hz Hzg] Hzv. assert (Hl := Hlt z ltac:(constructor; [ congruence | assumption ])). lia.
    - (* Ecase [] *)
      rewrite fr_Ecase, fr_go_nil. cbn [fst]. rewrite drop_Ecase. cbn [List.map].
      eapply preord_exp_case_nil_compat. now eauto.
    - (* Ecase *)
      destruct (invariant_Ecase_cons _ _ _ _ _ _ _ _ Hinv) as [Hvg [Hinve Hinvl]].
      inv Hun.
      rewrite fr_Ecase, fr_go_cons.
      assert (Hn1 := proj1 (proj1 fr_range e σ nn)).
      destruct (fr e σ nn) as [e' n1] eqn:He. simpl in Hn1.
      assert (He' : e' = fst (fr e σ nn)) by (rewrite He; reflexivity).
      assert (Hf := fr_go_fst σ l n1).
      destruct (fr_go σ l n1) as [cl' n2] eqn:Hl. simpl in Hf.
      assert (Hcl' : drop_arg g' t' i (fst (fr (Ecase v l) σ n1)) =
                     Ecase (apply_r σ v) (List.map (fun b => (fst b, drop_arg g' t' i (snd b))) cl')).
      { rewrite fr_Ecase, Hl. reflexivity. }
      cbn [fst]. rewrite drop_Ecase. cbn [List.map fst snd].
      eapply preord_exp_case_cons_compat; [ now eauto | now eauto | now eauto | | | | ].
      + eapply Forall2_fst_trans'; [ exact Hf | eapply Forall2_fst_map ].
      + eapply Henv. split; [ constructor | intros Hc; inv Hc; congruence ].
      + intros j' Hj'. try rewrite He'.
        eapply IHe; [ intros; eapply IHj; lia | lia | | assumption | assumption | assumption | ].
        * eapply copy_pre_sub; [ eassumption | lia | assumption | assumption | | ].
          -- intros z Hz. econstructor; [ eassumption | now left ].
          -- intros z Hz. now eapply Free_Ecase2.
        * env_mono. intros z [Hz Hzg]. split; [ now eapply Free_Ecase2 | assumption ].
      + rewrite <- Hcl'. eapply IHe0; [ exact IHj | assumption | | assumption | assumption | assumption | ].
        * eapply copy_pre_sub; [ eassumption | lia | assumption | assumption | | ].
          -- intros z Hz. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now right.
          -- intros z Hz. now eapply Free_Ecase3.
        * eapply preord_env_P_inj_antimon; [ eassumption |]. intros z [Hz Hzg].
          split; [ now eapply Free_Ecase3 | assumption ].
    - (* Eproj *)
      inv Hun. rewrite fr_Eproj.
      destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He.
      assert (He' : e' = fst (fr e (@M.set var v nn σ) (nn + 1)%positive)) by (rewrite He; reflexivity).
      cbn [fst]. rewrite drop_Eproj.
      simpl in Hinv. apply andb_prop in Hinv. destruct Hinv as [Hgl Hinv].
      apply negb_true_iff, Pos.eqb_neq in Hgl.
      eapply preord_exp_proj_compat; [ now eauto | now eauto | | ].
      + eapply Henv. split; [ constructor | intros Hc; inv Hc; congruence ].
      + intros j' w1 w2 Hj' Hw. try rewrite He'.
        eapply IHe; [ intros; eapply IHj; lia | lia | | | | | ].
        * eapply copy_pre_bind; [ eassumption | assumption | assumption | | now constructor | ].
          -- intros z Hz. now constructor.
          -- intros z Hz Hzv. eapply Free_Eproj2; [ congruence | assumption ].
        * rewrite M.gso; [ assumption | intros Hc; apply Hgb; subst; now constructor ].
        * rewrite M.gso; [ assumption | lia ].
        * rewrite M.gso; [ assumption | intros Hc; apply Hxib; subst; now constructor ].
        * eapply env_set_fresh; [| eassumption |].
          -- env_mono. intros z [[Hz Hzg] Hzv].
             split; [ eapply Free_Eproj2; [ intros Hc; subst; apply Hzv; constructor | assumption ] | assumption ].
          -- intros z [Hz Hzg] Hzv. assert (Hl := Hlt z ltac:(eapply Free_Eproj2; [ congruence | assumption ])). lia.
    - (* Eletapp *)
      inv Hun. rewrite fr_Eletapp.
      destruct (fr e (@M.set var x nn σ) (nn + 1)%positive) as [e' n'] eqn:He.
      assert (He' : e' = fst (fr e (@M.set var x nn σ) (nn + 1)%positive)) by (rewrite He; reflexivity).
      cbn [fst]. rewrite drop_Eletapp.
      simpl in Hinv. apply andb_prop in Hinv. destruct Hinv as [Hgc Hinv].
      apply good_call_spec in Hgc. destruct Hgc as [Hgys Hgf].
      assert (Hcont : forall j' v1 v2, j' < j -> preord_val cenv PG j' v1 v2 ->
                 preord_exp cenv PG PG j' (e, M.set x v1 rho1) (drop_arg g' t' i e', M.set nn v2 rho2)).
      { intros j' v1 v2 Hj' Hv. try rewrite He'.
        eapply IHe; [ intros; eapply IHj; lia | lia | | | | | ].
        - eapply copy_pre_bind; [ eassumption | assumption | assumption | | now constructor | ].
          + intros z Hz. now constructor.
          + intros z Hz Hzv. eapply Free_Eletapp2; [ congruence | assumption ].
        - rewrite M.gso; [ assumption | intros Hc; apply Hgb; subst; now constructor ].
        - rewrite M.gso; [ assumption | lia ].
        - rewrite M.gso; [ assumption | intros Hc; apply Hxib; subst; now constructor ].
        - eapply env_set_fresh; [| eassumption |].
          + env_mono. intros z [[Hz Hzg] Hzv].
            split; [ eapply Free_Eletapp2; [ intros Hc; subst; apply Hzv; constructor | assumption ] | assumption ].
          + intros z [Hz Hzg] Hzv. assert (Hl := Hlt z ltac:(eapply Free_Eletapp2; [ congruence | assumption ])). lia. }
      destruct (Pos.eq_dec f g) as [-> | Hfg].
      + rewrite Hσg, Pos.eqb_refl. destruct (Hgf eq_refl) as [Hlys Hnys].
        eapply letapp_gen; [| exact Hcont ].
        eapply copy_call; [ exact IHj | lia | assumption | assumption | assumption | assumption | assumption | ].
        intros z Hz. eapply Henv.
        split; [ constructor; right; eapply remove_nth_In; eassumption
               | intros Hc; inv Hc; apply Hgys; eapply remove_nth_In; eassumption ].
      + assert (Hσf : apply_r σ f <> g') by (apply Hneq; [ constructor; now left | assumption ]).
        rewrite (proj2 (Pos.eqb_neq _ _) Hσf).
        eapply preord_exp_letapp_compat; [ now eauto | now eauto | now eauto | | | exact Hcont ].
        * eapply Henv. split; [ constructor; now left | intros Hc; inv Hc; congruence ].
        * unfold apply_r_list. apply Forall2_map_in. intros z Hz. eapply Henv.
          split; [ constructor; now right | intros Hc; inv Hc; contradiction ].
    - (* Efun *)
      simpl in Hinv. apply andb_prop in Hinv. destruct Hinv as [HinvB Hinv].
      inv Hun.
      rewrite fr_Efun. destruct (set_lists_fresh_seq (all_fun_name f2) nn σ) as [σ' Hs]. rewrite Hs.
      assert (Hnd := NoDup_names f2 ltac:(assumption)).
      assert (Hmap := map_apply_r_set_lists _ _ _ _ Hnd Hs).
      assert (Hp := padd_le nn (length (all_fun_name f2))).
      assert (Hσ'f : forall f, name_in_fundefs f2 f ->
                          (nn <= apply_r σ' f)%positive /\
                          (apply_r σ' f < padd nn (length (all_fun_name f2)))%positive).
      { intros f Hf. apply fresh_seq_In. eapply apply_r_set_lists_In; [ eassumption |].
        now apply Same_set_all_fun_name. }
      assert (Hσ'o : forall z, ~ name_in_fundefs f2 z -> apply_r σ' z = apply_r σ z).
      { intros z Hz. eapply apply_r_set_lists_not_In; [ eassumption |]. intros Hc. apply Hz.
        now apply Same_set_all_fun_name. }
      assert (Hr1 := proj1 (proj2 fr_range f2 σ' (padd nn (length (all_fun_name f2))))).
      destruct (fr_fds f2 σ' (padd nn (length (all_fun_name f2)))) as [B' n1] eqn:HB. simpl in Hr1.
      assert (HB' : B' = fst (fr_fds f2 σ' (padd nn (length (all_fun_name f2))))) by (rewrite HB; reflexivity).
      destruct (fr e σ' n1) as [e' n2] eqn:He.
      assert (He' : e' = fst (fr e σ' n1)) by (rewrite He; reflexivity).
      cbn [fst]. rewrite drop_Efun.
      assert (HgB : ~ name_in_fundefs f2 g)
        by (intros Hc; apply Hgb; constructor; now apply name_in_fundefs_bound_var_fundefs).
      assert (HxiB : ~ name_in_fundefs f2 xi)
        by (intros Hc; apply Hxib; constructor; now apply name_in_fundefs_bound_var_fundefs).
      assert (HnB'' : forall y, name_in_fundefs (drop_arg_fds g' t' i B') y ->
                           exists f, name_in_fundefs f2 f /\ y = apply_r σ' f).
      { intros y Hy. apply (proj1 (drop_names _ _ _ _)) in Hy. rewrite HB' in Hy. now apply fr_fds_names_inv in Hy. }
      eapply preord_exp_fun_compat; [ now eauto | now eauto | ].
      try rewrite He'. eapply IHe; [ intros; eapply IHj; lia | lia | | | | | ].
      + split; [ assumption |]. split; [ assumption |].
        split; [ intros Hc; apply Hgb; now eapply Bound_Efun2 |].
        split; [ intros Hc; apply Hxib; now eapply Bound_Efun2 |].
        split; [ rewrite Hσ'o; assumption |].
        split; [| split ].
        * intros z Hz. destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hzn | Hzn].
          -- specialize (Hσ'f z Hzn). lia.
          -- rewrite Hσ'o by assumption. specialize (Hlt z ltac:(now eapply Free_Efun1)). lia.
        * intros z Hz Hzg. destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hzn | Hzn].
          -- specialize (Hσ'f z Hzn). lia.
          -- rewrite Hσ'o by assumption. apply Hneq; [ now eapply Free_Efun1 | assumption ].
        * lia.
      + rewrite def_funs_neq by assumption. assumption.
      + rewrite def_funs_neq; [ assumption |]. intros Hc. destruct (HnB'' _ Hc) as [f [Hf Heq]].
        specialize (Hσ'f f Hf). lia.
      + rewrite def_funs_neq by assumption. assumption.
      + intros z [Hz Hzg] w Hget.
        destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hzn | Hzn].
        * rewrite def_funs_eq in Hget by assumption. inv Hget.
          eexists. rewrite def_funs_eq.
          2:{ apply (proj2 (drop_names _ _ _ _)). try rewrite HB'. now apply fr_fds_names. }
          split; [ reflexivity |]. try rewrite HB'.
          eapply copy_clos; [ intros; eapply IHj; lia | lia | | assumption | assumption | assumption | | assumption ].
          -- split; [ assumption |]. split; [ assumption |].
             split; [ intros Hc; apply Hgb; now constructor |]. split; [ intros Hc; apply Hxib; now constructor |].
             split; [ rewrite Hσ'o; assumption |]. split; [ lia |].
             split; [ rewrite Hmap; apply fresh_seq_NoDup |].
             split; [ intros f Hf; specialize (Hσ'f f Hf); split; lia |].
             split.
             ++ intros y Hy.
                assert (Hyn : ~ name_in_fundefs f2 y) by (intros Hc; eapply fun_names_not_free_in_fundefs; eassumption).
                rewrite Hσ'o by assumption.
                split; [ specialize (Hlt y ltac:(now eapply Free_Efun2)); lia
                       | intros Hyg; apply Hneq; [ now eapply Free_Efun2 | assumption ] ].
             ++ intros y f Hy Hf.
                assert (Hyn : ~ name_in_fundefs f2 y) by (intros Hc; eapply fun_names_not_free_in_fundefs; eassumption).
                rewrite Hσ'o by assumption. specialize (Hσ'f f Hf). specialize (Hlt y ltac:(now eapply Free_Efun2)). lia.
          -- intros y [Hy Hyg] w Hgety.
             assert (Hyn : ~ name_in_fundefs f2 y) by (intros Hc; eapply fun_names_not_free_in_fundefs; eassumption).
             rewrite Hσ'o by assumption.
             edestruct (Henv y) as [w2 [Hget2 Hw]]; [ split; [ now eapply Free_Efun2 | eassumption ] | eassumption |].
             eexists. split; [ eassumption | eapply preord_val_monotonic; [ eassumption | lia ] ].
        * rewrite def_funs_neq in Hget by assumption. rewrite Hσ'o by assumption.
          edestruct (Henv z) as [w2 [Hget2 Hw]]; [ split; [ now eapply Free_Efun1 | eassumption ] | eassumption |].
          eexists. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
          rewrite def_funs_neq; [ assumption |].
          intros Hc. destruct (HnB'' _ Hc) as [f [Hf Heq]]. specialize (Hσ'f f Hf).
          specialize (Hlt z ltac:(now eapply Free_Efun1)). lia.
    - (* Eapp *)
      rewrite fr_Eapp. cbn [fst]. rewrite drop_Eapp.
      simpl in Hinv. apply good_call_spec in Hinv. destruct Hinv as [Hgys Hgf].
      destruct (Pos.eq_dec v g) as [-> | Hvg].
      + rewrite Hσg, Pos.eqb_refl. destruct (Hgf eq_refl) as [Hlys Hnys].
        eapply app_gen.
        eapply copy_call; [ exact IHj | lia | assumption | assumption | assumption | assumption | assumption | ].
        intros z Hz. eapply Henv.
        split; [ eapply Free_Eapp2; eapply remove_nth_In; eassumption
               | intros Hc; inv Hc; apply Hgys; eapply remove_nth_In; eassumption ].
      + assert (Hσv : apply_r σ v <> g') by (apply Hneq; [ constructor | assumption ]).
        rewrite (proj2 (Pos.eqb_neq _ _) Hσv).
        eapply preord_exp_app_compat; [ now eauto | now eauto | | ].
        * eapply Henv. split; [ constructor | intros Hc; inv Hc; congruence ].
        * unfold apply_r_list. apply Forall2_map_in. intros z Hz. eapply Henv.
          split; [ now eapply Free_Eapp2 | intros Hc; inv Hc; contradiction ].
    - (* Eprim_val *)
      inv Hun. rewrite fr_Eprim_val.
      destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He.
      assert (He' : e' = fst (fr e (@M.set var v nn σ) (nn + 1)%positive)) by (rewrite He; reflexivity).
      cbn [fst]. rewrite drop_Eprim_val. simpl in Hinv.
      eapply preord_exp_prim_val_compat; [ now eauto | now eauto | ].
      intros j' Hj'. try rewrite He'.
      eapply IHe; [ intros; eapply IHj; lia | lia | | | | | ].
      + eapply copy_pre_bind; [ eassumption | assumption | assumption | | now constructor | ].
        * intros z Hz. now constructor.
        * intros z Hz Hzv. constructor; [ congruence | assumption ].
      + rewrite M.gso; [ assumption | intros Hc; apply Hgb; subst; now constructor ].
      + rewrite M.gso; [ assumption | lia ].
      + rewrite M.gso; [ assumption | intros Hc; apply Hxib; subst; now constructor ].
      + eapply env_set_fresh.
        * env_mono. intros z [[Hz Hzg] Hzv].
          split; [ constructor; [ intros Hc; subst; apply Hzv; constructor | assumption ] | assumption ].
        * rewrite preord_val_eq. reflexivity.
        * intros z [Hz Hzg] Hzv. assert (Hl := Hlt z ltac:(constructor; [ congruence | assumption ])). lia.
    - (* Eprim *)
      rewrite fr_Eprim.
      destruct (fr e (@M.set var v nn σ) (nn + 1)%positive) as [e' n'] eqn:He.
      cbn [fst]. rewrite drop_Eprim.
      simpl in Hinv. apply andb_prop in Hinv. destruct Hinv as [Hgl Hinv].
      apply negb_true_iff in Hgl. apply mem_false in Hgl.
      eapply preord_exp_prim_compat; [ now eauto |].
      unfold apply_r_list. apply Forall2_map_in. intros z Hz. eapply Henv.
      split; [ now constructor | intros Hc; inv Hc; contradiction ].
    - (* Ehalt *)
      rewrite fr_Ehalt. cbn [fst]. rewrite drop_Ehalt.
      simpl in Hinv. apply negb_true_iff, Pos.eqb_neq in Hinv.
      eapply preord_exp_halt_compat; [ now eauto | now eauto | ].
      eapply Henv. split; [ constructor | intros Hc; inv Hc; congruence ].
  Qed.

End Copy.

(** * The pass: fresh names and calls *)

Lemma fresh_next name (cd : comp_data) :
  fst (fresh name cd) = next_var cd /\ next_var (snd (fresh name cd)) = Pos.succ (next_var cd).
Proof. destruct cd. split; reflexivity. Qed.

Lemma fresh_list_spec l (cd : comp_data) :
  length (fst (fresh_list l cd)) = l /\ NoDup (fst (fresh_list l cd)) /\
  (next_var cd <= next_var (snd (fresh_list l cd)))%positive /\
  forall z, List.In z (fst (fresh_list l cd)) ->
       (next_var cd <= z)%positive /\ (z < next_var (snd (fresh_list l cd)))%positive.
Proof.
  revert cd. induction l as [| l IH]; intros cd.
  - simpl. split; [ reflexivity | split; [ constructor | split; [ lia | intros z [] ] ] ].
  - simpl. unfold bind, ret. destruct (fresh_next "a"%bs cd) as [H1 H2].
    destruct (fresh "a"%bs cd) as [x cd1] eqn:Hf. simpl in H1, H2. subst x.
    destruct (IH cd1) as [Hl [Hnd [Hle Hin]]].
    destruct (fresh_list l cd1) as [xs cd2] eqn:Hfl. simpl in *.
    split; [ congruence | split; [| split; [ lia |] ] ].
    + constructor; [| assumption ]. intros Hc. specialize (Hin _ Hc). lia.
    + intros z [<- | Hz]; [ lia | specialize (Hin z Hz); lia ].
Qed.

Lemma fresh_ftag_next a (cd : comp_data) : next_var (snd (fresh_ftag a cd)) = next_var cd.
Proof. destruct cd. reflexivity. Qed.

Lemma pick_spec kn g n body i xs ys i' xi h :
  pick kn g n body i xs ys = Some (i', xi, h) ->
  i <= i' /\ nth_error xs (i' - i) = Some xi /\ nth_error ys (i' - i) = Some h /\ h <> g /\
  invariant g n i' xi body = true.
Proof.
  revert i ys. induction xs as [| x xs IH]; intros i ys Hp; [ discriminate |].
  destruct ys as [| y ys]; [ discriminate |]. simpl in Hp.
  destruct (M.get y kn) as [[] |].
  - destruct (negb (Pos.eqb y g) && invariant g n i x body) eqn:Hc.
    + inv Hp. apply andb_prop in Hc. destruct Hc as [Hc1 Hc2].
      apply negb_true_iff, Pos.eqb_neq in Hc1. rewrite Nat.sub_diag. simpl. auto.
    + destruct (IH (S i) ys Hp) as [Hle [Hx [Hy [Hhg Hinv]]]].
      split; [ lia |]. replace (i' - i) with (S (i' - S i)) by lia. simpl. auto.
  - destruct (IH (S i) ys Hp) as [Hle [Hx [Hy [Hhg Hinv]]]].
    split; [ lia |]. replace (i' - i) with (S (i' - S i)) by lia. simpl. auto.
Qed.

Lemma spec_call_spec bound dm kn g ys cd r cd' :
  spec_call bound dm kn g ys cd = (r, cd') ->
  (next_var cd <= next_var cd')%positive /\
  match r with
  | None => True
  | Some (d, g', t', ys') =>
    exists t0 xs body i xi h xs' m,
      M.get g dm = Some (t0, xs, body) /\ length xs = length ys /\
      nth_error xs i = Some xi /\ nth_error ys i = Some h /\ h <> g /\
      invariant g (length xs) i xi body = true /\
      g' = next_var cd /\ length xs' = length xs - 1 /\ NoDup xs' /\
      (forall z, List.In z xs' -> (Pos.succ (next_var cd) <= z)%positive /\ (z < m)%positive) /\
      (Pos.succ (next_var cd) <= m)%positive /\
      d = Fcons g' t' xs'
                (drop_arg g' t' i
                   (fst (fr body (M.set g g' (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) m)))
                Fnil /\
      ys' = remove_nth i ys /\
      next_var cd' = snd (fr body (M.set g g' (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) m)
  end.
Proof.
  unfold spec_call. destruct (M.get g dm) as [[[t0 xs] body] |] eqn:Hg.
  2:{ unfold ret. intros H. inv H. split; [ lia | exact I ]. }
  destruct (Nat.eqb (length xs) (length ys) && Nat.leb (size body) bound) eqn:Hc.
  2:{ unfold ret. intros H. inv H. split; [ lia | exact I ]. }
  destruct (pick kn g (length xs) body 0 xs ys) as [[[i xi] h] |] eqn:Hp.
  2:{ unfold ret. intros H. inv H. split; [ lia | exact I ]. }
  apply andb_prop in Hc. destruct Hc as [Hc _]. apply Nat.eqb_eq in Hc.
  destruct (pick_spec _ _ _ _ _ _ _ _ _ _ Hp) as [_ [Hxi [Hh [Hhg Hinv]]]]. rewrite Nat.sub_0_r in Hxi, Hh.
  unfold bind, ret. intros H.
  destruct (fresh_next "spec"%bs cd) as [Hf1 Hf2].
  destruct (fresh "spec"%bs cd) as [g' cd1] eqn:Hf. simpl in Hf1, Hf2. subst g'.
  assert (Ht := fresh_ftag_next (N.of_nat (length xs - 1)) cd1).
  destruct (fresh_ftag (N.of_nat (length xs - 1)) cd1) as [t' cd2] eqn:Hft. simpl in Ht.
  destruct (fresh_list_spec (length xs - 1) cd2) as [Hl [Hnd [Hle Hin]]].
  destruct (fresh_list (length xs - 1) cd2) as [xs' cd3] eqn:Hfl. simpl in Hl, Hnd, Hle, Hin.
  match type of H with (let (_, _) := ?X in _) = _ => destruct X as [body' cd4] eqn:Hfr end.
  destruct (freshen_fr body (M.set g (next_var cd) (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) cd3)
    as [cd4' [Hfr' Hn4]].
  rewrite Hfr in Hfr'. inv Hfr'. inv H.
  assert (Hr := proj1 (proj1 fr_range body (M.set g (next_var cd) (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) (next_var cd3))).
  rewrite <- Hn4 in Hr.
  split; [ lia |].
  exists t0, xs, body, i, xi, h, xs', (next_var cd3).
  split; [ reflexivity |]. split; [ assumption |]. split; [ assumption |]. split; [ assumption |].
  split; [ assumption |]. split; [ assumption |]. split; [ reflexivity |]. split; [ assumption |].
  split; [ assumption |]. split; [ intros z Hz; specialize (Hin z Hz); lia |]. split; [ lia |].
  split; [ reflexivity |]. split; [ reflexivity | assumption ].
Qed.

Section Spec.

  Context (bound : nat).

  Definition dm_ext (B : fundefs) (dm : defs) : defs :=
    match B with
    | Fcons g t xs b Fnil => M.set g (t, xs, b) dm
    | _ => dm
    end.

  Lemma spec_Econstr dm kn x c ys k cd :
    spec bound dm kn (Econstr x c ys k) cd = let (k', cd') := spec bound dm kn k cd in (Econstr x c ys k', cd').
  Proof. reflexivity. Qed.

  Lemma spec_Eproj dm kn x c m y k cd :
    spec bound dm kn (Eproj x c m y k) cd = let (k', cd') := spec bound dm kn k cd in (Eproj x c m y k', cd').
  Proof. reflexivity. Qed.

  Lemma spec_Eprim_val dm kn x p k cd :
    spec bound dm kn (Eprim_val x p k) cd = let (k', cd') := spec bound dm kn k cd in (Eprim_val x p k', cd').
  Proof. reflexivity. Qed.

  Lemma spec_Eprim dm kn x p ys k cd :
    spec bound dm kn (Eprim x p ys k) cd = let (k', cd') := spec bound dm kn k cd in (Eprim x p ys k', cd').
  Proof. reflexivity. Qed.

  Lemma spec_Ehalt dm kn x cd : spec bound dm kn (Ehalt x) cd = (Ehalt x, cd).
  Proof. reflexivity. Qed.

  Lemma spec_Efun dm kn B k cd :
    spec bound dm kn (Efun B k) cd =
    let (B', cd1) := spec_fds bound (dm_ext B dm) (add_names B kn) B cd in
    let (k', cd2) := spec bound (dm_ext B dm) (add_names B kn) k cd1 in (Efun B' k', cd2).
  Proof. reflexivity. Qed.

  Lemma spec_Eapp dm kn g t ys cd :
    spec bound dm kn (Eapp g t ys) cd =
    let (r, cd1) := spec_call bound dm kn g ys cd in
    match r with
    | Some (d, g', t', ys') => (Efun d (Eapp g' t' ys'), cd1)
    | None => (Eapp g t ys, cd1)
    end.
  Proof.
    simpl. unfold bind, ret.
    destruct (spec_call bound dm kn g ys cd) as [[[[[d g'] t'] ys'] |] cd1]; reflexivity.
  Qed.

  Lemma spec_Eletapp dm kn x g t ys k cd :
    spec bound dm kn (Eletapp x g t ys k) cd =
    let (k', cd1) := spec bound dm kn k cd in
    let (r, cd2) := spec_call bound dm kn g ys cd1 in
    match r with
    | Some (d, g', t', ys') => (Efun d (Eletapp x g' t' ys' k'), cd2)
    | None => (Eletapp x g t ys k', cd2)
    end.
  Proof.
    simpl. unfold bind, ret. destruct (spec bound dm kn k cd) as [k' cd1].
    destruct (spec_call bound dm kn g ys cd1) as [[[[[d g'] t'] ys'] |] cd2]; reflexivity.
  Qed.

  Lemma spec_Ecase_cons dm kn x c e l cd e' cd1 l' cd2 :
    spec bound dm kn e cd = (e', cd1) ->
    spec bound dm kn (Ecase x l) cd1 = (Ecase x l', cd2) ->
    spec bound dm kn (Ecase x ((c, e) :: l)) cd = (Ecase x ((c, e') :: l'), cd2).
  Proof.
    intros H1 H2. simpl in *. unfold bind, ret in *. rewrite H1.
    match type of H2 with (let (_, _) := ?X in _) = _ => destruct X eqn:Hgo end.
    inv H2. reflexivity.
  Qed.

  Lemma spec_Ecase_shape dm kn x l cd :
    exists l' cd', spec bound dm kn (Ecase x l) cd = (Ecase x l', cd') /\
              Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') l l'.
  Proof.
    revert cd. induction l as [| [c e] l IH]; intros cd.
    - exists [], cd. split; [ reflexivity | constructor ].
    - destruct (spec bound dm kn e cd) as [e' cd1] eqn:He. destruct (IH cd1) as [l' [cd2 [Hl Hall]]].
      exists ((c, e') :: l'), cd2. split; [ eapply spec_Ecase_cons; eassumption | now constructor ].
  Qed.

  Lemma spec_fds_Fcons dm kn f t xs e B cd :
    spec_fds bound dm kn (Fcons f t xs e B) cd =
    let (e', cd1) := spec bound dm kn e cd in
    let (B', cd2) := spec_fds bound dm kn B cd1 in (Fcons f t xs e' B', cd2).
  Proof. reflexivity. Qed.

  Lemma spec_next :
    (forall e dm kn cd, (next_var cd <= next_var (snd (spec bound dm kn e cd)))%positive) /\
    (forall B dm kn cd, (next_var cd <= next_var (snd (spec_fds bound dm kn B cd)))%positive).
  Proof.
    exp_defs_induction IHe IHl IHB; intros dm kn cd.
    - rewrite spec_Econstr. specialize (IHe dm kn cd). destruct (spec bound dm kn e cd). simpl in *. lia.
    - simpl. lia.
    - destruct (spec bound dm kn e cd) as [e' cd1] eqn:He. specialize (IHe dm kn cd). rewrite He in IHe.
      destruct (spec_Ecase_shape dm kn v l cd1) as [l' [cd2 [Hl _]]].
      specialize (IHl dm kn cd1). rewrite Hl in IHl.
      rewrite (spec_Ecase_cons _ _ _ _ _ _ _ _ _ _ _ He Hl). simpl in *. lia.
    - rewrite spec_Eproj. specialize (IHe dm kn cd). destruct (spec bound dm kn e cd). simpl in *. lia.
    - rewrite spec_Eletapp. specialize (IHe dm kn cd). destruct (spec bound dm kn e cd) as [k' cd1]. simpl in IHe.
      destruct (spec_call bound dm kn f ys cd1) as [r cd2] eqn:Hc. apply spec_call_spec in Hc. destruct Hc as [Hc _].
      destruct r as [[[[d g'] t'] ys'] |]; simpl; lia.
    - rewrite spec_Efun. specialize (IHB (dm_ext f2 dm) (add_names f2 kn) cd).
      destruct (spec_fds bound (dm_ext f2 dm) (add_names f2 kn) f2 cd) as [B' cd1]. simpl in IHB.
      specialize (IHe (dm_ext f2 dm) (add_names f2 kn) cd1).
      destruct (spec bound (dm_ext f2 dm) (add_names f2 kn) e cd1). simpl in *. lia.
    - rewrite spec_Eapp. destruct (spec_call bound dm kn v l cd) as [r cd1] eqn:Hc.
      apply spec_call_spec in Hc. destruct Hc as [Hc _].
      destruct r as [[[[d g'] t'] ys'] |]; simpl; lia.
    - rewrite spec_Eprim_val. specialize (IHe dm kn cd). destruct (spec bound dm kn e cd). simpl in *. lia.
    - rewrite spec_Eprim. specialize (IHe dm kn cd). destruct (spec bound dm kn e cd). simpl in *. lia.
    - simpl. lia.
    - rewrite spec_fds_Fcons. specialize (IHe dm kn cd). destruct (spec bound dm kn e cd) as [e' cd1]. simpl in IHe.
      specialize (IHB dm kn cd1). destruct (spec_fds bound dm kn f5 cd1). simpl in *. lia.
    - simpl. lia.
  Qed.

  Lemma spec_next_exp e dm kn cd e' cd' :
    spec bound dm kn e cd = (e', cd') -> (next_var cd <= next_var cd')%positive.
  Proof. intros H. assert (Hn := proj1 spec_next e dm kn cd). rewrite H in Hn. exact Hn. Qed.

  Lemma spec_next_fds B dm kn cd B' cd' :
    spec_fds bound dm kn B cd = (B', cd') -> (next_var cd <= next_var cd')%positive.
  Proof. intros H. assert (Hn := proj2 spec_next B dm kn cd). rewrite H in Hn. exact Hn. Qed.

  Definition frange (a b : positive) : Ensemble var := fun z => (a <= z)%positive /\ (z < b)%positive.

  Definition fvdm (dm : defs) : Ensemble var :=
    fun z => exists g t xs b, M.get g dm = Some (t, xs, b) /\ occurs_free b z /\ z <> g /\ ~ List.In z xs.

  Definition dm_ub (dm : defs) :=
    forall g t xs b, M.get g dm = Some (t, xs, b) -> unique_bindings b /\ NoDup xs.

  (* The definition made at a specialized call *)
  Lemma spec_call_bv dm kn g ys cd d g' t' ys' cd' z :
    spec_call bound dm kn g ys cd = (Some (d, g', t', ys'), cd') ->
    bound_var_fundefs d z -> frange (next_var cd) (next_var cd') z.
  Proof.
    intros Hc Hz. apply spec_call_spec in Hc. destruct Hc as [Hle Hc].
    destruct Hc as [t0 [xs [body [i [xi [h [xs' [m [Hg [Hl [Hxi [Hh [Hhg [Hinv [-> [Hl' [Hnd [Hxs' [Hm [-> [-> Hn]]]]]]]]]]]]]]]]]]]]].
    set (s := M.set g (next_var cd) (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) in *.
    assert (Hr := proj1 fr_range body s m). rewrite <- Hn in Hr. destruct Hr as [Hr1 Hr2].
    unfold frange. inv Hz.
    - match goal with H : Ensembles.In _ (_ :|: _) z |- _ => destruct H as [z Hz | z Hz] end.
      + inv Hz. split; lia.
      + specialize (Hxs' z Hz). split; lia.
    - match goal with H : bound_var_fundefs Fnil z |- _ => inv H end.
    - match goal with H : bound_var (drop_arg _ _ _ _) z |- _ => apply drop_bv_incl in H; specialize (Hr2 z H) end.
      lia.
  Qed.

  Lemma spec_call_fv dm kn g ys cd d g' t' ys' cd' z :
    spec_call bound dm kn g ys cd = (Some (d, g', t', ys'), cd') ->
    (forall g0 t0 xs b, M.get g0 dm = Some (t0, xs, b) -> NoDup xs) ->
    occurs_free_fundefs d z -> z <> g' -> ~ List.In z ys' ->
    List.In z ys \/ fvdm dm z.
  Proof.
    intros Hc Hnd Hz Hzg Hzy. apply spec_call_spec in Hc. destruct Hc as [Hle Hc].
    destruct Hc as [t0 [xs [body [i [xi [h [xs' [m [Hg [Hl [Hxi [Hh [Hhg [Hinv [-> [Hl' [Hndx [Hxs' [Hm [-> [-> Hn]]]]]]]]]]]]]]]]]]]]].
    specialize (Hnd _ _ _ _ Hg).
    inv Hz; [| match goal with H : occurs_free_fundefs Fnil z |- _ => inv H end ].
    match goal with H : occurs_free (drop_arg _ _ _ _) z |- _ => apply (proj1 (drop_fv _ _ _)) in H; rename H into Hz end.
    destruct (proj1 fr_fv _ _ _ _ Hz) as [y [Hy ->]].
    rewrite apply_r_set in *. destruct (Pos.eq_dec y g) as [-> | Hyg]; [ congruence |].
    rewrite apply_r_set in *. destruct (Pos.eq_dec y xi) as [-> | Hyx].
    - left. eapply nth_error_In. eassumption.
    - destruct (in_dec Pos.eq_dec y (remove_nth i xs)) as [Hin | Hnin].
      + exfalso. match goal with H : ~ List.In _ xs' |- _ => apply H end.
        eapply apply_r_set_list_In; [ now apply NoDup_remove_nth | | assumption ].
        rewrite remove_nth_length; [ symmetry; exact Hl' |]. eapply nth_error_Some. congruence.
      + rewrite apply_r_set_list_not_In in * by assumption. unfold apply_r in *. rewrite M.gempty in *.
        right. exists g, t0, xs, body. split; [ assumption | split; [ assumption | split; [ assumption |] ] ].
        intros Hc. apply Hnin. eapply In_remove_nth; eassumption.
  Qed.

  Lemma frange_mon a b a' b' z : frange a b z -> (a' <= a)%positive -> (b <= b')%positive -> frange a' b' z.
  Proof. unfold frange. intros [H1 H2] H3 H4. split; lia. Qed.

  Lemma spec_bv :
    (forall e dm kn cd e' cd', spec bound dm kn e cd = (e', cd') ->
       forall z, bound_var e' z -> bound_var e z \/ frange (next_var cd) (next_var cd') z) /\
    (forall B dm kn cd B' cd', spec_fds bound dm kn B cd = (B', cd') ->
       forall z, bound_var_fundefs B' z -> bound_var_fundefs B z \/ frange (next_var cd) (next_var cd') z).
  Proof.
    exp_defs_induction IHe IHl IHB; intros dm kn cd e'0 cd'0 Heq z Hz.
    - rewrite spec_Econstr in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq.
      inv Hz; [ left; now constructor |].
      destruct (IHe _ _ _ _ _ Hk z) as [Hb | Hr]; [ assumption | left; now constructor | now right ].
    - simpl in Heq. inv Heq. now left.
    - destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_Ecase_shape dm kn v l cd1) as [l' [cd2 [Hl _]]].
      rewrite (spec_Ecase_cons _ _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ He). assert (Hn2 := spec_next_exp _ _ _ _ _ _ Hl).
      apply (proj1 (bound_var_Ecase_cons _ _ _ _)) in Hz. destruct Hz as [z Hz | z Hz].
      + destruct (IHe _ _ _ _ _ He z Hz) as [Hb | Hr].
        * left. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now left.
        * right. eapply frange_mon; [ eassumption | lia | lia ].
      + destruct (IHl _ _ _ _ _ Hl z Hz) as [Hb | Hr].
        * left. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now right.
        * right. eapply frange_mon; [ eassumption | lia | lia ].
    - rewrite spec_Eproj in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq.
      inv Hz; [ left; now constructor |].
      destruct (IHe _ _ _ _ _ Hk z) as [Hb | Hr]; [ assumption | left; now constructor | now right ].
    - rewrite spec_Eletapp in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ Hk).
      destruct (spec_call bound dm kn f ys cd1) as [r cd2] eqn:Hc.
      assert (Hn2 := proj1 (spec_call_spec _ _ _ _ _ _ _ _ Hc)).
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + inv Hz.
        * right. eapply frange_mon; [ eapply spec_call_bv; eassumption | lia | lia ].
        * match goal with H : bound_var (Eletapp _ _ _ _ _) z |- _ => inv H end; [ left; now constructor |].
          destruct (IHe _ _ _ _ _ Hk z) as [Hb | Hr]; [ assumption | left; now constructor |].
          right. eapply frange_mon; [ eassumption | lia | lia ].
      + inv Hz; [ left; now constructor |].
        destruct (IHe _ _ _ _ _ Hk z) as [Hb | Hr]; [ assumption | left; now constructor |].
        right. eapply frange_mon; [ eassumption | lia | lia ].
    - rewrite spec_Efun in Heq.
      destruct (spec_fds bound (dm_ext f2 dm) (add_names f2 kn) f2 cd) as [B' cd1] eqn:HB.
      destruct (spec bound (dm_ext f2 dm) (add_names f2 kn) e cd1) as [k' cd2] eqn:Hk. inv Heq.
      assert (Hn1 := spec_next_fds _ _ _ _ _ _ HB). assert (Hn2 := spec_next_exp _ _ _ _ _ _ Hk).
      inv Hz.
      + destruct (IHB _ _ _ _ _ HB z) as [Hb | Hr]; [ assumption | left; now constructor |].
        right. eapply frange_mon; [ eassumption | lia | lia ].
      + destruct (IHe _ _ _ _ _ Hk z) as [Hb | Hr]; [ assumption | left; now eapply Bound_Efun2 |].
        right. eapply frange_mon; [ eassumption | lia | lia ].
    - rewrite spec_Eapp in Heq. destruct (spec_call bound dm kn v l cd) as [r cd1] eqn:Hc.
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + inv Hz; [| match goal with H : bound_var (Eapp _ _ _) z |- _ => inv H end ].
        right. eapply spec_call_bv; eassumption.
      + inv Hz.
    - rewrite spec_Eprim_val in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq.
      inv Hz; [ left; now constructor |].
      destruct (IHe _ _ _ _ _ Hk z) as [Hb | Hr]; [ assumption | left; now constructor | now right ].
    - rewrite spec_Eprim in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq.
      inv Hz; [ left; now constructor |].
      destruct (IHe _ _ _ _ _ Hk z) as [Hb | Hr]; [ assumption | left; now constructor | now right ].
    - rewrite spec_Ehalt in Heq. inv Heq. inv Hz.
    - rewrite spec_fds_Fcons in Heq. destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_fds bound dm kn f5 cd1) as [B1 cd2] eqn:HB. inv Heq.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ He). assert (Hn2 := spec_next_fds _ _ _ _ _ _ HB).
      inv Hz.
      + left. now constructor.
      + destruct (IHB _ _ _ _ _ HB z) as [Hb | Hr]; [ assumption | left; now constructor |].
        right. eapply frange_mon; [ eassumption | lia | lia ].
      + destruct (IHe _ _ _ _ _ He z) as [Hb | Hr]; [ assumption | left; now eapply Bound_Fcons3 |].
        right. eapply frange_mon; [ eassumption | lia | lia ].
    - simpl in Heq. inv Heq. now left.
  Qed.

  Lemma spec_fds_names B dm kn cd B' cd' :
    spec_fds bound dm kn B cd = (B', cd') -> forall z, name_in_fundefs B' z <-> name_in_fundefs B z.
  Proof.
    revert cd B' cd'. induction B as [f t xs e B IH |]; intros cd B'0 cd'0 Heq z.
    - rewrite spec_fds_Fcons in Heq. destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_fds bound dm kn B cd1) as [B1 cd2] eqn:HB. inv Heq. simpl.
      specialize (IH _ _ _ HB z). split; intros Hz; (destruct Hz as [z Hz | z Hz]; [ now left | right; now apply IH ]).
    - simpl in Heq. inv Heq. reflexivity.
  Qed.

  Lemma fvdm_ext B dm z : fvdm (dm_ext B dm) z -> fvdm dm z \/ occurs_free_fundefs B z.
  Proof.
    unfold dm_ext. destruct B as [g t xs b [|] |]; try (intros; now left).
    intros [g0 [t0 [xs0 [b0 [Hg [Hb [Hzg Hzx]]]]]]].
    destruct (Pos.eq_dec g0 g) as [-> | Hneq].
    - rewrite M.gss in Hg. inv Hg. right. eapply Free_Fcons1; [ assumption | assumption | intros Hc; inv Hc | assumption ].
    - rewrite M.gso in Hg by assumption. left. exists g0, t0, xs0, b0. auto.
  Qed.

  Lemma dm_ext_get B dm g t xs b :
    M.get g (dm_ext B dm) = Some (t, xs, b) ->
    M.get g dm = Some (t, xs, b) \/ (B = Fcons g t xs b Fnil).
  Proof.
    unfold dm_ext. destruct B as [g0 t0 xs0 b0 [|] |]; try (intros; now left).
    destruct (Pos.eq_dec g g0) as [-> | Hneq].
    - rewrite M.gss. intros H. inv H. now right.
    - rewrite M.gso by assumption. now left.
  Qed.

  Lemma spec_fv :
    (forall e dm kn cd e' cd', spec bound dm kn e cd = (e', cd') -> unique_bindings e ->
       (forall g t xs b, M.get g dm = Some (t, xs, b) -> NoDup xs) ->
       forall z, occurs_free e' z -> occurs_free e z \/ fvdm dm z) /\
    (forall B dm kn cd B' cd', spec_fds bound dm kn B cd = (B', cd') -> unique_bindings_fundefs B ->
       (forall g t xs b, M.get g dm = Some (t, xs, b) -> NoDup xs) ->
       forall z, occurs_free_fundefs B' z -> occurs_free_fundefs B z \/ fvdm dm z).
  Proof.
    exp_defs_induction IHe IHl IHB; intros dm kn cd e'0 cd'0 Heq Hun Hnd z Hz.
    - rewrite spec_Econstr in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      inv Hz; [ left; now constructor |].
      destruct (IHe _ _ _ _ _ Hk ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | left; now constructor | now right ].
    - simpl in Heq. inv Heq. now left.
    - destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_Ecase_shape dm kn v l cd1) as [l' [cd2 [Hl _]]].
      rewrite (spec_Ecase_cons _ _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq. inv Hun.
      inv Hz.
      + left. constructor.
      + destruct (IHe _ _ _ _ _ He ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | left; now eapply Free_Ecase2 | now right ].
      + destruct (IHl _ _ _ _ _ Hl ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | left; now eapply Free_Ecase3 | now right ].
    - rewrite spec_Eproj in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      inv Hz; [ left; now constructor |].
      destruct (IHe _ _ _ _ _ Hk ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | left; now eapply Free_Eproj2 | now right ].
    - rewrite spec_Eletapp in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Hun.
      destruct (spec_call bound dm kn f ys cd1) as [r cd2] eqn:Hc.
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + assert (Hys' : forall z, List.In z ys' -> List.In z ys).
        { intros w Hw. destruct (spec_call_spec _ _ _ _ _ _ _ _ Hc) as [_ Hs].
          destruct Hs as [t0 [xs [body [i [xi [h [xs' [m [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [-> _]]]]]]]]]]]]]]]]]]]]].
          eapply remove_nth_In; eassumption. }
        assert (Hg' : name_in_fundefs d g').
        { destruct (spec_call_spec _ _ _ _ _ _ _ _ Hc) as [_ Hs].
          destruct Hs as [t0 [xs [body [i [xi [h [xs' [m [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [-> _]]]]]]]]]]]]]]]]]]]].
          now left. }
        inv Hz.
        * match goal with H : occurs_free (Eletapp _ _ _ _ _) z |- _ => inv H end.
          -- match goal with H : List.In z (_ :: _) |- _ => destruct H as [Heqz | Hin] end.
             ++ subst. contradiction.
             ++ left. constructor. right. now apply Hys'.
          -- destruct (IHe _ _ _ _ _ Hk ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | | now right ].
             left. eapply Free_Eletapp2; eassumption.
        * destruct (in_dec Pos.eq_dec z ys') as [Hin | Hnin].
          -- left. constructor. right. now apply Hys'.
          -- assert (Hzg : z <> g').
             { intros ->. eapply fun_names_not_free_in_fundefs; eassumption. }
             destruct (spec_call_fv _ _ _ _ _ _ _ _ _ _ _ Hc Hnd ltac:(eassumption) Hzg Hnin) as [Hy | Hf];
               [ left; constructor; now right | now right ].
      + inv Hz; [ left; now constructor |].
        destruct (IHe _ _ _ _ _ Hk ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | | now right ].
        left. eapply Free_Eletapp2; eassumption.
    - rewrite spec_Efun in Heq.
      destruct (spec_fds bound (dm_ext f2 dm) (add_names f2 kn) f2 cd) as [B' cd1] eqn:HB.
      destruct (spec bound (dm_ext f2 dm) (add_names f2 kn) e cd1) as [k' cd2] eqn:Hk. inv Heq. inv Hun.
      assert (Hnd' : forall g t xs b, M.get g (dm_ext f2 dm) = Some (t, xs, b) -> NoDup xs).
      { intros g t xs b Hg. destruct (dm_ext_get _ _ _ _ _ _ Hg) as [Hg' | ->]; [ eauto |].
        match goal with H : unique_bindings_fundefs (Fcons _ _ _ _ _) |- _ => inv H end. assumption. }
      inv Hz.
      + destruct (IHe _ _ _ _ _ Hk ltac:(assumption) Hnd' z) as [Hf | Hf]; [ assumption | | ].
        * left. eapply Free_Efun1; [| assumption ]. intros Hc. apply (proj2 (spec_fds_names _ _ _ _ _ _ HB z)) in Hc.
          contradiction.
        * destruct (fvdm_ext _ _ _ Hf) as [Hf' | Hf']; [ now right | left; now eapply Free_Efun2 ].
      + destruct (IHB _ _ _ _ _ HB ltac:(assumption) Hnd' z) as [Hf | Hf]; [ assumption | left; now eapply Free_Efun2 |].
        destruct (fvdm_ext _ _ _ Hf) as [Hf' | Hf']; [ now right | left; now eapply Free_Efun2 ].
    - rewrite spec_Eapp in Heq. destruct (spec_call bound dm kn v l cd) as [r cd1] eqn:Hc.
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + assert (Hys' : forall z, List.In z ys' -> List.In z l).
        { intros w Hw. destruct (spec_call_spec _ _ _ _ _ _ _ _ Hc) as [_ Hs].
          destruct Hs as [t0 [xs [body [i [xi [h [xs' [m [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [-> _]]]]]]]]]]]]]]]]]]]]].
          eapply remove_nth_In; eassumption. }
        assert (Hg' : name_in_fundefs d g').
        { destruct (spec_call_spec _ _ _ _ _ _ _ _ Hc) as [_ Hs].
          destruct Hs as [t0 [xs [body [i [xi [h [xs' [m [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [-> _]]]]]]]]]]]]]]]]]]]].
          now left. }
        inv Hz.
        * match goal with H : occurs_free (Eapp _ _ _) z |- _ => inv H end; [ contradiction |].
          left. eapply Free_Eapp2. now apply Hys'.
        * destruct (in_dec Pos.eq_dec z ys') as [Hin | Hnin].
          -- left. eapply Free_Eapp2. now apply Hys'.
          -- assert (Hzg : z <> g').
             { intros ->. eapply fun_names_not_free_in_fundefs; eassumption. }
             destruct (spec_call_fv _ _ _ _ _ _ _ _ _ _ _ Hc Hnd ltac:(eassumption) Hzg Hnin) as [Hy | Hf];
               [ left; now eapply Free_Eapp2 | now right ].
      + now left.
    - rewrite spec_Eprim_val in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      inv Hz.
      destruct (IHe _ _ _ _ _ Hk ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | left; now constructor | now right ].
    - rewrite spec_Eprim in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      inv Hz; [ left; now constructor |].
      destruct (IHe _ _ _ _ _ Hk ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | left; now eapply Free_Eprim2 | now right ].
    - rewrite spec_Ehalt in Heq. inv Heq. now left.
    - rewrite spec_fds_Fcons in Heq. destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_fds bound dm kn f5 cd1) as [B1 cd2] eqn:HB. inv Heq. inv Hun.
      inv Hz.
      + destruct (IHe _ _ _ _ _ He ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | | now right ].
        left. eapply Free_Fcons1; [ assumption | assumption | | assumption ].
        intros Hc. apply (proj2 (spec_fds_names _ _ _ _ _ _ HB z)) in Hc. contradiction.
      + destruct (IHB _ _ _ _ _ HB ltac:(assumption) Hnd z) as [Hf | Hf]; [ assumption | | now right ].
        left. eapply Free_Fcons2; eassumption.
    - simpl in Heq. inv Heq. now left.
  Qed.

  Lemma spec_call_ub dm kn g ys cd d g' t' ys' cd' :
    spec_call bound dm kn g ys cd = (Some (d, g', t', ys'), cd') -> dm_ub dm -> unique_bindings_fundefs d.
  Proof.
    intros Hc Hdm. apply spec_call_spec in Hc. destruct Hc as [Hle Hc].
    destruct Hc as [t0 [xs [body [i [xi [h [xs' [m [Hg [Hl [Hxi [Hh [Hhg [Hinv [-> [Hl' [Hnd [Hxs' [Hm [-> [-> Hn]]]]]]]]]]]]]]]]]]]]].
    destruct (Hdm _ _ _ _ Hg) as [Hub Hndx].
    set (s := M.set g (next_var cd) (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) in *.
    assert (Hr := proj1 fr_range body s m). destruct Hr as [Hr1 Hr2].
    assert (Hbv : forall z, bound_var (drop_arg (next_var cd) t' i (fst (fr body s m))) z -> (m <= z)%positive).
    { intros z Hz. apply drop_bv_incl in Hz. specialize (Hr2 z Hz). lia. }
    constructor.
    - intros Hc. specialize (Hbv _ Hc). lia.
    - intros Hc. inv Hc.
    - constructor. intros z0 [z Hz1 Hz2]. specialize (Hbv _ Hz1). specialize (Hxs' _ Hz2). lia.
    - constructor. intros z0 [z Hz1 Hz2]. inv Hz1.
    - constructor. intros z0 [z Hz1 Hz2]. inv Hz2.
    - intros Hc. specialize (Hxs' _ Hc). lia.
    - assumption.
    - eapply (proj1 (drop_ub _ _ _)). eapply (proj1 fr_ub). assumption.
    - constructor.
  Qed.

  Lemma spec_ub :
    (forall e dm kn cd e' cd', spec bound dm kn e cd = (e', cd') -> unique_bindings e -> dm_ub dm ->
       (forall z, bound_var e z -> (z < next_var cd)%positive) -> unique_bindings e') /\
    (forall B dm kn cd B' cd', spec_fds bound dm kn B cd = (B', cd') -> unique_bindings_fundefs B -> dm_ub dm ->
       (forall z, bound_var_fundefs B z -> (z < next_var cd)%positive) -> unique_bindings_fundefs B').
  Proof.
    exp_defs_induction IHe IHl IHB; intros dm kn cd e'0 cd'0 Heq Hun Hdm Hlt.
    - rewrite spec_Econstr in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      constructor.
      + intros Hb. destruct (proj1 spec_bv _ _ _ _ _ _ Hk _ Hb) as [Hb' | [Hr _]]; [ contradiction |].
        assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; now constructor). lia.
      + eapply IHe; [ eassumption | assumption | assumption | intros; eapply Hlt; now constructor ].
    - simpl in Heq. inv Heq. assumption.
    - destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_Ecase_shape dm kn v l cd1) as [l' [cd2 [Hl _]]].
      rewrite (spec_Ecase_cons _ _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ He).
      inv Hun. match goal with H : Disjoint _ (bound_var e) (bound_var (Ecase v l)) |- _ => rename H into Hdis end.
      assert (Hlte : forall z, bound_var e z -> (z < next_var cd)%positive).
      { intros z Hz. eapply Hlt. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now left. }
      assert (Hltl : forall z, bound_var (Ecase v l) z -> (z < next_var cd)%positive).
      { intros z Hz. eapply Hlt. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now right. }
      eapply UBound_Ecase2.
      + eapply IHl; [ eassumption | assumption | assumption | intros z Hz; specialize (Hltl _ Hz); lia ].
      + eapply IHe; eassumption.
      + constructor. intros z0 [z Hz1 Hz2].
        destruct (proj1 spec_bv _ _ _ _ _ _ He _ Hz1) as [Hb1 | [Hle1 Hlt1]];
          destruct (proj1 spec_bv _ _ _ _ _ _ Hl _ Hz2) as [Hb2 | [Hle2 Hlt2]].
        * eapply Hdis. constructor; eassumption.
        * specialize (Hlte _ Hb1). lia.
        * specialize (Hltl _ Hb2). lia.
        * lia.
    - rewrite spec_Eproj in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      constructor.
      + intros Hb. destruct (proj1 spec_bv _ _ _ _ _ _ Hk _ Hb) as [Hb' | [Hr _]]; [ contradiction |].
        assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; now constructor). lia.
      + eapply IHe; [ eassumption | assumption | assumption | intros; eapply Hlt; now constructor ].
    - rewrite spec_Eletapp in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Hun.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ Hk).
      assert (Hx : (x < next_var cd)%positive) by (eapply Hlt; now constructor).
      assert (Hu : unique_bindings (Eletapp x f ft ys k')).
      { constructor.
        - intros Hb. destruct (proj1 spec_bv _ _ _ _ _ _ Hk _ Hb) as [Hb' | [Hr _]]; [ contradiction | lia ].
        - eapply IHe; [ eassumption | assumption | assumption | intros; eapply Hlt; now constructor ]. }
      destruct (spec_call bound dm kn f ys cd1) as [r cd2] eqn:Hc.
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + inv Hu. constructor.
        * constructor; assumption.
        * eapply spec_call_ub; eassumption.
        * constructor. intros z0 [z Hz1 Hz2]. destruct (spec_call_bv _ _ _ _ _ _ _ _ _ _ _ Hc Hz2) as [Hr1 Hr2].
          inv Hz1; [ lia |].
          destruct (proj1 spec_bv _ _ _ _ _ _ Hk z) as [Hb | [_ Hr]]; [ assumption | | lia ].
          assert (Hz : (z < next_var cd)%positive) by (eapply Hlt; now constructor). lia.
      + assumption.
    - rewrite spec_Efun in Heq.
      destruct (spec_fds bound (dm_ext f2 dm) (add_names f2 kn) f2 cd) as [B' cd1] eqn:HB.
      destruct (spec bound (dm_ext f2 dm) (add_names f2 kn) e cd1) as [k' cd2] eqn:Hk. inv Heq.
      assert (Hn1 := spec_next_fds _ _ _ _ _ _ HB).
      inv Hun. match goal with H : Disjoint _ (bound_var e) (bound_var_fundefs f2) |- _ => rename H into Hdis end.
      assert (Hdm' : dm_ub (dm_ext f2 dm)).
      { intros g t xs b Hg. destruct (dm_ext_get _ _ _ _ _ _ Hg) as [Hg' | ->]; [ eauto |].
        match goal with H : unique_bindings_fundefs (Fcons _ _ _ _ _) |- _ => inv H end. split; assumption. }
      assert (Hlte : forall z, bound_var e z -> (z < next_var cd)%positive) by (intros; eapply Hlt; now eapply Bound_Efun2).
      assert (HltB : forall z, bound_var_fundefs f2 z -> (z < next_var cd)%positive) by (intros; eapply Hlt; now constructor).
      constructor.
      + eapply IHe; [ eassumption | assumption | assumption | intros z Hz; specialize (Hlte _ Hz); lia ].
      + eapply IHB; eassumption.
      + constructor. intros z0 [z Hz1 Hz2].
        destruct (proj1 spec_bv _ _ _ _ _ _ Hk _ Hz1) as [Hb1 | [Hle1 Hlt1]];
          destruct (proj2 spec_bv _ _ _ _ _ _ HB _ Hz2) as [Hb2 | [Hle2 Hlt2]].
        * eapply Hdis. constructor; eassumption.
        * specialize (Hlte _ Hb1). lia.
        * specialize (HltB _ Hb2). lia.
        * lia.
    - rewrite spec_Eapp in Heq. destruct (spec_call bound dm kn v l cd) as [r cd1] eqn:Hc.
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + constructor; [ constructor | eapply spec_call_ub; eassumption |].
        constructor. intros z0 [z Hz1 Hz2]. inv Hz1.
      + assumption.
    - rewrite spec_Eprim_val in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      constructor.
      + intros Hb. destruct (proj1 spec_bv _ _ _ _ _ _ Hk _ Hb) as [Hb' | [Hr _]]; [ contradiction |].
        assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; now constructor). lia.
      + eapply IHe; [ eassumption | assumption | assumption | intros; eapply Hlt; now constructor ].
    - rewrite spec_Eprim in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      constructor.
      + intros Hb. destruct (proj1 spec_bv _ _ _ _ _ _ Hk _ Hb) as [Hb' | [Hr _]]; [ contradiction |].
        assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; now constructor). lia.
      + eapply IHe; [ eassumption | assumption | assumption | intros; eapply Hlt; now constructor ].
    - rewrite spec_Ehalt in Heq. inv Heq. assumption.
    - rewrite spec_fds_Fcons in Heq. destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_fds bound dm kn f5 cd1) as [B1 cd2] eqn:HB. inv Heq.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ He).
      inversion Hun as [? ? ? ? ? Hfe HfB Hxe HxB HeB Hfx Hnd Hue HuB |]; subst.
      assert (Hlte : forall z, bound_var e z -> (z < next_var cd)%positive) by (intros; eapply Hlt; eauto).
      assert (HltB : forall z, bound_var_fundefs f5 z -> (z < next_var cd)%positive) by (intros; eapply Hlt; eauto).
      assert (Hltf : (v < next_var cd)%positive) by (eapply Hlt; constructor; now left).
      assert (Hltx : forall z, List.In z l -> (z < next_var cd)%positive) by (intros; eapply Hlt; constructor; now right).
      constructor.
      + intros Hb. destruct (proj1 spec_bv _ _ _ _ _ _ He _ Hb) as [Hb' | [Hr _]]; [ contradiction | lia ].
      + intros Hb. destruct (proj2 spec_bv _ _ _ _ _ _ HB _ Hb) as [Hb' | [Hr _]]; [ contradiction | lia ].
      + constructor. intros z0 [z Hz1 Hz2]. assert (Hz := Hltx z Hz2).
        destruct (proj1 spec_bv _ _ _ _ _ _ He _ Hz1) as [Hb' | [Hr _]]; [ eapply Hxe; constructor; eassumption | lia ].
      + constructor. intros z0 [z Hz1 Hz2]. assert (Hz := Hltx z Hz2).
        destruct (proj2 spec_bv _ _ _ _ _ _ HB _ Hz1) as [Hb' | [Hr _]]; [ eapply HxB; constructor; eassumption | lia ].
      + constructor. intros z0 [z Hz1 Hz2].
        destruct (proj1 spec_bv _ _ _ _ _ _ He _ Hz1) as [Hb1 | [Hle1 Hlt1]];
          destruct (proj2 spec_bv _ _ _ _ _ _ HB _ Hz2) as [Hb2 | [Hle2 Hlt2]].
        * eapply HeB. constructor; eassumption.
        * specialize (Hlte _ Hb1). lia.
        * specialize (HltB _ Hb2). lia.
        * lia.
      + assumption.
      + assumption.
      + eapply IHe; eassumption.
      + eapply IHB; [ eassumption | assumption | assumption | intros z Hz; specialize (HltB _ Hz); lia ].
    - simpl in Heq. inv Heq. assumption.
  Qed.

End Spec.

Lemma apply_r_s_cases g g' xi h xs xs' i z :
  NoDup xs -> nth_error xs i = Some xi -> ~ List.In g xs ->
  (z = g /\ apply_r (M.set g g' (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) z = g') \/
  (z = xi /\ apply_r (M.set g g' (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) z = h) \/
  (List.In z (remove_nth i xs) /\ z <> g /\ z <> xi /\
   apply_r (M.set g g' (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) z =
   apply_r (set_list (remove_nth i xs) xs' (M.empty var)) z) \/
  (~ List.In z xs /\ z <> g /\
   apply_r (M.set g g' (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))) z = z).
Proof.
  intros Hnd Hxi Hg. rewrite !apply_r_set.
  destruct (Pos.eq_dec z g) as [-> | Hzg]; [ now left |].
  destruct (Pos.eq_dec z xi) as [-> | Hzx]; [ now right; left |].
  destruct (in_dec Pos.eq_dec z xs) as [Hin | Hnin].
  - right; right; left. split; [ eapply In_remove_nth; eassumption | auto ].
  - right; right; right. split; [ assumption | split; [ assumption |] ].
    rewrite apply_r_set_list_not_In; [ unfold apply_r; now rewrite M.gempty |].
    intros Hc. apply Hnin. eapply remove_nth_In. eassumption.
Qed.

(** * Semantics of the pass *)

Section SpecSem.

  Context (cenv : ctor_env) (G : nat) (bound : nat).

  Local Notation PG := (inline_bound G G).

  Definition dm_vars (dm : defs) : Ensemble var :=
    fun z => exists g t xs b, M.get g dm = Some (t, xs, b) /\
                     (z = g \/ List.In z xs \/ occurs_free b z).

  Definition dm_syn (dm : defs) :=
    forall g t xs b, M.get g dm = Some (t, xs, b) ->
      unique_bindings b /\ NoDup xs /\ ~ List.In g xs /\ ~ bound_var b g /\
      Disjoint _ (bound_var b) (FromList xs).

  Definition dm_sem (dm : defs) (rho : env) :=
    forall g t xs b, M.get g dm = Some (t, xs, b) ->
      exists rhoc, M.get g rho = Some (Vfun rhoc (Fcons g t xs b Fnil) g) /\
              (forall z, occurs_free b z -> z <> g -> ~ List.In z xs -> M.get z rhoc = M.get z rho).

  Lemma preord_exp_Efun_r k rho1 rho2 e1 B e2 :
    preord_exp cenv PG PG k (e1, rho1) (e2, def_funs B B rho2 rho2) ->
    preord_exp cenv PG PG k (e1, rho1) (Efun B e2, rho2).
  Proof.
    intros Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (1, 0)). split.
    - eapply bstep_fuel_run_eq; [ econstructor; eauto | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  (* A specialized call *)
  Lemma spec_site k dm kn g ft ys cd d g' t' ys' cd' rho1 rho2 :
    spec_call bound dm kn g ys cd = (Some (d, g', t', ys'), cd') ->
    dm_syn dm -> dm_sem dm rho1 ->
    (forall z, (FromList ys :|: dm_vars dm) z -> (z < next_var cd)%positive) ->
    preord_env_P cenv PG (FromList ys :|: fvdm dm) k rho1 rho2 ->
    call_rel cenv G (k - 1) rho1 g ft ys (def_funs d d rho2 rho2) g' t' ys'.
  Proof.
    intros Hc Hsyn Hsem Hold Henv. apply spec_call_spec in Hc. destruct Hc as [Hle Hc].
    destruct Hc as [t0 [xs [body [i [xi [h [xs' [m [Hg [Hl [Hxi [Hh [Hhg [Hinv [-> [Hl' [Hnd' [Hxs' [Hm [-> [-> Hn]]]]]]]]]]]]]]]]]]]]].
    set (s := M.set g (next_var cd) (M.set xi h (set_list (remove_nth i xs) xs' (M.empty var)))).
    set (C := drop_arg (next_var cd) t' i (fst (fr body s m))).
    set (d := Fcons (next_var cd) t' xs' C Fnil).
    destruct (Hsyn _ _ _ _ Hg) as [Hub [Hndx [Hgx [Hgb Hbx]]]].
    destruct (Hsem _ _ _ _ Hg) as [rhoc [Hgrho Hagree]].
    assert (Hi : i < length xs) by (apply nth_error_Some; congruence).
    assert (Hold' : forall z, occurs_free body z \/ List.In z xs \/ z = g -> (z < next_var cd)%positive).
    { intros z Hz. apply Hold. right. exists g, t0, xs, body. split; [ assumption |]. intuition. }
    assert (Hhold : (h < next_var cd)%positive) by (apply Hold; left; eapply nth_error_In; eassumption).
    intros rhoc1 B1 f1' xs1 e1 vs1 rho1' Hgf Hgl Hfd Hset.
    rewrite Hgrho in Hgf. injection Hgf as <- <- <-.
    simpl in Hfd. destruct (M.elt_eq g g); [| congruence ]. injection Hfd as <- <- <-.
    assert (Hlv : length vs1 = length xs) by (rewrite Hl; symmetry; eapply get_list_length_eq; eassumption).
    destruct (nth_error vs1 i) as [vh |] eqn:Hvh.
    2:{ exfalso. apply nth_error_None in Hvh. lia. }
    assert (Hhv : M.get h rho1 = Some vh) by (erewrite get_list_nth_error; eassumption).
    (* target arguments *)
    assert (Hys'old : forall z, List.In z (remove_nth i ys) -> (z < next_var cd)%positive).
    { intros z Hz. apply Hold. left. eapply remove_nth_In. eassumption. }
    assert (Hgl1 := get_list_remove_nth _ _ _ i Hgl).
    edestruct (preord_var_env_get_list cenv PG rho1 (def_funs d d rho2 rho2) k (remove_nth i ys) (remove_nth i ys))
      as [vs2 [Hgl2 Hall2]]; [ | exact Hgl1 | ].
    { apply Forall2_same. intros z Hz w Hw. edestruct (Henv z) as [w2 [Hw2 Hww]];
        [ left; eapply remove_nth_In; eassumption | eassumption |].
      exists w2. split; [| assumption ]. simpl. rewrite M.gso; [ assumption |]. specialize (Hys'old z Hz). lia. }
    destruct (set_lists_length3 (def_funs d d rho2 rho2) xs' vs2) as [rho2'' Hs2].
    { transitivity (length xs - 1); [ exact Hl' |].
      rewrite <- (Forall2_length _ _ _ Hall2). rewrite remove_nth_length; lia. }
    exists rho2, d, (next_var cd), xs', C, vs2, rho2''.
    split; [ simpl; now rewrite M.gss |]. split; [ assumption |].
    split; [ simpl; destruct (M.elt_eq (next_var cd) (next_var cd)); [ reflexivity | congruence ] |].
    split; [ assumption |].
    (* the bodies *)
    assert (Hxs'n : forall z, List.In z xs' -> (Pos.succ (next_var cd) <= z)%positive /\ (z < m)%positive) by assumption.
    assert (Hsetup : forall j ws1 ws2 r1 r2, j <= k -> length ws1 = length xs -> nth_error ws1 i = Some vh ->
               Forall2 (preord_val cenv PG j) (remove_nth i ws1) ws2 ->
               set_lists xs ws1 (def_funs (Fcons g t0 xs body Fnil) (Fcons g t0 xs body Fnil) rhoc rhoc) = Some r1 ->
               set_lists xs' ws2 (def_funs d d rho2 rho2) = Some r2 ->
               exists s0 n0, C = drop_arg (next_var cd) t' i (fst (fr body s0 n0)) /\
                        copy_pre g (next_var cd) xi i (length xs) body s0 n0 /\
                        M.get g r1 = Some (Vfun rhoc (Fcons g t0 xs body Fnil) g) /\
                        M.get (next_var cd) r2 = Some (Vfun rho2 d (next_var cd)) /\
                        M.get xi r1 = Some vh /\
                        preord_env_P_inj cenv PG (occurs_free body \\ [set g]) j (apply_r s0) r1 r2).
    { intros j ws1 ws2 r1 r2 Hj Hlw Hnw Hallw Hs1 Hs2'.
      exists s, m. split; [ reflexivity |].
      assert (Hgr1 : M.get g r1 = Some (Vfun rhoc (Fcons g t0 xs body Fnil) g)).
      { erewrite <- set_lists_not_In; [| eassumption | assumption ]. simpl. now rewrite M.gss. }
      assert (Hg'r2 : M.get (next_var cd) r2 = Some (Vfun rho2 d (next_var cd))).
      { erewrite <- set_lists_not_In; [| eassumption | ]; [ simpl; now rewrite M.gss |].
        intros Hc. specialize (Hxs'n _ Hc). lia. }
      assert (Hxir1 : M.get xi r1 = Some vh) by (erewrite set_lists_nth_error; eassumption).
      assert (Hcases : forall z,
                 (z = g /\ apply_r s z = next_var cd) \/
                 (z = xi /\ apply_r s z = h) \/
                 (List.In z (remove_nth i xs) /\ z <> g /\ z <> xi /\
                  apply_r s z = apply_r (set_list (remove_nth i xs) xs' (M.empty var)) z) \/
                 (~ List.In z xs /\ z <> g /\ apply_r s z = z))
        by (intros z; exact (apply_r_s_cases g (next_var cd) xi h xs xs' i z Hndx Hxi Hgx)).
      split; [| split; [ assumption | split; [ assumption | split; [ assumption |] ] ] ].
      - split; [ assumption |]. split; [ assumption |]. split; [ assumption |].
        split; [ intros Hc; eapply Hbx; constructor; [ eassumption | eapply nth_error_In; eassumption ] |].
        split; [ unfold s; rewrite apply_r_set; destruct (Pos.eq_dec g g); [ reflexivity | congruence ] |].
        split; [| split ].
        + intros z Hz.
          destruct (Hcases z) as [[-> ->] | [[-> ->] | [[Hin [_ [_ ->]]] | [Hzx [Hzg ->]]]]].
          * lia.
          * lia.
          * assert (Hin' := apply_r_set_list_In (remove_nth i xs) xs' (M.empty var) z (NoDup_remove_nth _ _ Hndx)
                              ltac:(rewrite remove_nth_length; [ symmetry; exact Hl' | exact Hi ]) Hin).
            specialize (Hxs'n _ Hin'). lia.
          * specialize (Hold' z (or_introl Hz)). lia.
        + intros z Hz Hzg.
          destruct (Hcases z) as [[-> _] | [[-> ->] | [[Hin [_ [_ ->]]] | [Hzx [_ ->]]]]].
          * congruence.
          * lia.
          * assert (Hin' := apply_r_set_list_In (remove_nth i xs) xs' (M.empty var) z (NoDup_remove_nth _ _ Hndx)
                              ltac:(rewrite remove_nth_length; [ symmetry; exact Hl' | exact Hi ]) Hin).
            specialize (Hxs'n _ Hin'). lia.
          * specialize (Hold' z (or_introl Hz)). lia.
        + lia.
      - intros z [Hz Hzg] w Hget.
        destruct (Hcases z) as [[-> _] | [[-> ->] | [[Hin [Hzg' [Hzx ->]]] | [Hzx [Hzg' ->]]]]].
        + exfalso. apply Hzg. constructor.
        + rewrite Hxir1 in Hget. inv Hget.
          edestruct (Henv h) as [w2 [Hw2 Hww]]; [ left; eapply nth_error_In; eassumption | eassumption |].
          exists w2. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
          erewrite <- set_lists_not_In; [| eassumption |].
          * simpl. rewrite M.gso; [ assumption | lia ].
          * intros Hc. specialize (Hxs'n _ Hc). lia.
        + destruct (set_lists_remove_nth _ _ _ _ _ _ Hndx Hxi Hs1) as [r1'' [Hs1'' Heq1]].
          edestruct (set_lists_corr (preord_val cenv PG j) (remove_nth i xs) xs' (remove_nth i ws1) ws2)
            as [w1 [w2 [Hw1 [Hw2 Hww]]]];
            [ now apply NoDup_remove_nth | assumption | rewrite remove_nth_length; [ symmetry; exact Hl' | exact Hi ]
            | eassumption | eassumption | eassumption | eassumption |].
          rewrite Heq1 in Hget by assumption. rewrite Hget in Hw1. inv Hw1. eauto.
        + erewrite <- set_lists_not_In in Hget; [| eassumption | assumption ].
          simpl in Hget. rewrite M.gso in Hget by assumption.
          rewrite Hagree in Hget by assumption.
          edestruct (Henv z) as [w2 [Hw2 Hww]]; [| eassumption |].
          { right. exists g, t0, xs, body. auto. }
          exists w2. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
          erewrite <- set_lists_not_In; [| eassumption |].
          * simpl. rewrite M.gso; [ assumption |]. specialize (Hold' z (or_introl Hz)). lia.
          * intros Hc. specialize (Hxs'n _ Hc). specialize (Hold' z (or_introl Hz)). lia. }
    destruct k as [| k]; [ apply preord_exp_zero |].
    eapply (g_rel_of_copy cenv G g (next_var cd) xi t0 t' i (length xs) xs xs' body C d rhoc rho2 vh (S k) Hsetup (S k - 1));
      [ lia | | exact Hlv | exact Hvh | | eassumption | eassumption ].
    - eapply copy_rel_all; [ | reflexivity | exact Hl' | exact Hi | exact Hsetup ].
      simpl. destruct (M.elt_eq (next_var cd) (next_var cd)); [ reflexivity | congruence ].
    - eapply Forall2_monotonic; [| eassumption ]. intros. eapply preord_val_monotonic; [ eassumption | lia ].
  Qed.

  Definition spec_pre (dm : defs) (cd : comp_data) (e : exp) (rho : env) :=
    unique_bindings e /\
    (forall z, (bound_var e :|: occurs_free e :|: dm_vars dm) z -> (z < next_var cd)%positive) /\
    Disjoint _ (bound_var e) (occurs_free e :|: fvdm dm :|: Dom_map dm) /\
    dm_syn dm /\ dm_sem dm rho.

  Definition spec_pre_fds (dm : defs) (cd : comp_data) (B : fundefs) (rho : env) :=
    unique_bindings_fundefs B /\
    (forall z, (bound_var_fundefs B :|: occurs_free_fundefs B :|: dm_vars dm) z -> (z < next_var cd)%positive) /\
    Disjoint _ (bound_var_fundefs B) (occurs_free_fundefs B :|: fvdm dm :|: Dom_map dm) /\
    dm_syn dm /\ dm_sem dm rho.

  Definition spec_rel (k : nat) :=
    forall e dm kn cd e' cd' rho1 rho2,
      spec bound dm kn e cd = (e', cd') ->
      spec_pre dm cd e rho1 ->
      preord_env_P cenv PG (occurs_free e :|: fvdm dm) k rho1 rho2 ->
      preord_exp cenv PG PG k (e, rho1) (e', rho2).

  Definition spec_clos (k : nat) :=
    forall B dm kn cd B' cd' rho1 rho2,
      spec_fds bound (dm_ext B dm) (add_names B kn) B cd = (B', cd') ->
      spec_pre_fds dm cd B rho1 ->
      preord_env_P cenv PG (occurs_free_fundefs B :|: fvdm dm) k rho1 rho2 ->
      forall f, preord_val cenv PG k (Vfun rho1 B f) (Vfun rho2 B' f).

  Lemma spec_fds_find_def dm kn B cd B' cd' f t xs b :
    spec_fds bound dm kn B cd = (B', cd') -> find_def f B = Some (t, xs, b) ->
    exists cdb b' cdb', spec bound dm kn b cdb = (b', cdb') /\ find_def f B' = Some (t, xs, b') /\
                   (next_var cd <= next_var cdb)%positive.
  Proof.
    revert cd B' cd'. induction B as [f0 t0 xs0 e0 B IH |]; intros cd B'0 cd'0 Heq Hf; [| discriminate ].
    rewrite spec_fds_Fcons in Heq. destruct (spec bound dm kn e0 cd) as [e1 cd1] eqn:He.
    destruct (spec_fds bound dm kn B cd1) as [B1 cd2] eqn:HB. inv Heq.
    assert (Hn1 := spec_next_exp _ _ _ _ _ _ _ He).
    simpl in Hf. destruct (M.elt_eq f f0) as [-> | Hneq].
    - inv Hf. exists cd, e1, cd1. split; [ assumption |]. simpl. destruct (M.elt_eq f0 f0); [| congruence ].
      split; [ reflexivity | lia ].
    - edestruct IH as [cdb [b' [cdb' [Hb [Hf' Hle]]]]]; [ eassumption | eassumption |].
      exists cdb, b', cdb'. split; [ assumption |]. simpl. destruct (M.elt_eq f f0); [ congruence |].
      split; [ assumption | lia ].
  Qed.

  Lemma dm_sem_agree dm rho rho' :
    dm_sem dm rho -> (forall z, (fvdm dm :|: Dom_map dm) z -> M.get z rho' = M.get z rho) -> dm_sem dm rho'.
  Proof.
    intros Hsem Hag g t xs b Hg. destruct (Hsem _ _ _ _ Hg) as [rhoc [Hgr Hagr]].
    exists rhoc. split; [ rewrite Hag; [ assumption | right; eexists; eassumption ] |].
    intros z Hz Hzg Hzx. rewrite Hagr by assumption. symmetry. apply Hag. left.
    exists g, t, xs, b. auto.
  Qed.

  Lemma dm_sem_ext B dm rho rho' :
    dm_sem dm rho ->
    (forall z, (fvdm dm :|: Dom_map dm) z -> M.get z rho' = M.get z rho) ->
    (forall g t xs b, B = Fcons g t xs b Fnil ->
       M.get g rho' = Some (Vfun rho B g) /\
       (forall z, occurs_free b z -> z <> g -> ~ List.In z xs -> M.get z rho = M.get z rho')) ->
    dm_sem (dm_ext B dm) rho'.
  Proof.
    intros Hsem Hag Hnew.
    assert (Hold := dm_sem_agree dm rho rho' Hsem Hag).
    intros g t xs b Hg. unfold dm_ext in Hg.
    destruct B as [g0 t0 xs0 b0 B0 |]; [| now apply Hold ].
    destruct B0 as [? ? ? ? ? |]; [ now apply Hold |].
    destruct (Pos.eq_dec g g0) as [-> | Hneq].
    - rewrite M.gss in Hg. inv Hg. destruct (Hnew _ _ _ _ eq_refl) as [Hgr Hagr].
      exists rho. split; [ assumption | intros; eauto ].
    - rewrite M.gso in Hg by assumption. now apply Hold.
  Qed.

  Lemma dm_syn_ext B dm : dm_syn dm -> unique_bindings_fundefs B -> dm_syn (dm_ext B dm).
  Proof.
    intros Hsyn Hun g t xs b Hg. destruct (dm_ext_get _ _ _ _ _ _ Hg) as [Hg' | ->]; [ eauto |].
    inv Hun. split; [ assumption |]. split; [ assumption |]. split; [ assumption |]. split; [ assumption |].
    assumption.
  Qed.

  Lemma dm_vars_ext B dm z :
    dm_vars (dm_ext B dm) z -> dm_vars dm z \/ (bound_var_fundefs B :|: occurs_free_fundefs B) z.
  Proof.
    intros [g [t [xs [b [Hg Hz]]]]]. destruct (dm_ext_get _ _ _ _ _ _ Hg) as [Hg' | ->].
    - left. exists g, t, xs, b. auto.
    - right. destruct Hz as [-> | [Hz | Hz]].
      + left. constructor. now left.
      + left. constructor. now right.
      + destruct (Pos.eq_dec z g) as [-> | Hzg]; [ left; constructor; now left |].
        destruct (in_dec Pos.eq_dec z xs) as [Hin | Hnin]; [ left; constructor; now right |].
        right. eapply Free_Fcons1; [ assumption | assumption | intros Hc; inv Hc | assumption ].
  Qed.

  Lemma dom_ext B dm z : Dom_map (dm_ext B dm) z -> Dom_map dm z \/ name_in_fundefs B z.
  Proof.
    intros [v Hv]. unfold dm_ext in Hv. destruct B as [g t xs b [|] |]; try (left; eexists; eassumption).
    destruct (Pos.eq_dec z g) as [-> | Hneq]; [ right; now left |].
    rewrite M.gso in Hv by assumption. left. eexists; eassumption.
  Qed.

  Lemma spec_clos_all k : (forall j, j < k -> spec_rel j) -> spec_clos k.
  Proof.
    induction k as [k IHk] using lt_wf_rec1. intros Hrel.
    assert (Hclos : forall j, j < k -> spec_clos j)
      by (intros j Hj; eapply IHk; [ assumption | intros; eapply Hrel; lia ]).
    intros B dm kn cd B' cd' rho1 rho2 HB Hpre Henv f. rewrite preord_val_eq.
    intros vs1 vs2 j t xs e1 rho1' Hlen Hf1 Hset1.
    edestruct spec_fds_find_def as [cdb [b' [cdb' [Hb [Hf2 Hle1]]]]]; [ exact HB | exact Hf1 |].
    edestruct (@set_lists_length val) with (rho' := def_funs B' B' rho2 rho2) as [rho2' Hset2];
      [ eassumption | symmetry; eassumption |].
    exists xs, b', rho2'. split; [ exact Hf2 | split; [ now eauto |] ].
    intros Hlt Hall.
    assert (Hpre' := Hpre). destruct Hpre' as [Hun [Hltv [Hdis [Hsyn Hsem]]]].
    assert (Hin := find_def_correct _ _ _ _ _ Hf1).
    edestruct unique_bindings_fun_in_fundefs as [Hun1 [Hf1b [Hf1x [Hdn [Hdxn [Hdx Hnd]]]]]];
      [ eassumption | eassumption |].
    assert (Hbv := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hin).
    assert (Hnames := spec_fds_names _ _ _ _ _ _ _ HB).
    assert (Hfv1 : forall z, occurs_free e1 z -> List.In z xs \/ name_in_fundefs B z \/ occurs_free_fundefs B z).
    { intros z Hz. eapply occurs_free_in_fun in Hz; [| eassumption ].
      destruct Hz as [z Hz | z Hz]; [ now left |]. destruct Hz as [z Hz | z Hz]; [ now right; left | now right; right ]. }
    assert (HdB : forall z, bound_var_fundefs B z -> ~ (fvdm dm :|: Dom_map dm) z).
    { intros z Hz Hc. eapply Hdis. constructor; [ eassumption | destruct Hc as [z Hc | z Hc]; [ left; now right | now right ] ]. }
    assert (Hag1 : forall z, (fvdm dm :|: Dom_map dm) z -> M.get z rho1' = M.get z rho1).
    { intros z Hz. erewrite <- set_lists_not_In; [| symmetry; eassumption |].
      - rewrite def_funs_neq; [ reflexivity |]. intros Hc. eapply HdB; [| eassumption ].
        now apply name_in_fundefs_bound_var_fundefs.
      - intros Hc. eapply HdB; [| eassumption ]. apply Hbv. now right; left. }
    eapply (Hrel j); [ lia | exact Hb | |].
    - split; [ assumption |]. split; [| split; [| split ] ].
      + intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hltv.
        destruct Hz as [z Hz | z Hz]; [ destruct Hz as [z Hz | z Hz] |].
        * left; left. apply Hbv. now right; right.
        * destruct (Hfv1 z Hz) as [Hz' | [Hz' | Hz']].
          -- left; left. apply Hbv. now right; left.
          -- left; left. now apply name_in_fundefs_bound_var_fundefs.
          -- left; right. assumption.
        * destruct (dm_vars_ext _ _ _ Hz) as [Hz' | Hz']; [ now right | now left ].
      + constructor. intros z0 [z Hz1 Hz2].
        assert (HzB : bound_var_fundefs B z) by (apply Hbv; now right; right).
        destruct Hz2 as [z Hz2 | z Hz2]; [ destruct Hz2 as [z Hz2 | z Hz2] |].
        * destruct (Hfv1 z Hz2) as [Hz' | [Hz' | Hz']].
          -- eapply Hdx. constructor; eassumption.
          -- eapply Hdn. constructor; eassumption.
          -- eapply Hdis. constructor; [ eassumption | left; now left ].
        * destruct (fvdm_ext _ _ _ Hz2) as [Hz' | Hz'].
          -- eapply HdB; [ eassumption | now left ].
          -- eapply Hdis. constructor; [ eassumption | left; now left ].
        * destruct (dom_ext _ _ _ Hz2) as [Hz' | Hz'].
          -- eapply HdB; [ eassumption | now right ].
          -- eapply Hdn. constructor; eassumption.
      + now apply dm_syn_ext.
      + eapply dm_sem_ext; [ eassumption | assumption |].
        intros g t' xs' b -> . simpl in Hf1. destruct (M.elt_eq f g) as [-> | Hneq]; [| discriminate ].
        inv Hf1. split.
        * erewrite <- set_lists_not_In; [| symmetry; eassumption | assumption ]. simpl. now rewrite M.gss.
        * intros z Hz Hzg Hzx. symmetry. erewrite <- set_lists_not_In; [| symmetry; eassumption | assumption ].
          simpl. now rewrite M.gso.
    - eapply preord_env_P_set_lists_l with (P1 := (occurs_free e1 :|: fvdm (dm_ext B dm)) \\ FromList xs);
        [| | exact Hall | symmetry; exact Hset1 | exact Hset2 ].
      + intros z [Hz Hzx] w Hget.
        destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [HzB | HzB].
        * rewrite def_funs_eq in Hget by assumption. inv Hget.
          eexists. rewrite def_funs_eq; [| now apply Hnames ]. split; [ reflexivity |].
          eapply (Hclos j); [ lia | eassumption | eassumption | eapply preord_env_P_monotonic; [| eassumption ]; lia ].
        * rewrite def_funs_neq in Hget by assumption.
          assert (Hz' : (occurs_free_fundefs B :|: fvdm dm) z).
          { destruct Hz as [z Hz | z Hz].
            - destruct (Hfv1 z Hz) as [Hz' | [Hz' | Hz']]; [ contradiction | contradiction | now left ].
            - destruct (fvdm_ext _ _ _ Hz) as [Hz' | Hz']; [ now right | now left ]. }
          edestruct (Henv z) as [w2 [Hget2 Hw]]; [ eassumption | eassumption |].
          eexists. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
          rewrite def_funs_neq; [ eassumption |]. intros Hc. apply HzB. now apply Hnames.
      + intros z Hz Hz'. split; assumption.
  Qed.

  Lemma spec_pre_bind dm cd e e0 rho x v :
    spec_pre dm cd e0 rho -> unique_bindings e -> ~ bound_var e x ->
    bound_var e \subset bound_var e0 -> occurs_free e \subset occurs_free e0 :|: [set x] -> bound_var e0 x ->
    spec_pre dm cd e (M.set x v rho).
  Proof.
    intros [Hun [Hlt [Hdis [Hsyn Hsem]]]] Hu Hx Hb Hf Hx0.
    split; [ assumption |]. split; [| split; [| split; [ assumption |] ] ].
    - intros z Hz. eapply Hlt. destruct Hz as [z Hz | z Hz]; [ destruct Hz as [z Hz | z Hz] |].
      + left; left. now apply Hb.
      + apply Hf in Hz. destruct Hz as [z Hz | z Hz]; [ left; now right | inv Hz; left; now left ].
      + now right.
    - constructor. intros z0 [z Hz1 Hz2]. destruct Hz2 as [z Hz2 | z Hz2]; [ destruct Hz2 as [z Hz2 | z Hz2] |].
      + apply Hf in Hz2. destruct Hz2 as [z Hz2 | z Hz2].
        * eapply Hdis. constructor; [ now apply Hb | left; now left ].
        * inv Hz2. contradiction.
      + eapply Hdis. constructor; [ now apply Hb | left; now right ].
      + eapply Hdis. constructor; [ now apply Hb | now right ].
    - eapply dm_sem_agree; [ eassumption |]. intros z Hz. rewrite M.gso; [ reflexivity |].
      intros ->. eapply Hdis. constructor; [ eassumption |]. destruct Hz as [z Hz | z Hz]; [ left; now right | now right ].
  Qed.

  Lemma spec_pre_sub dm cd cd' e e0 rho :
    spec_pre dm cd e0 rho -> (next_var cd <= next_var cd')%positive -> unique_bindings e ->
    bound_var e \subset bound_var e0 -> occurs_free e \subset occurs_free e0 ->
    spec_pre dm cd' e rho.
  Proof.
    intros [Hun [Hlt [Hdis [Hsyn Hsem]]]] Hle Hu Hb Hf.
    split; [ assumption |]. split; [| split; [| split; assumption ] ].
    - intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hlt.
      destruct Hz as [z Hz | z Hz]; [ destruct Hz as [z Hz | z Hz] |].
      + left; left. now apply Hb.
      + left; right. now apply Hf.
      + now right.
    - eapply Disjoint_Included; [| | exact Hdis ]; [| assumption ].
      intros z Hz. destruct Hz as [z Hz | z Hz]; [ destruct Hz as [z Hz | z Hz] |].
      + left; left. now apply Hf.
      + left; now right.
      + now right.
  Qed.

  Lemma spec_rel_all k : spec_rel k.
  Proof.
    induction k as [k IHk] using lt_wf_rec1. intros e. revert k IHk.
    induction e using exp_ind'; intros k IHk dm kn cd e'0 cd'0 rho1 rho2 Heq Hpre Henv;
      assert (Hprops := inline_bound_compat cenv G G (le_n G)); destruct Hprops;
      assert (Hpre' := Hpre); destruct Hpre' as [Hun [Hlt [Hdis [Hsyn Hsem]]]].
    - (* Econstr *)
      rewrite spec_Econstr in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      eapply preord_exp_constr_compat; [ now eauto | now eauto | | ].
      + eapply Forall2_same. intros z Hin. eapply Henv. left. now constructor.
      + intros j vs1 vs2 Hj Hall. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
        * eapply spec_pre_bind; [ eassumption | assumption | assumption | | | now constructor ].
          -- intros z Hz. now constructor.
          -- intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |]. left. now constructor.
        * eapply preord_env_P_extend.
          -- eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
             intros z [Hz Hzv]. destruct Hz as [z Hz | z Hz]; [| now right ].
             left. constructor; [ intros Hc; subst; apply Hzv; constructor | assumption ].
          -- rewrite preord_val_eq. split; [ reflexivity | eassumption ].
    - (* Ecase [] *)
      simpl in Heq. inv Heq. eapply preord_exp_case_nil_compat. now eauto.
    - (* Ecase *)
      destruct (spec bound dm kn e cd) as [e1 cd1] eqn:He.
      destruct (spec_Ecase_shape bound dm kn v l cd1) as [l' [cd2 [Hl Hfst]]].
      rewrite (spec_Ecase_cons _ _ _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ _ He).
      inv Hun.
      eapply preord_exp_case_cons_compat; [ now eauto | now eauto | now eauto | exact Hfst | | | ].
      + eapply Henv. left. now constructor.
      + intros j Hj. eapply IHe; [ intros; eapply IHk; lia | exact He | |].
        * eapply spec_pre_sub; [ eassumption | reflexivity | assumption | |].
          -- intros z Hz. econstructor; [ eassumption | now left ].
          -- intros z Hz. now eapply Free_Ecase2.
        * eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          intros z Hz. destruct Hz as [z Hz | z Hz]; [ left; now eapply Free_Ecase2 | now right ].
      + eapply IHe0; [ exact IHk | exact Hl | |].
        * eapply spec_pre_sub; [ eassumption | exact Hn1 | assumption | |].
          -- intros z Hz. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now right.
          -- intros z Hz. now eapply Free_Ecase3.
        * eapply preord_env_P_antimon; [ eassumption |].
          intros z Hz. destruct Hz as [z Hz | z Hz]; [ left; now eapply Free_Ecase3 | now right ].
    - (* Eproj *)
      rewrite spec_Eproj in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      eapply preord_exp_proj_compat; [ now eauto | now eauto | | ].
      + eapply Henv. left. now constructor.
      + intros j w1 w2 Hj Hw. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
        * eapply spec_pre_bind; [ eassumption | assumption | assumption | | | now constructor ].
          -- intros z Hz. now constructor.
          -- intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |]. left. now constructor.
        * eapply preord_env_P_extend; [| eassumption ].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          intros z [Hz Hzv]. destruct Hz as [z Hz | z Hz]; [| now right ].
          left. eapply Free_Eproj2; [ intros Hc; subst; apply Hzv; constructor | assumption ].
    - (* Eletapp *)
      rewrite spec_Eletapp in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Hun.
      assert (Hn1 := spec_next_exp _ _ _ _ _ _ _ Hk).
      assert (Hcont : forall j v1 v2 rho2', j < k -> preord_val cenv PG j v1 v2 ->
                 preord_env_P cenv PG ((occurs_free e :|: fvdm dm) \\ [set x]) j rho1 rho2' ->
                 preord_exp cenv PG PG j (e, M.set x v1 rho1) (k', M.set x v2 rho2')).
      { intros j v1 v2 rho2' Hj Hv Henv'. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
        - eapply spec_pre_bind; [ eassumption | assumption | assumption | | | now constructor ].
          + intros z Hz. now constructor.
          + intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right |]. left. now constructor.
        - eapply preord_env_P_extend; eassumption. }
      assert (Henvx : forall j, j <= k -> preord_env_P cenv PG ((occurs_free e :|: fvdm dm) \\ [set x]) j rho1 rho2).
      { intros j Hj. eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
        intros z [Hz Hzx]. destruct Hz as [z Hz | z Hz]; [| now right ].
        left. eapply Free_Eletapp2; [ intros Hc; subst; apply Hzx; constructor | assumption ]. }
      destruct (spec_call bound dm kn f ys cd1) as [r cd2] eqn:Hc.
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + assert (Hg' : g' = next_var cd1).
        { destruct (spec_call_spec _ _ _ _ _ _ _ _ Hc) as [_ Hs].
          destruct Hs as [t0 [xs [body [i [xi [h [xs' [m [_ [_ [_ [_ [_ [_ [-> _]]]]]]]]]]]]]]]. reflexivity. }
        assert (Hdg' : forall z, (occurs_free (Eletapp x f ft ys e) :|: fvdm dm) z -> M.get z (def_funs d d rho2 rho2) = M.get z rho2).
        { intros z Hz. assert (Hd := spec_call_spec _ _ _ _ _ _ _ _ Hc). destruct Hd as [_ Hd].
          destruct Hd as [t0 [xs [body [i [xi [h [xs' [m [_ [_ [_ [_ [_ [_ [-> [_ [_ [_ [_ [-> _]]]]]]]]]]]]]]]]]]]].
          simpl. rewrite M.gso; [ reflexivity |].
          assert (Hz' : (z < next_var cd)%positive).
          { eapply Hlt. destruct Hz as [z Hz | z Hz]; [ left; now right |].
            right. destruct Hz as [g0 [t1 [xs1 [b1 [Hg0 [Hb1 _]]]]]]. exists g0, t1, xs1, b1. auto. }
          lia. }
        eapply preord_exp_Efun_r. eapply letapp_gen.
        * eapply spec_site; [ exact Hc | exact Hsyn | exact Hsem | |].
          -- intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hlt.
             destruct Hz as [z Hz | z Hz]; [ left; right; constructor; now right | now right ].
          -- eapply preord_env_P_antimon; [ eassumption |].
             intros z Hz. destruct Hz as [z Hz | z Hz]; [ left; constructor; now right | now right ].
        * intros j v1 v2 Hj Hv. eapply Hcont; [ assumption | assumption |].
          intros z Hz w Hw. edestruct (Henvx j) as [w2 [Hw2 Hww]]; [ lia | eassumption | eassumption |].
          exists w2. split; [| assumption ]. rewrite Hdg'; [ assumption |].
          destruct Hz as [Hz Hzx]. destruct Hz as [z0 Hz | z0 Hz]; [| now right ].
          left. eapply Free_Eletapp2; [ intros Hc'; subst; apply Hzx; constructor | assumption ].
      + eapply preord_exp_letapp_compat; [ now eauto | now eauto | now eauto | | | ].
        * eapply Henv. left. constructor. now left.
        * eapply Forall2_same. intros z Hin. eapply Henv. left. constructor. now right.
        * intros j v1 v2 Hj Hv. eapply Hcont; [ assumption | assumption | eapply Henvx; lia ].
    - (* Efun *)
      rewrite spec_Efun in Heq.
      destruct (spec_fds bound (dm_ext f2 dm) (add_names f2 kn) f2 cd) as [B' cd1] eqn:HB.
      destruct (spec bound (dm_ext f2 dm) (add_names f2 kn) e cd1) as [k' cd2] eqn:Hk. inv Heq.
      assert (Hn1 := spec_next_fds _ _ _ _ _ _ _ HB).
      assert (Hnames := spec_fds_names _ _ _ _ _ _ _ HB).
      inv Hun. match goal with H : Disjoint _ (bound_var e) (bound_var_fundefs f2) |- _ => rename H into Hdisb end.
      assert (Hpref : spec_pre_fds dm cd f2 rho1).
      { split; [ assumption |]. split; [| split; [| split; assumption ] ].
        - intros z Hz. eapply Hlt. destruct Hz as [z Hz | z Hz]; [ destruct Hz as [z Hz | z Hz] |].
          + left; left. now constructor.
          + left; right. now eapply Free_Efun2.
          + now right.
        - constructor. intros z0 [z Hz1 Hz2]. eapply Hdis. constructor; [ now constructor |].
          destruct Hz2 as [z Hz2 | z Hz2]; [ destruct Hz2 as [z Hz2 | z Hz2] |].
          + left; left. now eapply Free_Efun2.
          + left; now right.
          + now right. }
      assert (HdB : forall z, bound_var_fundefs f2 z -> ~ (fvdm dm :|: Dom_map dm) z).
      { intros z Hz Hc. eapply Hdis. constructor; [ now constructor |].
        destruct Hc as [z Hc | z Hc]; [ left; now right | now right ]. }
      eapply preord_exp_fun_compat; [ now eauto | now eauto | ].
      eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
      + split; [ assumption |]. split; [| split; [| split ] ].
        * intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hlt.
          destruct Hz as [z Hz | z Hz]; [ destruct Hz as [z Hz | z Hz] |].
          -- left; left. now eapply Bound_Efun2.
          -- destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hzn | Hzn].
             ++ left; left. constructor. now apply name_in_fundefs_bound_var_fundefs.
             ++ left; right. now eapply Free_Efun1.
          -- destruct (dm_vars_ext _ _ _ Hz) as [Hz' | [z1 Hz' | z1 Hz']]; [ now right | left; left; now constructor | ].
             left; right. now eapply Free_Efun2.
        * constructor. intros z0 [z Hz1 Hz2]. destruct Hz2 as [z Hz2 | z Hz2]; [ destruct Hz2 as [z Hz2 | z Hz2] |].
          -- destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hzn | Hzn].
             ++ eapply Hdisb. constructor; [ eassumption | now apply name_in_fundefs_bound_var_fundefs ].
             ++ eapply Hdis. constructor; [ now eapply Bound_Efun2 | left; left; now eapply Free_Efun1 ].
          -- destruct (fvdm_ext _ _ _ Hz2) as [Hz' | Hz'].
             ++ eapply Hdis. constructor; [ now eapply Bound_Efun2 | left; now right ].
             ++ eapply Hdis. constructor; [ now eapply Bound_Efun2 | left; left; now eapply Free_Efun2 ].
          -- destruct (dom_ext _ _ _ Hz2) as [Hz' | Hz'].
             ++ eapply Hdis. constructor; [ now eapply Bound_Efun2 | now right ].
             ++ eapply Hdisb. constructor; [ eassumption | now apply name_in_fundefs_bound_var_fundefs ].
        * now apply dm_syn_ext.
        * eapply dm_sem_ext; [ eassumption | |].
          -- intros z Hz. rewrite def_funs_neq; [ reflexivity |]. intros Hc. eapply HdB; [| eassumption ].
             now apply name_in_fundefs_bound_var_fundefs.
          -- intros g t xs b ->. split; [ simpl; now rewrite M.gss |].
             intros z Hz Hzg Hzx. simpl. now rewrite M.gso.
      + intros z Hz w Hget. destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hzn | Hzn].
        * rewrite def_funs_eq in Hget by assumption. inv Hget.
          eexists. rewrite def_funs_eq; [| now apply Hnames ]. split; [ reflexivity |].
          eapply spec_clos_all; [ intros; eapply IHk; lia | eassumption | eassumption |].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          intros y Hy. destruct Hy as [y Hy | y Hy]; [ left; now eapply Free_Efun2 | now right ].
        * rewrite def_funs_neq in Hget by assumption.
          assert (Hz' : (occurs_free (Efun f2 e) :|: fvdm dm) z).
          { destruct Hz as [z Hz | z Hz]; [ left; now eapply Free_Efun1 |].
            destruct (fvdm_ext _ _ _ Hz) as [Hz' | Hz']; [ now right | left; now eapply Free_Efun2 ]. }
          edestruct (Henv z) as [w2 [Hget2 Hw]]; [ eassumption | eassumption |].
          eexists. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
          rewrite def_funs_neq; [ eassumption |]. intros Hc. apply Hzn. now apply Hnames.
    - (* Eapp *)
      rewrite spec_Eapp in Heq. destruct (spec_call bound dm kn v l cd) as [r cd1] eqn:Hc.
      destruct r as [[[[d g'] t'] ys'] |]; inv Heq.
      + eapply preord_exp_Efun_r. eapply app_gen.
        eapply spec_site; [ exact Hc | exact Hsyn | exact Hsem | |].
        * intros z Hz. eapply Hlt. destruct Hz as [z Hz | z Hz]; [ left; right; now eapply Free_Eapp2 | now right ].
        * eapply preord_env_P_antimon; [ eassumption |].
          intros z Hz. destruct Hz as [z Hz | z Hz]; [ left; now eapply Free_Eapp2 | now right ].
      + eapply preord_exp_app_compat; [ now eauto | now eauto | | ].
        * eapply Henv. left. constructor.
        * eapply Forall2_same. intros z Hin. eapply Henv. left. now constructor.
    - (* Eprim_val *)
      rewrite spec_Eprim_val in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      eapply preord_exp_prim_val_compat; [ now eauto | now eauto | ].
      intros j Hj. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
      + eapply spec_pre_bind; [ eassumption | assumption | assumption | | | now constructor ].
        * intros z Hz. now constructor.
        * intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |]. left. now constructor.
      + eapply preord_env_P_extend; [| rewrite preord_val_eq; reflexivity ].
        eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
        intros z [Hz Hzv]. destruct Hz as [z Hz | z Hz]; [| now right ].
        left. constructor; [ intros Hc; subst; apply Hzv; constructor | assumption ].
    - (* Eprim *)
      rewrite spec_Eprim in Heq. destruct (spec bound dm kn e cd) as [k' cd1] eqn:Hk. inv Heq.
      eapply preord_exp_prim_compat; [ now eauto |].
      eapply Forall2_same. intros z Hin. eapply Henv. left. now constructor.
    - (* Ehalt *)
      rewrite spec_Ehalt in Heq. inv Heq.
      eapply preord_exp_halt_compat; [ now eauto | now eauto | ].
      eapply Henv. left. constructor.
  Qed.

End SpecSem.

(** * The pass *)

Lemma specialize_correct_top cenv bound e c :
  well_scoped e ->
  (max_var e 1 < next_var c)%positive ->
  exists e' c', specialize bound e c = (e', c') /\
    well_scoped e' /\ occurs_free e' \subset occurs_free e /\ (max_var e' 1 < next_var c')%positive /\
    forall k rho1 rho2,
      preord_env_P cenv (inline_bound 0 0) (occurs_free e) k rho1 rho2 ->
      preord_exp cenv (inline_bound 0 0) (inline_bound 0 0) k (e, rho1) (e', rho2).
Proof.
  intros [Hun Hdis] Hmax. unfold specialize.
  destruct (spec bound (M.empty _) (M.empty _) e c) as [e' c'] eqn:Heq. exists e', c'. split; [ reflexivity |].
  assert (Hvars : forall z, (bound_var e :|: occurs_free e) z -> (z < next_var c)%positive).
  { intros z Hz. destruct Hz as [z Hz | z Hz].
    - eapply Pos.le_lt_trans; [ eapply bound_var_leq_max_var; eassumption | exact Hmax ].
    - eapply Pos.le_lt_trans; [ eapply occurs_free_leq_max_var; eassumption | exact Hmax ]. }
  assert (Hn := spec_next_exp _ _ _ _ _ _ _ Heq).
  assert (Hfv : forall z, occurs_free e' z -> occurs_free e z).
  { intros z Hz. destruct (proj1 (spec_fv bound) _ _ _ _ _ _ Heq Hun ltac:(intros; rewrite M.gempty in *; discriminate) z Hz)
      as [Hf | [g [t [xs [b [Hg _]]]]]]; [ assumption | rewrite M.gempty in Hg; discriminate ]. }
  split; [ split |].
  - eapply (proj1 (spec_ub bound)); [ eassumption | eassumption | | intros z Hz; eapply Hvars; now left ].
    intros g t xs b Hg. rewrite M.gempty in Hg. discriminate.
  - constructor. intros z0 [z Hb Hf]. apply Hfv in Hf.
    destruct (proj1 (spec_bv bound) _ _ _ _ _ _ Heq z Hb) as [Hb' | [Hle _]].
    + eapply Hdis. constructor; eassumption.
    + assert (Hz := Hvars z (Union_intror _ _ _ _ Hf)). lia.
  - split; [ intros z Hz; now apply Hfv | split ].
    + assert (Hm := max_var_subset e'). destruct Hm as [z Hz | z Hz].
      * destruct (proj1 (spec_bv bound) _ _ _ _ _ _ Heq z Hz) as [Hb' | [_ Hr]]; [| assumption ].
        assert (Hz' := Hvars _ (Union_introl _ _ _ _ Hb')). lia.
      * apply Hfv in Hz. assert (Hz' := Hvars _ (Union_intror _ _ _ _ Hz)). lia.
    + intros k rho1 rho2 Henv. eapply spec_rel_all; [ exact Heq | |].
      * split; [ assumption |]. split; [| split; [| split ] ].
        -- intros z Hz. destruct Hz as [z Hz | z Hz]; [ now apply Hvars |].
           destruct Hz as [g [t [xs [b [Hg _]]]]]. rewrite M.gempty in Hg. discriminate.
        -- constructor. intros z0 [z Hz1 Hz2]. destruct Hz2 as [z Hz2 | z Hz2]; [ destruct Hz2 as [z Hz2 | z Hz2] |].
           ++ eapply Hdis. constructor; eassumption.
           ++ destruct Hz2 as [g [t [xs [b [Hg _]]]]]. rewrite M.gempty in Hg. discriminate.
           ++ destruct Hz2 as [v Hv]. rewrite M.gempty in Hv. discriminate.
        -- intros g t xs b Hg. rewrite M.gempty in Hg. discriminate.
        -- intros g t xs b Hg. rewrite M.gempty in Hg. discriminate.
      * eapply preord_env_P_antimon; [ eassumption |]. intros z Hz. destruct Hz as [z Hz | z Hz]; [ assumption |].
        destruct Hz as [g [t [xs [b [Hg _]]]]]. rewrite M.gempty in Hg. discriminate.
Qed.

(* The new bound variables come from the pool of identifiers *)
Lemma specialize_names bound e c e' c' :
  specialize bound e c = (e', c') ->
  bound_var e' \subset bound_var e :|: (fun x => (next_var c <= x)%positive) /\
  (next_var c <= next_var c')%positive.
Proof.
  unfold specialize. intros Heq. split.
  - intros z Hz. destruct (proj1 (spec_bv bound) _ _ _ _ _ _ Heq z Hz) as [Hb | [Hle _]]; [ now left | now right ].
  - eapply spec_next_exp. exact Heq.
Qed.
