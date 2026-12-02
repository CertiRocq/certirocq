(* Correctness of [eta] *)

From Stdlib Require Import Lists.List NArith.BinNat PArith.BinPos micromega.Lia
     Sets.Ensembles Relations.Relations Arith.
Require Import compcert.lib.Coqlib.
Require Import LambdaANF.term LambdaANF.eval LambdaANF.identifiers LambdaANF.Ensembles_util
        LambdaANF.List_util LambdaANF.tactics LambdaANF.map_util LambdaANF.set_util
        LambdaANF.functions LambdaANF.term_util LambdaANF.algebra
        LambdaANF.logical_relations LambdaANF.bounds LambdaANF.case_inline_correct.
Require Import LambdaANF.state LambdaANF.case_inline LambdaANF.eta_rec.
Require Import MetaRocq.Utils.bytestring.

Import ListNotations.

Close Scope Z_scope.
Local Open Scope alg_scope.


(** * Steps of the target only *)

Section TargetSteps.

  Context (cenv : ctor_env) (L G : nat).

  Local Notation P := (inline_bound L G).
  Local Notation PG := (inline_bound G G).

  Lemma preord_exp_Eproj_r k rho1 rho2 e1 y c n z e2 vs v :
    M.get z rho2 = Some (Vconstr c vs) -> nthN vs n = Some v ->
    preord_exp cenv P PG k (e1, rho1) (e2, M.set y v rho2) ->
    preord_exp cenv P PG k (e1, rho1) (Eproj y c n z e2, rho2).
  Proof.
    intros Hz Hn Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (1, 0)). split.
    - eapply bstep_fuel_run_eq; [ econstructor; eauto | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  Lemma preord_exp_Econstr_r' k rho1 rho2 e1 y c ys e2 vs :
    get_list ys rho2 = Some vs ->
    preord_exp cenv P PG k (e1, rho1) (e2, M.set y (Vconstr c vs) rho2) ->
    preord_exp cenv P PG k (e1, rho1) (Econstr y c ys e2, rho2).
  Proof.
    intros Hg Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (1, 0)). split.
    - eapply bstep_fuel_run_eq; [ econstructor; eauto | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  Lemma preord_exp_Ecase_r k rho1 rho2 e1 z bs c vs e2 n :
    M.get z rho2 = Some (Vconstr c vs) -> caseConsistent cenv bs c -> find_tag_nth bs c e2 n ->
    preord_exp cenv P PG k (e1, rho1) (e2, rho2) ->
    preord_exp cenv P PG k (e1, rho1) (Ecase z bs, rho2).
  Proof.
    intros Hz Hc Hf Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (1, 0)). split.
    - eapply bstep_fuel_run_eq; [ econstructor; eauto | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  Lemma preord_exp_Efun_r' k rho1 rho2 e1 B e2 :
    preord_exp cenv P PG k (e1, rho1) (e2, def_funs B B rho2 rho2) ->
    preord_exp cenv P PG k (e1, rho1) (Efun B e2, rho2).
  Proof.
    intros Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (1, 0)). split.
    - eapply bstep_fuel_run_eq; [ econstructor; eauto | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

  Lemma preord_exp_Eapp_r k rho1 rho2 e1 f t ys rhoc B f' vs xs e2 rho2' :
    M.get f rho2 = Some (Vfun rhoc B f') -> get_list ys rho2 = Some vs ->
    find_def f' B = Some (t, xs, e2) -> set_lists xs vs (def_funs B B rhoc rhoc) = Some rho2' ->
    preord_exp cenv P PG k (e1, rho1) (e2, rho2') ->
    preord_exp cenv P PG k (e1, rho1) (Eapp f t ys, rho2).
  Proof.
    intros Hf Hg Hfd Hset Hexp v1 cin cout Hleq Hstep.
    edestruct Hexp as [v2 [c2 [cout2 [Hs2 [Hpost Hres]]]]]; [ eassumption | eassumption |].
    exists v2, (c2 + 1), (cout2 <+> (0, 1)). split.
    - eapply bstep_fuel_run_eq; [ econstructor; eauto | unfold_all; simpl; lia | reflexivity ].
    - split; [| assumption ].
      destruct cout as [t1 a1]; destruct cout2 as [t2 a2].
      unfold inline_bound in *. unfold_all. simpl in *. lia.
  Qed.

End TargetSteps.


(** * The pass: equations *)

Lemma eta_Ecase_cons m x c e l cd e' cd1 l' cd2 :
  eta m e cd = (e', cd1) ->
  eta m (Ecase x l) cd1 = (Ecase x l', cd2) ->
  eta m (Ecase x ((c, e) :: l)) cd = (Ecase x ((c, e') :: l'), cd2).
Proof.
  intros H1 H2. simpl in *. unfold bind, ret in *. rewrite H1.
  match type of H2 with (let (_, _) := ?X in _) = _ => destruct X eqn:Hgo end.
  inv H2. reflexivity.
Qed.

Lemma eta_Ecase_shape m x l cd :
  exists l' cd', eta m (Ecase x l) cd = (Ecase x l', cd') /\ Forall2 (fun p p' => fst p = fst p') l l'.
Proof.
  revert cd. induction l as [| [c e] l IH]; intros cd.
  - exists [], cd. split; [ reflexivity | constructor ].
  - destruct (eta m e cd) as [e' cd1] eqn:He. destruct (IH cd1) as [l' [cd2 [Hl Hall]]].
    exists ((c, e') :: l'), cd2. split; [ eapply eta_Ecase_cons; eassumption | now constructor ].
Qed.

Lemma fresh_eq name (cd : comp_data) : fresh name cd = (next_var cd, snd (fresh name cd)) /\
                                        next_var (snd (fresh name cd)) = Pos.succ (next_var cd).
Proof. destruct cd. split; reflexivity. Qed.

(* The body of a function after the pass *)
Definition eta_body m (e' : exp) (g x : var) : exp :=
  match returned_tag m e' with
  | Some (t', true) => Efun (Fcons g t' [x] (apply_result t' x e') Fnil) (Ehalt g)
  | _ => e'
  end.

Lemma eta_fds_Fcons_eq m f t xs e B cd :
  eta_fds m (Fcons f t xs e B) cd =
  let (e', cd1) := eta m e cd in
  let (B', cd2) := eta_fds m B cd1 in
  (match returned_tag m e' with
   | Some (t', true) =>
     fun cd2 =>
       let (g, cd3) := fresh "eta"%bs cd2 in
       let (x, cd4) := fresh "x"%bs cd3 in
       (Fcons f t xs (Efun (Fcons g t' [x] (apply_result t' x e') Fnil) (Ehalt g)) B', cd4)
   | _ => fun cd2 => (Fcons f t xs e' B', cd2)
   end) cd2.
Proof. reflexivity. Qed.

Lemma eta_fds_Fcons m f t xs e B cd :
  exists e' cd1 B' cd2,
    eta m e cd = (e', cd1) /\ eta_fds m B cd1 = (B', cd2) /\
    eta_fds m (Fcons f t xs e B) cd =
    (Fcons f t xs (eta_body m e' (next_var cd2) (Pos.succ (next_var cd2))) B',
     match returned_tag m e' with
     | Some (_, true) => snd (fresh "x"%bs (snd (fresh "eta"%bs cd2)))
     | _ => cd2
     end).
Proof.
  rewrite eta_fds_Fcons_eq.
  destruct (eta m e cd) as [e' cd1] eqn:He. destruct (eta_fds m B cd1) as [B' cd2] eqn:HB.
  exists e', cd1, B', cd2. split; [ first [ exact He | reflexivity ] | split; [ first [ exact HB | reflexivity ] |] ].
  unfold eta_body. destruct (returned_tag m e') as [[t' [|]] |]; try reflexivity.
  destruct cd2. simpl. reflexivity.
Qed.

(** * Shapes *)

(* Code that only projects, branches and defines functions *)
Fixpoint is_spine (e : exp) : Prop :=
  match e with
  | Eproj _ _ _ _ k | Efun _ k => is_spine k
  | Econstr _ _ ys k => ys = [] /\ is_spine k
  | Ecase _ bs =>
    (fix go (bs : list (ctor_tag * exp)) : Prop :=
       match bs with
       | [] => True
       | (_, e') :: bs' => is_spine e' /\ go bs'
       end) bs
  | Ehalt _ => True
  | _ => False
  end.

Lemma is_spine_Ecase_cons x c e l : is_spine (Ecase x ((c, e) :: l)) <-> is_spine e /\ is_spine (Ecase x l).
Proof. reflexivity. Qed.

(* The tag returned by the branches of a case *)
Definition rt_go (m : fun_map) :=
  fix go (bs : list (ctor_tag * exp)) (acc : option fun_tag) : option (fun_tag * bool) :=
    match bs with
    | [] => match acc with
            | Some t => Some (t, true)
            | None => None
            end
    | (_, e') :: bs' =>
      match returned_tag m e' with
      | Some (t, _) =>
        match acc with
        | Some t' => if Pos.eqb t t' then go bs' acc else None
        | None => go bs' (Some t)
        end
      | None => None
      end
    end.

Lemma returned_tag_Ecase m x l : returned_tag m (Ecase x l) = rt_go m l None.
Proof. reflexivity. Qed.

Lemma rt_go_spec m l acc t b :
  rt_go m l acc = Some (t, b) ->
  (forall t0, acc = Some t0 -> t0 = t) /\
  forall c e, List.In (c, e) l -> exists b', returned_tag m e = Some (t, b').
Proof.
  revert acc. induction l as [| [c0 e0] l IH]; intros acc H; simpl in H.
  - destruct acc as [t0 |]; [| discriminate ]. inv H. split; [ intros t1 Heq; now inv Heq | intros ? ? [] ].
  - destruct (returned_tag m e0) as [[t1 b1] |] eqn:He0; [| discriminate ].
    destruct acc as [t0 |].
    + destruct (Pos.eqb_spec t1 t0); [| discriminate ]. subst.
      destruct (IH _ H) as [Hacc Hall]. specialize (Hacc t0 eq_refl). subst.
      split; [ intros t2 Heq; now inv Heq |].
      intros c e [Heq | Hin]; [ inv Heq; eauto | eauto ].
    + destruct (IH _ H) as [Hacc Hall]. specialize (Hacc t1 eq_refl). subst.
      split; [ intros t2 Heq; discriminate |].
      intros c e [Heq | Hin]; [ inv Heq; eauto | eauto ].
Qed.

Lemma returned_tag_Ecase_In m x l t b c e :
  returned_tag m (Ecase x l) = Some (t, b) -> List.In (c, e) l ->
  exists b', returned_tag m e = Some (t, b').
Proof. rewrite returned_tag_Ecase. intros H Hin. eapply rt_go_spec; eassumption. Qed.

Lemma rt_go_all m l t :
  (forall c e, List.In (c, e) l -> exists b, returned_tag m e = Some (t, b)) ->
  rt_go m l (Some t) = Some (t, true).
Proof.
  induction l as [| [c e] l IH]; intros Hall; [ reflexivity |]. simpl.
  destruct (Hall c e (or_introl eq_refl)) as [b Hb]. rewrite Hb, Pos.eqb_refl.
  eapply IH. intros. eapply Hall. now right.
Qed.

Lemma returned_tag_spine m e t b : returned_tag m e = Some (t, b) -> is_spine e.
Proof.
  revert m t b. induction e using exp_ind'; intros m t' b H; try (simpl in H; discriminate).
  - destruct l; [| simpl in H; discriminate ]. simpl. split; [ reflexivity | eauto ].
  - apply is_spine_Ecase_cons. split.
    + edestruct returned_tag_Ecase_In as [b' Hb']; [ eassumption | now left | eauto ].
    + destruct l as [| [c' e'] l']; [ exact I |].
      eapply IHe0 with (m := m) (t := t') (b := true). rewrite returned_tag_Ecase. simpl.
      edestruct (returned_tag_Ecase_In m v ((c, e) :: (c', e') :: l') t' b c' e') as [b' Hb'];
        [ eassumption | now right; left |].
      rewrite Hb'. eapply rt_go_all. intros c0 e0 Hin.
      eapply returned_tag_Ecase_In; [ eassumption | now right; right ].
  - simpl in H. simpl. eauto.
  - simpl in H. simpl. eauto.
  - exact I.
Qed.


Fixpoint esize (e : exp) : nat :=
  match e with
  | Econstr _ _ _ k | Eproj _ _ _ _ k | Eletapp _ _ _ _ k | Eprim_val _ _ k | Eprim _ _ _ k => S (esize k)
  | Ecase _ bs =>
    S ((fix go (bs : list (ctor_tag * exp)) : nat :=
          match bs with
          | [] => 0
          | (_, e') :: bs' => esize e' + go bs'
          end) bs)
  | Efun fds k => S (esize_fds fds + esize k)
  | Eapp _ _ _ | Ehalt _ => 1
  end
with esize_fds (fds : fundefs) : nat :=
  match fds with
  | Fcons _ _ _ e fds' => esize e + esize_fds fds'
  | Fnil => 0
  end.

Lemma esize_Ecase_In x bs c e : List.In (c, e) bs -> esize e < esize (Ecase x bs).
Proof.
  induction bs as [| [c' e'] bs IH]; intros Hin; [ simpl in Hin; contradiction |].
  destruct Hin as [Heq | Hin]; [ inv Heq; simpl; lia |]. specialize (IH Hin). simpl in *. lia.
Qed.

Lemma is_spine_Ecase_In x bs c e : is_spine (Ecase x bs) -> List.In (c, e) bs -> is_spine e.
Proof.
  induction bs as [| [c' e'] bs IH]; intros Hs Hin; [ simpl in Hin; contradiction |].
  destruct (proj1 (is_spine_Ecase_cons _ _ _ _) Hs) as [Hs1 Hs2].
  destruct Hin as [Heq | Hin]; [ now inv Heq | eauto ].
Qed.

(* Code that only projects, branches and defines functions runs for at most its size,
   without calls *)
Lemma spine_cost cenv rho e c r (cout : nat * nat) :
  @bstep_fuel cenv nat fuel_res (nat * nat) trace_res rho e c r cout ->
  is_spine e -> c <= esize e /\ snd cout = 0.
Proof.
  intros Hstep.
  set (P := fun (rho : env) (e : exp) (c : nat) (r : @res val) (cout : nat * nat) =>
              is_spine e -> c <= esize e - 1 /\ snd cout = 0).
  set (P0 := fun (rho : env) (e : exp) (c : nat) (r : @res val) (cout : nat * nat) =>
               is_spine e -> c <= esize e /\ snd cout = 0).
  induction Hstep using bstep_fuel_ind' with (P := P) (P0 := P0); unfold P, P0 in *; intros Hs;
    simpl in Hs; try contradiction.
  - destruct Hs as [-> Hs]. destruct (IHHstep Hs) as [H1 H2]. simpl. split; [ lia | assumption ].
  - destruct (IHHstep Hs) as [H1 H2]. simpl. split; [ lia | assumption ].
  - assert (Hin := find_tag_nth_In_patterns _ _ _ _ H1).
    match goal with |- context [ esize (Ecase ?y cl) ] =>
      assert (Hlt := esize_Ecase_In y cl _ _ Hin);
      destruct (IHHstep (is_spine_Ecase_In y cl _ _ Hs Hin)) as [H3 H4] end.
    split; [ lia | assumption ].
  - destruct (IHHstep Hs) as [H1 H2]. simpl. split; [ lia | assumption ].
  - split; [ simpl; lia | reflexivity ].
  - split; [ unfold_all; simpl in *; lia | reflexivity ].
  - destruct (IHHstep Hs) as [H1 H2]. destruct cout as [t a]. split.
    + unfold_all. destruct e; simpl in *; try contradiction; lia.
    + unfold_all. destruct e; simpl in *; try contradiction; lia.
Qed.

(** * The known functions *)

(* The map of the pass describes the functions of the environment *)
Definition fm_inv (m : fun_map) (rho : env) :=
  forall h t n, M.get h m = Some (t, n) ->
    exists rhoc B xs e, M.get h rho = Some (Vfun rhoc B h) /\ find_def h B = Some (t, xs, e) /\
                   length xs = n.

Lemma fm_inv_set m rho x v :
  fm_inv m rho -> M.get x m = None -> fm_inv m (M.set x v rho).
Proof.
  intros Hinv Hx h t n Hh. destruct (Pos.eq_dec h x) as [-> | Hneq]; [ congruence |].
  rewrite M.gso by assumption. eapply Hinv. eassumption.
Qed.

Lemma add_funs_spec B m h t n :
  unique_bindings_fundefs B ->
  M.get h (add_funs B m) = Some (t, n) ->
  (exists xs e, find_def h B = Some (t, xs, e) /\ length xs = n) \/
  (~ name_in_fundefs B h /\ M.get h m = Some (t, n)).
Proof.
  revert m. induction B as [f t' xs' e' B IH |]; intros m Hun Hget; simpl in Hget.
  - inv Hun. destruct (IH _ ltac:(eassumption) Hget) as [[xs [e [Hfd Hlen]]] | [Hn Hm]].
    + left. exists xs, e. simpl. destruct (M.elt_eq h f) as [-> | Hneq]; [| now eauto ].
      exfalso. eapply find_def_correct in Hfd. eapply fun_in_fundefs_name_in_fundefs in Hfd.
      match goal with H : ~ bound_var_fundefs B f |- _ => apply H end.
      now eapply name_in_fundefs_bound_var_fundefs.
    + destruct (Pos.eq_dec h f) as [-> | Hneq].
      * rewrite M.gss in Hm. inv Hm. left. exists xs', e'. simpl.
        destruct (M.elt_eq f f); [ auto | congruence ].
      * rewrite M.gso in Hm by assumption. right. split; [| assumption ].
        intros Hc. inv Hc; [ inv H; congruence | contradiction ].
  - right. split; [ intros Hc; inv Hc | assumption ].
Qed.

Lemma fm_inv_def_funs m rho rhoc B :
  fm_inv m rho -> unique_bindings_fundefs B ->
  fm_inv (add_funs B m) (def_funs B B rhoc rho).
Proof.
  intros Hinv Hun h t n Hh.
  destruct (add_funs_spec B m h t n Hun Hh) as [[xs [e [Hfd Hlen]]] | [Hn Hm]].
  - exists rhoc, B, xs, e. split; [| split; assumption ].
    rewrite def_funs_eq; [ reflexivity |].
    eapply fun_in_fundefs_name_in_fundefs. eapply find_def_correct. eassumption.
  - rewrite def_funs_neq by assumption. eapply Hinv. eassumption.
Qed.

Lemma fm_inv_set_lists m rho rho' xs vs :
  fm_inv m rho -> (forall x, List.In x xs -> M.get x m = None) ->
  set_lists xs vs rho = Some rho' -> fm_inv m rho'.
Proof.
  revert vs rho'. induction xs as [| x xs IH]; intros vs rho' Hinv Hxs Hset.
  - destruct vs; [| discriminate ]. inv Hset. assumption.
  - destruct vs as [| v vs]; [ discriminate |]. simpl in Hset.
    destruct (set_lists xs vs rho) as [r |] eqn:Hr; [| discriminate ]. inv Hset.
    eapply fm_inv_set; [ eapply IH; [ eassumption | intros; eapply Hxs; now right | eassumption ] |].
    eapply Hxs. now left.
Qed.

(** * Facts about the pass *)

Lemma eta_next :
  (forall e m cd, (next_var cd <= next_var (snd (eta m e cd)))%positive) /\
  (forall B m cd, (next_var cd <= next_var (snd (eta_fds m B cd)))%positive).
Proof.
  exp_defs_induction IHe IHl IHB; intros m cd;
    try (match goal with |- context [ eta_fds _ (Fcons _ _ _ _ _) _ ] => fail 1 | _ => idtac end;
         simpl; unfold bind, ret in *; try lia).
  - specialize (IHe m cd). destruct (eta m e cd). simpl in *. lia.
  - destruct (eta m e cd) as [e' cd1] eqn:He. specialize (IHe m cd). rewrite He in IHe. simpl in IHe.
    destruct (eta_Ecase_shape m v l cd1) as [l' [cd2 [Hl _]]].
    specialize (IHl m cd1). rewrite Hl in IHl. simpl in IHl.
    simpl in Hl. unfold bind, ret in Hl.
    match type of Hl with (let (_, _) := ?X in _) = _ => destruct X eqn:Hgo end. inv Hl. simpl. lia.
  - specialize (IHe m cd). destruct (eta m e cd). simpl in *. lia.
  - specialize (IHe m cd). destruct (eta m e cd). simpl in *. lia.
  - specialize (IHB (add_funs f2 m) cd). destruct (eta_fds (add_funs f2 m) f2 cd) as [B' cd1] eqn:HB. simpl in IHB.
    specialize (IHe (add_funs f2 m) cd1). destruct (eta (add_funs f2 m) e cd1). simpl in *. lia.
  - specialize (IHe m cd). destruct (eta m e cd). simpl in *. lia.
  - specialize (IHe m cd). destruct (eta m e cd). simpl in *. lia.
  - destruct (eta_fds_Fcons m v t l e f5 cd) as [e' [cd1 [B' [cd2 [He [HB ->]]]]]].
    specialize (IHe m cd). rewrite He in IHe. specialize (IHB m cd1). rewrite HB in IHB. simpl in *.
    destruct (returned_tag m e') as [[t' [|]] |]; simpl; try lia.
    destruct cd2. simpl in *. lia.
Qed.

Lemma eta_next_exp e m cd e' cd' : eta m e cd = (e', cd') -> (next_var cd <= next_var cd')%positive.
Proof. intros H. assert (Hn := proj1 eta_next e m cd). rewrite H in Hn. exact Hn. Qed.

Lemma eta_next_fds B m cd B' cd' : eta_fds m B cd = (B', cd') -> (next_var cd <= next_var cd')%positive.
Proof. intros H. assert (Hn := proj2 eta_next B m cd). rewrite H in Hn. exact Hn. Qed.

Lemma eta_Econstr m x c ys k cd :
  eta m (Econstr x c ys k) cd = let (k', cd') := eta m k cd in (Econstr x c ys k', cd').
Proof. reflexivity. Qed.

Lemma eta_Eproj m x c n y k cd :
  eta m (Eproj x c n y k) cd = let (k', cd') := eta m k cd in (Eproj x c n y k', cd').
Proof. reflexivity. Qed.

Lemma eta_Eletapp m x f ft ys k cd :
  eta m (Eletapp x f ft ys k) cd = let (k', cd') := eta m k cd in (Eletapp x f ft ys k', cd').
Proof. reflexivity. Qed.

Lemma eta_Eprim_val m x p k cd :
  eta m (Eprim_val x p k) cd = let (k', cd') := eta m k cd in (Eprim_val x p k', cd').
Proof. reflexivity. Qed.

Lemma eta_Eprim m x p ys k cd :
  eta m (Eprim x p ys k) cd = let (k', cd') := eta m k cd in (Eprim x p ys k', cd').
Proof. reflexivity. Qed.

Lemma eta_Efun m B k cd :
  eta m (Efun B k) cd =
  let (B', cd1) := eta_fds (add_funs B m) B cd in
  let (k', cd2) := eta (add_funs B m) k cd1 in (Efun B' k', cd2).
Proof. reflexivity. Qed.

(* The functions keep their names, tags and parameters *)
Lemma eta_fds_add_funs B m cd B' cd' m0 :
  eta_fds m B cd = (B', cd') -> add_funs B' m0 = add_funs B m0.
Proof.
  revert cd B' cd' m0. induction B as [f t xs e B IH |]; intros cd B'0 cd'0 m0 Heq.
  - destruct (eta_fds_Fcons m f t xs e B cd) as [e' [cd1 [B' [cd2 [He [HB Heq']]]]]].
    rewrite Heq' in Heq. inv Heq. simpl. eapply IH. eassumption.
  - simpl in Heq. unfold ret in Heq. inv Heq. reflexivity.
Qed.

Lemma eta_fds_names B m cd B' cd' : eta_fds m B cd = (B', cd') -> name_in_fundefs B' <--> name_in_fundefs B.
Proof.
  revert cd B' cd'. induction B as [f t xs e B IH |]; intros cd B'0 cd'0 Heq.
  - destruct (eta_fds_Fcons m f t xs e B cd) as [e' [cd1 [B' [cd2 [He [HB Heq']]]]]].
    rewrite Heq' in Heq. inv Heq. simpl. rewrite (IH _ _ _ HB). reflexivity.
  - simpl in Heq. unfold ret in Heq. inv Heq. reflexivity.
Qed.

Lemma eta_spine e m cd e' cd' : eta m e cd = (e', cd') -> is_spine e' -> is_spine e.
Proof.
  revert m cd e' cd'. induction e using exp_ind'; intros m cd e'0 cd'0 Heq Hs.
  - rewrite eta_Econstr in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    destruct Hs as [-> Hs]. split; [ reflexivity | eauto ].
  - exact I.
  - destruct (eta m e cd) as [e1 cd1] eqn:He.
    destruct (eta_Ecase_shape m v l cd1) as [l' [cd2 [Hl _]]].
    rewrite (eta_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
    destruct (proj1 (is_spine_Ecase_cons _ _ _ _) Hs) as [Hs1 Hs2].
    apply (proj2 (is_spine_Ecase_cons _ _ _ _)). split; eauto.
  - rewrite eta_Eproj in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. simpl in *. eauto.
  - rewrite eta_Eletapp in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. contradiction.
  - rewrite eta_Efun in Heq. destruct (eta_fds (add_funs f2 m) f2 cd) as [B' cd1] eqn:HB.
    destruct (eta (add_funs f2 m) e cd1) as [k' cd2] eqn:Hk. inv Heq. simpl in *. eauto.
  - simpl in Heq. unfold ret in Heq. inv Heq. contradiction.
  - rewrite eta_Eprim_val in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. contradiction.
  - rewrite eta_Eprim in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. contradiction.
  - exact I.
Qed.

(* The branch of a case after the pass *)
Lemma eta_Ecase_find m z bs cd bs' cd' c e n :
  eta m (Ecase z bs) cd = (Ecase z bs', cd') ->
  find_tag_nth bs c e n ->
  exists cd1 e' cd2, eta m e cd1 = (e', cd2) /\ find_tag_nth bs' c e' n /\
                (next_var cd <= next_var cd1)%positive /\ (next_var cd2 <= next_var cd')%positive.
Proof.
  revert n cd bs' cd'. induction bs as [| [c0 e0] bs IH]; intros n cd bs' cd' Heq Hf; [ inv Hf |].
  destruct (eta m e0 cd) as [e0' cd1] eqn:He0.
  destruct (eta_Ecase_shape m z bs cd1) as [l' [cd2 [Hl _]]].
  rewrite (eta_Ecase_cons _ _ _ _ _ _ _ _ _ _ He0 Hl) in Heq. inv Heq.
  assert (Hn1 := eta_next_exp _ _ _ _ _ He0). assert (Hn2 := eta_next_exp _ _ _ _ _ Hl).
  inv Hf.
  - exists cd, e0', cd1. split; [ assumption | split; [ constructor | split; lia ] ].
  - edestruct IH as [cd3 [e' [cd4 [He [Hf' [Hle1 Hle2]]]]]]; [ eassumption | eassumption |].
    exists cd3, e', cd4. split; [ assumption | split; [ eapply find_tag_lt; eassumption | split; lia ] ].
Qed.

(* A function after the pass *)
Lemma eta_fds_find_def m B cd B' cd' f t xs b :
  eta_fds m B cd = (B', cd') ->
  find_def f B = Some (t, xs, b) ->
  exists cdb b' cdb' g,
    eta m b cdb = (b', cdb') /\
    find_def f B' = Some (t, xs, eta_body m b' g (Pos.succ g)) /\
    (next_var cd <= next_var cdb)%positive /\ (next_var cdb' <= g)%positive /\
    (match returned_tag m b' with Some (_, true) => (Pos.succ g < next_var cd')%positive | _ => True end).
Proof.
  revert cd B' cd'. induction B as [f0 t0 xs0 e0 B IH |]; intros cd B'0 cd'0 Heq Hf; [| discriminate ].
  destruct (eta_fds_Fcons m f0 t0 xs0 e0 B cd) as [e0' [cd1 [B' [cd2 [He [HB Heq']]]]]].
  rewrite Heq' in Heq. inv Heq.
  assert (Hn1 := eta_next_exp _ _ _ _ _ He). assert (Hn2 := eta_next_fds _ _ _ _ _ HB).
  simpl in Hf. destruct (M.elt_eq f f0) as [-> | Hneq].
  - inv Hf. exists cd, e0', cd1, (next_var cd2). split; [ assumption |].
    simpl. destruct (M.elt_eq f0 f0); [| congruence ].
    split; [ reflexivity | split; [ lia | split; [ lia |] ] ].
    destruct (returned_tag m e0') as [[t' [|]] |]; auto.
    destruct cd2. simpl. lia.
  - edestruct IH as [cdb [b' [cdb' [g [Hb [Hf' [Hle1 [Hle2 Hg]]]]]]]]; [ eassumption | eassumption |].
    exists cdb, b', cdb', g. split; [ assumption |]. simpl. destruct (M.elt_eq f f0); [ congruence |].
    split; [ assumption | split; [ lia | split; [ assumption |] ] ].
    destruct (returned_tag m b') as [[t' [|]] |]; auto.
    destruct (returned_tag m e0') as [[t'' [|]] |]; auto.
    destruct cd2. simpl in *. lia.
Qed.

(** * Variables of the output *)

Lemma apply_result_bv t x e : bound_var (apply_result t x e) <--> bound_var e.
Proof.
  induction e using exp_ind'; simpl; try reflexivity.
  - rewrite !bound_var_Econstr, IHe. reflexivity.
  - simpl in IHe0. rewrite !bound_var_Ecase_cons, IHe, IHe0. reflexivity.
  - rewrite !bound_var_Eproj, IHe. reflexivity.
  - rewrite !bound_var_Efun, IHe. reflexivity.
  - rewrite bound_var_Eapp, bound_var_Ehalt. reflexivity.
Qed.

Lemma apply_result_fv t x e z :
  occurs_free (apply_result t x e) z -> occurs_free e z \/ z = x.
Proof.
  revert z. induction e using exp_ind'; intros z Hz; simpl in Hz; try now left.
  - inv Hz; [ left; now constructor |]. destruct (IHe z) as [H | H]; [ assumption | left; now constructor | now right ].
  - simpl in IHe0. inv Hz.
    + left. constructor.
    + destruct (IHe z) as [H | H]; [ assumption | left; now eapply Free_Ecase2 | now right ].
    + destruct (IHe0 z) as [H | H]; [ assumption | left; now eapply Free_Ecase3 | now right ].
  - inv Hz; [ left; now constructor |]. destruct (IHe z) as [H | H]; [ assumption | left; now constructor | now right ].
  - inv Hz.
    + destruct (IHe z) as [H | H]; [ assumption | left; now eapply Free_Efun1 | now right ].
    + left. now eapply Free_Efun2.
  - inv Hz; [ left; constructor |]. match goal with H : List.In _ [_] |- _ => destruct H as [-> | []] end. now right.
Qed.

Lemma apply_result_ub t x e : unique_bindings e -> unique_bindings (apply_result t x e).
Proof.
  induction e using exp_ind'; intros Hun; simpl; try assumption.
  - inv Hun. eapply UBound_Econstr; [| auto ].
    intros Hc. apply (proj1 (apply_result_bv t x e)) in Hc. contradiction.
  - inv Hun. eapply UBound_Ecase2; [ now apply IHe0 | now apply IHe |].
    assert (Hb := apply_result_bv t x (Ecase v l)). simpl in Hb.
    eapply Disjoint_Included; [ eapply (proj1 Hb) | eapply (proj1 (apply_result_bv t x e)) | assumption ].
  - inv Hun. eapply UBound_Eproj; [| auto ].
    intros Hc. apply (proj1 (apply_result_bv t x e)) in Hc. contradiction.
  - inv Hun. eapply UBound_Efun; [ auto | assumption |].
    eapply Disjoint_Included_l; [ eapply (proj1 (apply_result_bv t x e)) | assumption ].
  - constructor.
Qed.

Definition frange (a b : positive) : Ensemble var := fun z => (a <= z)%positive /\ (z < b)%positive.

Lemma frange_mon a b a' b' : (a' <= a)%positive -> (b <= b')%positive -> frange a b \subset frange a' b'.
Proof. intros H1 H2 z [Hz1 Hz2]. split; lia. Qed.

Lemma eta_body_bv m e' g x : bound_var (eta_body m e' g x) \subset bound_var e' :|: [set g] :|: [set x].
Proof.
  unfold eta_body. destruct (returned_tag m e') as [[t' [|]] |]; [| now sets | now sets ].
  rewrite bound_var_Efun, bound_var_fundefs_Fcons, bound_var_Ehalt, apply_result_bv.
  normalize_bound_var. repeat normalize_sets. now sets.
Qed.

Lemma eta_body_fv m e' g x : occurs_free (eta_body m e' g x) \subset occurs_free e'.
Proof.
  unfold eta_body. destruct (returned_tag m e') as [[t' [|]] |]; [| reflexivity | reflexivity ].
  intros z Hz. apply (proj1 (occurs_free_Efun _ _)) in Hz. destruct Hz as [z Hz | z Hz].
  - apply (proj1 (occurs_free_fundefs_Fcons _ _ _ _ _)) in Hz. destruct Hz as [z [Hz Hnot] | z [Hz Hnot]].
    + destruct (apply_result_fv _ _ _ _ Hz) as [Hf | ->]; [ assumption |].
      exfalso. apply Hnot. right. left. now left.
    + inv Hz.
  - destruct Hz as [Hz Hnot]. inv Hz. exfalso. apply Hnot. now left.
Qed.

Lemma eta_fresh_next cd :
  next_var (snd (fresh "x"%bs (snd (fresh "eta"%bs cd)))) = Pos.succ (Pos.succ (next_var cd)).
Proof. destruct cd. reflexivity. Qed.

Ltac bv_tr IH := eapply Included_trans; [ eapply IH; eassumption |];
                 eapply Union_Included; [ now sets | eapply Included_Union_preserv_r; eapply frange_mon; lia ].

Lemma eta_bv :
  (forall e m cd e' cd', eta m e cd = (e', cd') ->
     bound_var e' \subset bound_var e :|: frange (next_var cd) (next_var cd')) /\
  (forall B m cd B' cd', eta_fds m B cd = (B', cd') ->
     bound_var_fundefs B' \subset bound_var_fundefs B :|: frange (next_var cd) (next_var cd')).
Proof.
  exp_defs_induction IHe IHl IHB; intros m cd e'0 cd'0 Heq.
  - rewrite eta_Econstr in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ Hk).
    rewrite !bound_var_Econstr. eapply Union_Included; first [ now sets | bv_tr IHe ].
  - simpl in Heq. unfold ret, bind in Heq. inv Heq. now sets.
  - destruct (eta m e cd) as [e1 cd1] eqn:He.
    destruct (eta_Ecase_shape m v l cd1) as [l' [cd2 [Hl _]]].
    rewrite (eta_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ He). assert (Hn2 := eta_next_exp _ _ _ _ _ Hl).
    rewrite !bound_var_Ecase_cons. eapply Union_Included; first [ bv_tr IHe | bv_tr IHl ].
  - rewrite eta_Eproj in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ Hk).
    rewrite !bound_var_Eproj. eapply Union_Included; first [ now sets | bv_tr IHe ].
  - rewrite eta_Eletapp in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ Hk).
    rewrite !bound_var_Eletapp. eapply Union_Included; first [ now sets | bv_tr IHe ].
  - rewrite eta_Efun in Heq. destruct (eta_fds (add_funs f2 m) f2 cd) as [B' cd1] eqn:HB.
    destruct (eta (add_funs f2 m) e cd1) as [k' cd2] eqn:Hk. inv Heq.
    assert (Hn1 := eta_next_fds _ _ _ _ _ HB). assert (Hn2 := eta_next_exp _ _ _ _ _ Hk).
    rewrite !bound_var_Efun. eapply Union_Included; first [ bv_tr IHB | bv_tr IHe ].
  - simpl in Heq. unfold ret in Heq. inv Heq. now sets.
  - rewrite eta_Eprim_val in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ Hk).
    rewrite !bound_var_Eprim_val. eapply Union_Included; first [ now sets | bv_tr IHe ].
  - rewrite eta_Eprim in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ Hk).
    rewrite !bound_var_Eprim. eapply Union_Included; first [ now sets | bv_tr IHe ].
  - simpl in Heq. unfold ret in Heq. inv Heq. now sets.
  - destruct (eta_fds_Fcons m v t l e f5 cd) as [e' [cd1 [B' [cd2 [He [HB Heq']]]]]].
    rewrite Heq' in Heq. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ He). assert (Hn2 := eta_next_fds _ _ _ _ _ HB).
    set (cd3 := match returned_tag m e' with
                | Some (_, true) => snd (fresh "x"%bs (snd (fresh "eta"%bs cd2)))
                | _ => cd2
                end).
    assert (Hcd : (next_var cd2 <= next_var cd3)%positive /\
                  bound_var (eta_body m e' (next_var cd2) (Pos.succ (next_var cd2))) \subset
                  bound_var e' :|: frange (next_var cd2) (next_var cd3)).
    { unfold cd3, eta_body. destruct (returned_tag m e') as [[t' [|]] |].
      - rewrite eta_fresh_next. split; [ lia |].
        rewrite bound_var_Efun, bound_var_fundefs_Fcons, bound_var_Ehalt, apply_result_bv.
        normalize_bound_var. repeat normalize_sets.
        intros z Hz. destruct Hz as [z Hz | z Hz]; [ inv Hz; right; unfold Ensembles.In, frange; split; lia |].
        destruct Hz as [z Hz | z Hz]; [ inv Hz; right; unfold Ensembles.In, frange; split; lia | now left ].
      - split; [ lia | now sets ].
      - split; [ lia | now sets ]. }
    destruct Hcd as [Hn3 Hbody]. fold cd3.
    rewrite !bound_var_fundefs_Fcons. eapply Union_Included; [ now sets |].
    eapply Union_Included; [ now sets |]. eapply Union_Included.
    + eapply Included_trans; [ exact Hbody |]. eapply Union_Included.
      * eapply Included_trans; [ eapply IHe; eassumption |].
        eapply Union_Included; [ now sets |]. eapply Included_Union_preserv_r. eapply frange_mon; lia.
      * eapply Included_Union_preserv_r. eapply frange_mon; lia.
    + eapply Included_trans; [ eapply IHB; eassumption |].
      eapply Union_Included; [ now sets |]. eapply Included_Union_preserv_r. eapply frange_mon; lia.
  - simpl in Heq. unfold ret in Heq. inv Heq. now sets.
Qed.

Ltac fv_tr IH := first [ reflexivity | eapply IH; eassumption ].

Lemma eta_fv :
  (forall e m cd e' cd', eta m e cd = (e', cd') -> occurs_free e' \subset occurs_free e) /\
  (forall B m cd B' cd', eta_fds m B cd = (B', cd') -> occurs_free_fundefs B' \subset occurs_free_fundefs B).
Proof.
  exp_defs_induction IHe IHl IHB; intros m cd e'0 cd'0 Heq.
  - rewrite eta_Econstr in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    rewrite !occurs_free_Econstr. eapply Included_Union_compat; [ reflexivity |].
    eapply Included_Setminus_compat; fv_tr IHe.
  - simpl in Heq. unfold ret, bind in Heq. inv Heq. reflexivity.
  - destruct (eta m e cd) as [e1 cd1] eqn:He.
    destruct (eta_Ecase_shape m v l cd1) as [l' [cd2 [Hl _]]].
    rewrite (eta_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
    rewrite !occurs_free_Ecase_cons. eapply Included_Union_compat; [ reflexivity |].
    eapply Included_Union_compat; [ fv_tr IHe | fv_tr IHl ].
  - rewrite eta_Eproj in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    rewrite !occurs_free_Eproj. eapply Included_Union_compat; [ reflexivity |].
    eapply Included_Setminus_compat; fv_tr IHe.
  - rewrite eta_Eletapp in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    rewrite !occurs_free_Eletapp. eapply Included_Union_compat; [ reflexivity |].
    eapply Included_Setminus_compat; fv_tr IHe.
  - rewrite eta_Efun in Heq. destruct (eta_fds (add_funs f2 m) f2 cd) as [B' cd1] eqn:HB.
    destruct (eta (add_funs f2 m) e cd1) as [k' cd2] eqn:Hk. inv Heq.
    rewrite !occurs_free_Efun. eapply Included_Union_compat; [ fv_tr IHB |].
    eapply Included_Setminus_compat; [ fv_tr IHe |]. rewrite (eta_fds_names _ _ _ _ _ HB). reflexivity.
  - simpl in Heq. unfold ret in Heq. inv Heq. reflexivity.
  - rewrite eta_Eprim_val in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    rewrite !occurs_free_Eprim_val. eapply Included_Setminus_compat; fv_tr IHe.
  - rewrite eta_Eprim in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
    rewrite !occurs_free_Eprim. eapply Included_Union_compat; [ reflexivity |].
    eapply Included_Setminus_compat; fv_tr IHe.
  - simpl in Heq. unfold ret in Heq. inv Heq. reflexivity.
  - destruct (eta_fds_Fcons m v t l e f5 cd) as [e' [cd1 [B' [cd2 [He [HB Heq']]]]]].
    rewrite Heq' in Heq. inv Heq.
    rewrite !occurs_free_fundefs_Fcons. eapply Included_Union_compat.
    + eapply Included_Setminus_compat.
      * eapply Included_trans; [ eapply eta_body_fv | fv_tr IHe ].
      * rewrite (eta_fds_names _ _ _ _ _ HB). reflexivity.
    + eapply Included_Setminus_compat; [ fv_tr IHB | reflexivity ].
  - simpl in Heq. unfold ret in Heq. inv Heq. reflexivity.
Qed.

Lemma eta_bv_pt e m cd e' cd' z : eta m e cd = (e', cd') -> bound_var e' z ->
  bound_var e z \/ ((next_var cd <= z)%positive /\ (z < next_var cd')%positive).
Proof. intros H Hz. destruct (proj1 eta_bv _ _ _ _ _ H z Hz) as [z' Hb | z' Hb]; [ now left | right; exact Hb ]. Qed.

Lemma eta_fds_bv_pt B m cd B' cd' z : eta_fds m B cd = (B', cd') -> bound_var_fundefs B' z ->
  bound_var_fundefs B z \/ ((next_var cd <= z)%positive /\ (z < next_var cd')%positive).
Proof. intros H Hz. destruct (proj2 eta_bv _ _ _ _ _ H z Hz) as [z' Hb | z' Hb]; [ now left | right; exact Hb ]. Qed.

Lemma eta_body_bv_pt m e' g x z : bound_var (eta_body m e' g x) z -> bound_var e' z \/ z = g \/ z = x.
Proof.
  intros Hz. apply eta_body_bv in Hz. destruct Hz as [z Hz | z Hz]; [ destruct Hz as [z Hz | z Hz ] |].
  - now left.
  - inv Hz. now right; left.
  - inv Hz. now right; right.
Qed.

Lemma eta_ub :
  (forall e m cd e' cd', eta m e cd = (e', cd') -> unique_bindings e ->
     (forall z, bound_var e z -> (z < next_var cd)%positive) -> unique_bindings e') /\
  (forall B m cd B' cd', eta_fds m B cd = (B', cd') -> unique_bindings_fundefs B ->
     (forall z, bound_var_fundefs B z -> (z < next_var cd)%positive) -> unique_bindings_fundefs B').
Proof.
  exp_defs_induction IHe IHl IHB; intros m cd e'0 cd'0 Heq Hun Hlt.
  - rewrite eta_Econstr in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
    eapply UBound_Econstr; [| eapply IHe; [ eassumption | eassumption | intros; eapply Hlt; eauto ] ].
    intros Hb. destruct (eta_bv_pt _ _ _ _ _ _ Hk Hb) as [Hb' | [Hle _]]; [ contradiction |].
    assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; eauto). lia.
  - simpl in Heq. unfold ret, bind in Heq. inv Heq. assumption.
  - destruct (eta m e cd) as [e1 cd1] eqn:He.
    destruct (eta_Ecase_shape m v l cd1) as [l' [cd2 [Hl _]]].
    rewrite (eta_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ He). assert (Hn2 := eta_next_exp _ _ _ _ _ Hl).
    inv Hun. match goal with H : Disjoint _ (bound_var e) (bound_var (Ecase v l)) |- _ => rename H into Hdis end.
    assert (Hlte : forall z, bound_var e z -> (z < next_var cd)%positive).
    { intros z Hz. eapply Hlt. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now left. }
    assert (Hltl : forall z, bound_var (Ecase v l) z -> (z < next_var cd)%positive).
    { intros z Hz. eapply Hlt. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now right. }
    eapply UBound_Ecase2.
    + eapply IHl; [ eassumption | eassumption | intros z Hz; specialize (Hltl _ Hz); lia ].
    + eapply IHe; eassumption.
    + constructor. intros z0 [z Hz1 Hz2].
      destruct (eta_bv_pt _ _ _ _ _ _ He Hz1) as [Hb1 | [Hle1 Hlt1]];
        destruct (eta_bv_pt _ _ _ _ _ _ Hl Hz2) as [Hb2 | [Hle2 Hlt2]].
      * eapply Hdis. constructor; eassumption.
      * specialize (Hlte _ Hb1). lia.
      * specialize (Hltl _ Hb2). lia.
      * lia.
  - rewrite eta_Eproj in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
    eapply UBound_Eproj; [| eapply IHe; [ eassumption | eassumption | intros; eapply Hlt; eauto ] ].
    intros Hb. destruct (eta_bv_pt _ _ _ _ _ _ Hk Hb) as [Hb' | [Hle _]]; [ contradiction |].
    assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; eauto). lia.
  - rewrite eta_Eletapp in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
    eapply UBound_Eletapp; [| eapply IHe; [ eassumption | eassumption | intros; eapply Hlt; eauto ] ].
    intros Hb. destruct (eta_bv_pt _ _ _ _ _ _ Hk Hb) as [Hb' | [Hle _]]; [ contradiction |].
    assert (Hv : (x < next_var cd)%positive) by (eapply Hlt; eauto). lia.
  - rewrite eta_Efun in Heq. destruct (eta_fds (add_funs f2 m) f2 cd) as [B' cd1] eqn:HB.
    destruct (eta (add_funs f2 m) e cd1) as [k' cd2] eqn:Hk. inv Heq.
    assert (Hn1 := eta_next_fds _ _ _ _ _ HB). assert (Hn2 := eta_next_exp _ _ _ _ _ Hk).
    inv Hun. match goal with H : Disjoint _ (bound_var e) (bound_var_fundefs f2) |- _ => rename H into Hdis end.
    assert (Hlte : forall z, bound_var e z -> (z < next_var cd)%positive) by (intros; eapply Hlt; eauto).
    assert (HltB : forall z, bound_var_fundefs f2 z -> (z < next_var cd)%positive) by (intros; eapply Hlt; eauto).
    eapply UBound_Efun.
    + eapply IHe; [ eassumption | eassumption | intros z Hz; specialize (Hlte _ Hz); lia ].
    + eapply IHB; eassumption.
    + constructor. intros z0 [z Hz1 Hz2].
      destruct (eta_bv_pt _ _ _ _ _ _ Hk Hz1) as [Hb1 | [Hle1 Hlt1]];
        destruct (eta_fds_bv_pt _ _ _ _ _ _ HB Hz2) as [Hb2 | [Hle2 Hlt2]].
      * eapply Hdis. constructor; eassumption.
      * specialize (Hlte _ Hb1). lia.
      * specialize (HltB _ Hb2). lia.
      * lia.
  - simpl in Heq. unfold ret in Heq. inv Heq. assumption.
  - rewrite eta_Eprim_val in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
    eapply UBound_Eprim_val; [| eapply IHe; [ eassumption | eassumption | intros; eapply Hlt; eauto ] ].
    intros Hb. destruct (eta_bv_pt _ _ _ _ _ _ Hk Hb) as [Hb' | [Hle _]]; [ contradiction |].
    assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; eauto). lia.
  - rewrite eta_Eprim in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
    eapply UBound_Eprim; [| eapply IHe; [ eassumption | eassumption | intros; eapply Hlt; eauto ] ].
    intros Hb. destruct (eta_bv_pt _ _ _ _ _ _ Hk Hb) as [Hb' | [Hle _]]; [ contradiction |].
    assert (Hv : (v < next_var cd)%positive) by (eapply Hlt; eauto). lia.
  - simpl in Heq. unfold ret in Heq. inv Heq. assumption.
  - destruct (eta_fds_Fcons m v t l e f5 cd) as [e' [cd1 [B' [cd2 [He [HB Heq']]]]]].
    rewrite Heq' in Heq. inv Heq.
    assert (Hn1 := eta_next_exp _ _ _ _ _ He). assert (Hn2 := eta_next_fds _ _ _ _ _ HB).
    inversion Hun as [? ? ? ? ? Hfe HfB Hxe HxB HeB Hfx Hnd Hue HuB |]; subst.
    assert (Hlte : forall z, bound_var e z -> (z < next_var cd)%positive) by (intros; eapply Hlt; eauto).
    assert (HltB : forall z, bound_var_fundefs f5 z -> (z < next_var cd)%positive) by (intros; eapply Hlt; eauto).
    assert (Hltf : (v < next_var cd)%positive) by (eapply Hlt; constructor; now left).
    assert (Hltx : forall z, List.In z l -> (z < next_var cd)%positive) by (intros; eapply Hlt; constructor; now right).
    assert (Hbody : forall z, bound_var (eta_body m e' (next_var cd2) (Pos.succ (next_var cd2))) z ->
                    bound_var e z \/ ((next_var cd <= z)%positive /\ (z < next_var cd1)%positive) \/
                    (next_var cd2 <= z)%positive).
    { intros z Hz. destruct (eta_body_bv_pt _ _ _ _ _ Hz) as [Hz' | [-> | ->]].
      - destruct (eta_bv_pt _ _ _ _ _ _ He Hz') as [Hb | Hr]; [ now left | now right; left ].
      - right; right; lia.
      - right; right; lia. }
    assert (HB' : forall z, bound_var_fundefs B' z ->
                       bound_var_fundefs f5 z \/ ((next_var cd1 <= z)%positive /\ (z < next_var cd2)%positive)).
    { intros z Hz. eapply eta_fds_bv_pt; eassumption. }
    eapply UBound_Fcons.
    + intros Hb. destruct (Hbody _ Hb) as [Hb' | [Hr | Hr]]; [ contradiction | lia | lia ].
    + intros Hb. destruct (HB' _ Hb) as [Hb' | Hr]; [ contradiction | lia ].
    + constructor. intros z0 [z Hz1 Hz2]. assert (Hz := Hltx z Hz2).
      destruct (Hbody _ Hz1) as [Hb' | [Hr | Hr]]; [ eapply Hxe; constructor; eassumption | lia | lia ].
    + constructor. intros z0 [z Hz1 Hz2]. assert (Hz := Hltx z Hz2).
      destruct (HB' _ Hz1) as [Hb' | Hr]; [ eapply HxB; constructor; eassumption | lia ].
    + constructor. intros z0 [z Hz1 Hz2].
      destruct (Hbody _ Hz1) as [Hb1 | [Hr1 | Hr1]]; destruct (HB' _ Hz2) as [Hb2 | Hr2].
      * eapply HeB; constructor; eassumption.
      * specialize (Hlte _ Hb1). lia.
      * specialize (HltB _ Hb2). lia.
      * lia.
      * specialize (HltB _ Hb2). lia.
      * lia.
    + assumption.
    + assumption.
    + assert (Hue' : unique_bindings e') by (eapply IHe; eassumption).
      unfold eta_body. destruct (returned_tag m e') as [[t' [|]] |]; [| assumption | assumption ].
      assert (Hbe' : forall z, bound_var (apply_result t' (Pos.succ (next_var cd2)) e') z -> (z < next_var cd2)%positive).
      { intros z Hz. apply (proj1 (apply_result_bv _ _ _)) in Hz.
        destruct (eta_bv_pt _ _ _ _ _ _ He Hz) as [Hb' | Hr]; [ specialize (Hlte _ Hb'); lia | lia ]. }
      eapply UBound_Efun; [ constructor | |].
      * eapply UBound_Fcons.
        -- intros Hb. specialize (Hbe' _ Hb). lia.
        -- intros Hb. inv Hb.
        -- constructor. intros z0 [z Hz1 Hz2]. destruct Hz2 as [<- | []]. specialize (Hbe' _ Hz1). lia.
        -- constructor. intros z0 [z Hz1 Hz2]. inv Hz1.
        -- constructor. intros z0 [z Hz1 Hz2]. inv Hz2.
        -- intros Hc. destruct Hc as [Hc | []]. lia.
        -- constructor; [ intros [] | constructor ].
        -- eapply apply_result_ub. assumption.
        -- constructor.
      * constructor. intros z0 [z Hz1 Hz2]. inv Hz1.
    + eapply IHB; [ eassumption | eassumption | intros z Hz; specialize (HltB _ Hz); lia ].
  - simpl in Heq. unfold ret in Heq. inv Heq. assumption.
Qed.

(** * Semantics *)

Lemma esize_find_def f B t xs e : find_def f B = Some (t, xs, e) -> esize e <= esize_fds B.
Proof.
  induction B as [g t' ys e' B IH |]; intros H; [| discriminate ].
  simpl in H. destruct (M.elt_eq f g); [ inv H; simpl; lia | specialize (IH H); simpl; lia ].
Qed.

Lemma add_funs_get_None B m z : ~ name_in_fundefs B z -> M.get z m = None -> M.get z (add_funs B m) = None.
Proof.
  revert m. induction B as [g t' ys e' B IH |]; intros m Hn Hm; [| assumption ].
  simpl. eapply IH; [ intros Hc; apply Hn; now right |].
  rewrite M.gso; [ assumption |]. intros ->. apply Hn. now left.
Qed.

Lemma find_tag_nth_map_ar t' x bs c e n :
  find_tag_nth bs c e n ->
  find_tag_nth (List.map (fun b => (fst b, apply_result t' x (snd b))) bs) c (apply_result t' x e) n.
Proof. induction 1; simpl; constructor; eauto. Qed.

Lemma Forall2_fst_map_ar t' x (bs : list (ctor_tag * exp)) :
  Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') bs
          (List.map (fun b => (fst b, apply_result t' x (snd b))) bs).
Proof. induction bs as [| [c e] bs IH]; simpl; constructor; auto. Qed.

Lemma Forall2_fst_trans (bs1 bs2 bs3 : list (ctor_tag * exp)) :
  Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') bs1 bs2 ->
  Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') bs2 bs3 ->
  Forall2 (fun (p p' : ctor_tag * exp) => fst p = fst p') bs1 bs3.
Proof.
  intros H1. revert bs3. induction H1; intros bs3 H2; inv H2; constructor; [ congruence | eauto ].
Qed.

Lemma ub_Ecase_In x bs c e : unique_bindings (Ecase x bs) -> List.In (c, e) bs -> unique_bindings e.
Proof.
  induction bs as [| [c' e'] bs IH]; intros Hun Hin; [ simpl in Hin; contradiction |].
  inv Hun. destruct Hin as [Heq | Hin]; [ inv Heq; assumption | eauto ].
Qed.

Lemma fv_Ecase_In x bs c e z : occurs_free e z -> List.In (c, e) bs -> occurs_free (Ecase x bs) z.
Proof.
  induction bs as [| [c' e'] bs IH]; intros Hz Hin; [ simpl in Hin; contradiction |].
  destruct Hin as [Heq | Hin]; [ inv Heq; now constructor | eapply Free_Ecase3; eauto ].
Qed.

Section EtaSem.

  Context (cenv : ctor_env) (G : nat).

  Local Notation PG := (inline_bound G G).

  (* What the proof needs of a source term and its environment *)
  Definition eta_pre (m : fun_map) (cd : comp_data) (e : exp) (rho : env) :=
    esize e <= G /\
    unique_bindings e /\
    (forall z, (bound_var e :|: occurs_free e) z -> (z < next_var cd)%positive) /\
    (forall z, bound_var e z -> M.get z m = None) /\
    fm_inv m rho.

  Definition fds_pre (m : fun_map) (cd : comp_data) (B : fundefs) (rho : env) :=
    esize_fds B <= G /\
    unique_bindings_fundefs B /\
    (forall z, (bound_var_fundefs B :|: occurs_free_fundefs B) z -> (z < next_var cd)%positive) /\
    (forall z, bound_var_fundefs B z -> M.get z m = None) /\
    fm_inv m rho.

  Definition clos_rel (k : nat) :=
    forall B m cd B' cd' rho1 rho2,
      eta_fds (add_funs B m) B cd = (B', cd') ->
      fds_pre m cd B rho1 ->
      preord_env_P cenv PG (occurs_free_fundefs B) k rho1 rho2 ->
      forall f, preord_val cenv PG k (Vfun rho1 B f) (Vfun rho2 B' f).

  Definition eta_rel (k : nat) :=
    forall e m cd e' cd' rho1 rho2,
      eta m e cd = (e', cd') ->
      eta_pre m cd e rho1 ->
      preord_env_P cenv PG (occurs_free e) k rho1 rho2 ->
      preord_exp cenv PG PG k (e, rho1) (e', rho2).

  Lemma clos_env k B m cd B' cd' rho1 rho2 :
    clos_rel k ->
    eta_fds (add_funs B m) B cd = (B', cd') ->
    fds_pre m cd B rho1 ->
    preord_env_P cenv PG (occurs_free_fundefs B) k rho1 rho2 ->
    forall S, preord_env_P cenv PG (S \\ name_in_fundefs B) k rho1 rho2 ->
         preord_env_P cenv PG S k (def_funs B B rho1 rho1) (def_funs B' B' rho2 rho2).
  Proof.
    intros Hclos HB Hpre HenvB S Henv z Hz v Hget.
    destruct (Decidable_name_in_fundefs B) as [Hdec]. destruct (Hdec z) as [Hn | Hn].
    - rewrite def_funs_eq in Hget by assumption. inv Hget.
      eexists. rewrite def_funs_eq; [ split; [ reflexivity |] |].
      + eapply Hclos; eassumption.
      + eapply (eta_fds_names _ _ _ _ _ HB). assumption.
    - rewrite def_funs_neq in Hget by assumption.
      edestruct Henv as [v2 [Hget2 Hv]]; [ split; eassumption | eassumption |].
      eexists. split; [| eassumption ]. rewrite def_funs_neq; [ assumption |].
      intros Hc. apply Hn. eapply (eta_fds_names _ _ _ _ _ HB). assumption.
  Qed.

  Lemma bound_var_Ecase_In z c e bs : bound_var e z -> List.In (c, e) bs -> bound_var (Ecase z bs) z \/ True.
  Proof. auto. Qed.

  (* The target runs the code of the source again, after the call of the new closure *)
  Lemma replay i :
    clos_rel i ->
    forall b m cd b' cd' rho1 rho2 c1 v1 cout1 t' bb x,
      eta m b cd = (b', cd') ->
      returned_tag m b' = Some (t', bb) ->
      bstep_fuel cenv rho1 b c1 (Res v1) cout1 ->
      eta_pre m cd b rho1 ->
      preord_env_P cenv PG (occurs_free b) i rho1 rho2 ->
      ~ bound_var b' x ->
      (exists rhoh Bh h xh eh, v1 = Vfun rhoh Bh h /\ find_def h Bh = Some (t', [xh], eh)) /\
      exists hv rho2e v2,
        M.get hv rho2e = Some v2 /\ preord_val cenv PG i v1 v2 /\
        M.get x rho2e = M.get x rho2 /\
        (forall j e rho, preord_exp cenv PG PG j (e, rho) (Eapp hv t' [x], rho2e) ->
                    preord_exp cenv PG PG j (e, rho) (apply_result t' x b', rho2)).
  Proof.
    intros Hclos b. remember (esize b) as n eqn:Hn. revert b Hn.
    induction n as [n IHn] using lt_wf_rec1.
    intros b Hn m cd b'0 cd'0 rho1 rho2 c1 v1 cout1 t' bb x Heq Hrt Hstep Hpre Henv Hx.
    destruct Hpre as [Hsz [Hun [Hlt [Hdom Hfm]]]].
    destruct b.
    - (* Econstr *)
      rewrite eta_Econstr in Heq. destruct (eta m b cd) as [k' cd1] eqn:Hk. inv Heq.
      destruct l; [| simpl in Hrt; discriminate ]. simpl in Hrt.
      inv Hstep. match goal with H : bstep _ _ _ _ _ _ |- _ => inv H end.
      match goal with H : get_list [] _ = Some _ |- _ => simpl in H; inv H end.
      inv Hun.
      edestruct (IHn (esize b)) with (rho2 := M.set v (Vconstr c []) rho2)
        as [Hclo [hv [rho2e [v2 [Hget2 [Hval [Hxe Hsteps]]]]]]];
        [ try subst n; simpl; lia | reflexivity | exact Hk | exact Hrt | eassumption | | | |].
      + split; [ simpl in Hsz; lia |]. split; [ assumption |]. split.
        * intros z Hz. eapply Hlt. destruct Hz as [z Hz | z Hz]; [ left; now constructor |].
          destruct (Pos.eq_dec z v) as [-> | Hneq]; [ left; now constructor | right; now constructor ].
        * split; [ intros z Hz; eapply Hdom; now constructor |].
          eapply fm_inv_set; [ assumption | eapply Hdom; now constructor ].
      + eapply preord_env_P_extend.
        * eapply preord_env_P_antimon; [ eassumption |]. intros z [Hz Hzn]. constructor; [ intros Hc; apply Hzn; now inv Hc | assumption ].
        * rewrite preord_val_eq. simpl. split; [ reflexivity | constructor ].
      + intros Hc. apply Hx. now constructor.
      + split; [ assumption |]. exists hv, rho2e, v2. split; [ assumption | split; [ assumption | split ] ].
        * rewrite Hxe, M.gso; [ reflexivity |]. intros ->. apply Hx. now constructor.
        * intros j e rho Hexp. simpl. eapply preord_exp_Econstr_r'; [ reflexivity |]. now eapply Hsteps.
    - (* Ecase *)
      destruct (eta_Ecase_shape m v l cd) as [l' [cd2 [Hl Hfst]]].
      rewrite Hl in Heq. inv Heq.
      inv Hstep. match goal with H : bstep _ _ _ _ _ _ |- _ => inv H end.
      match goal with H : find_tag_nth l _ ?e _ |- _ => rename H into Hfind; rename e into eb end.
      match goal with H : caseConsistent _ l _ |- _ => rename H into Hcc end.
      match goal with H : M.get v rho1 = Some (Vconstr _ _) |- _ => rename H into Hgetv end.
      edestruct eta_Ecase_find as [cdb [eb' [cdb' [Heb [Hfind' [Hle1 Hle2]]]]]]; [ exact Hl | exact Hfind |].
      assert (Hin := find_tag_nth_In_patterns _ _ _ _ Hfind).
      assert (Hin' := find_tag_nth_In_patterns _ _ _ _ Hfind').
      edestruct returned_tag_Ecase_In as [bb' Hrt']; [ exact Hrt | exact Hin' |].
      edestruct (Henv v) as [w2 [Hgetv2 Hw]]; [ now constructor | eassumption |].
      rewrite preord_val_eq in Hw. destruct w2; try contradiction. destruct Hw as [<- Hall].
      edestruct (IHn (esize eb)) with (rho2 := rho2)
        as [Hclo [hv [rho2e [v2 [Hget2 [Hval [Hxe Hsteps]]]]]]];
        [ try subst n; eapply esize_Ecase_In; eassumption | reflexivity | exact Heb | exact Hrt' | eassumption | | | |].
      + split; [ assert (Hs := esize_Ecase_In v l _ _ Hin); lia |].
        split; [ eapply ub_Ecase_In; eassumption |]. split.
        * intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hlt.
          destruct Hz as [z Hz | z Hz]; [ left; econstructor; eassumption | right; eapply fv_Ecase_In; eassumption ].
        * split; [ intros z Hz; eapply Hdom; econstructor; eassumption | assumption ].
      + eapply preord_env_P_antimon; [ eassumption |]. intros z Hz. eapply fv_Ecase_In; eassumption.
      + intros Hc. apply Hx. econstructor; eassumption.
      + split; [ assumption |]. exists hv, rho2e, v2.
        split; [ assumption | split; [ assumption | split; [ assumption |] ] ].
        intros j e0 rho Hexp. simpl.
        eapply preord_exp_Ecase_r; [ eassumption | | eapply find_tag_nth_map_ar; eassumption | now eapply Hsteps ].
        eapply caseConsistent_same_ctor_tags; [| eassumption ].
        eapply Forall2_fst_trans; [ exact Hfst | eapply Forall2_fst_map_ar ].
    - (* Eproj *)
      rewrite eta_Eproj in Heq. destruct (eta m b cd) as [k' cd1] eqn:Hk. inv Heq. simpl in Hrt.
      inv Hstep. match goal with H : bstep _ _ _ _ _ _ |- _ => inv H end.
      inv Hun.
      match goal with H : M.get v0 rho1 = Some (Vconstr _ _) |- _ => rename H into Hgety end.
      match goal with H : nthN _ n0 = Some ?w |- _ => rename H into Hnth; rename w into vv1 end.
      edestruct (Henv v0) as [w2 [Hgety2 Hw]]; [ now constructor | eassumption |].
      rewrite preord_val_eq in Hw. destruct w2; try contradiction. destruct Hw as [<- Hall].
      edestruct (Forall2_nthN _ _ _ _ _ Hall Hnth) as [vv2 [Hnth2 Hvv]].
      edestruct (IHn (esize b)) with (rho2 := M.set v vv2 rho2)
        as [Hclo [hv [rho2e [v2 [Hget2 [Hval [Hxe Hsteps]]]]]]];
        [ try subst n; simpl; lia | reflexivity | exact Hk | exact Hrt | eassumption | | | |].
      + split; [ simpl in Hsz; lia |]. split; [ assumption |]. split.
        * intros z Hz. eapply Hlt. destruct Hz as [z Hz | z Hz]; [ left; now constructor |].
          destruct (Pos.eq_dec z v) as [-> | Hneq]; [ left; now constructor | right; now constructor ].
        * split; [ intros z Hz; eapply Hdom; now constructor |].
          eapply fm_inv_set; [ assumption | eapply Hdom; now constructor ].
      + eapply preord_env_P_extend; [| eassumption ].
        eapply preord_env_P_antimon; [ eassumption |]. intros z [Hz Hzn].
        eapply Free_Eproj2; [ intros Hc; apply Hzn; now inv Hc | assumption ].
      + intros Hc. apply Hx. now constructor.
      + split; [ assumption |]. exists hv, rho2e, v2. split; [ assumption | split; [ assumption | split ] ].
        * rewrite Hxe, M.gso; [ reflexivity |]. intros ->. apply Hx. now constructor.
        * intros j e rho Hexp. simpl. eapply preord_exp_Eproj_r; [ eassumption | eassumption |]. now eapply Hsteps.
    - (* Eletapp *)
      rewrite eta_Eletapp in Heq. destruct (eta m b cd) as [k' cd1] eqn:Hk. inv Heq. simpl in Hrt. discriminate.
    - (* Efun *)
      rewrite eta_Efun in Heq. destruct (eta_fds (add_funs f m) f cd) as [B' cd1] eqn:HB.
      destruct (eta (add_funs f m) b cd1) as [k' cd2] eqn:Hk. inv Heq.
      simpl in Hrt. rewrite (eta_fds_add_funs _ _ _ _ _ _ HB) in Hrt.
      assert (Hn1 := eta_next_fds _ _ _ _ _ HB).
      inv Hstep. match goal with H : bstep _ _ _ _ _ _ |- _ => inv H end.
      inv Hun. match goal with H : Disjoint _ (bound_var b) (bound_var_fundefs f) |- _ => rename H into Hdis end.
      assert (Hpref : fds_pre m cd f rho1).
      { split; [ simpl in Hsz; lia |]. split; [ assumption |]. split.
        - intros z Hz. eapply Hlt. destruct Hz as [z Hz | z Hz]; [ left; now constructor | right; now eapply Free_Efun2 ].
        - split; [ intros z Hz; eapply Hdom; now constructor | assumption ]. }
      assert (HenvB : preord_env_P cenv PG (occurs_free_fundefs f) i rho1 rho2).
      { eapply preord_env_P_antimon; [ eassumption |]. intros z Hz. now eapply Free_Efun2. }
      edestruct (IHn (esize b)) with (rho2 := def_funs B' B' rho2 rho2)
        as [Hclo [hv [rho2e [v2 [Hget2 [Hval [Hxe Hsteps]]]]]]];
        [ try subst n; simpl; lia | reflexivity | exact Hk | exact Hrt | eassumption | | | |].
      + split; [ simpl in Hsz; lia |]. split; [ assumption |]. split.
        * intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hlt.
          destruct Hz as [z Hz | z Hz]; [ left; now eapply Bound_Efun2 |].
          destruct (Decidable_name_in_fundefs f) as [Hdec]. destruct (Hdec z) as [Hn' | Hn'].
          -- left. eapply Bound_Efun1. now eapply name_in_fundefs_bound_var_fundefs.
          -- right. now eapply Free_Efun1.
        * split.
          -- intros z Hz. eapply add_funs_get_None; [| eapply Hdom; now eapply Bound_Efun2 ].
             intros Hc. eapply Hdis. constructor; [ eassumption | now eapply name_in_fundefs_bound_var_fundefs ].
          -- eapply fm_inv_def_funs; assumption.
      + eapply clos_env; [ eassumption | eassumption | eassumption | eassumption |].
        eapply preord_env_P_antimon; [ exact Henv |]. intros z [Hz Hzn]. now eapply Free_Efun1.
      + intros Hc. apply Hx. now eapply Bound_Efun2.
      + split; [ assumption |]. exists hv, rho2e, v2. split; [ assumption | split; [ assumption | split ] ].
        * rewrite Hxe. rewrite def_funs_neq; [ reflexivity |]. intros Hc. apply Hx.
          eapply Bound_Efun1. eapply name_in_fundefs_bound_var_fundefs. eassumption.
        * intros j e0 rho Hexp. simpl. eapply preord_exp_Efun_r'. now eapply Hsteps.
    - (* Eapp *)
      simpl in Heq. unfold ret in Heq. inv Heq. simpl in Hrt. discriminate.
    - (* Eprim_val *)
      rewrite eta_Eprim_val in Heq. destruct (eta m b cd) as [k' cd1] eqn:Hk. inv Heq. simpl in Hrt. discriminate.
    - (* Eprim *)
      rewrite eta_Eprim in Heq. destruct (eta m b cd) as [k' cd1] eqn:Hk. inv Heq. simpl in Hrt. discriminate.
    - (* Ehalt *)
      simpl in Heq. unfold ret in Heq. inv Heq. simpl in Hrt.
      destruct (M.get v m) as [[t0 [| [|]]] |] eqn:Hm; try discriminate. inv Hrt.
      inv Hstep. match goal with H : bstep _ _ _ _ _ _ |- _ => inv H end.
      edestruct (Hfm v) as [rhoc [B [xs [eh [Hgetv [Hfd Hlen]]]]]]; [ eassumption |].
      match goal with H : M.get v rho1 = Some v1 |- _ => rewrite Hgetv in H; inv H end.
      destruct xs as [| xh [|]]; try discriminate.
      split; [ do 5 eexists; split; [ reflexivity | eassumption ] |].
      edestruct (Henv v) as [w2 [Hgetv2 Hw]]; [ now constructor | eassumption |].
      exists v, rho2, w2. split; [ assumption | split; [ assumption | split; [ reflexivity |] ] ].
      intros j e0 rho Hexp. exact Hexp.
  Qed.

  (* A function whose body was replaced by a new closure *)
  Lemma eta_expanded k b m cd b' cd' rho1 rho2 t' g :
    (forall i, i < k -> clos_rel i) ->
    eta m b cd = (b', cd') ->
    returned_tag m b' = Some (t', true) ->
    eta_pre m cd b rho1 ->
    preord_env_P cenv PG (occurs_free b) k rho1 rho2 ->
    (next_var cd' <= g)%positive ->
    preord_exp cenv PG PG k (b, rho1)
               (Efun (Fcons g t' [Pos.succ g] (apply_result t' (Pos.succ g) b') Fnil) (Ehalt g), rho2).
  Proof.
    intros Hclos Heq Hrt Hpre Henv Hg v1 c1 cout1 Hleq Hstep.
    assert (Hleq' : c1 <= k) by (unfold_all; simpl in *; lia). clear Hleq.
    assert (Hsp : is_spine b) by (eapply eta_spine; [ eassumption | eapply returned_tag_spine; eassumption ]).
    destruct (spine_cost _ _ _ _ _ _ Hstep Hsp) as [Hc1 Ha1].
    assert (Hsz : esize b <= G) by apply Hpre.
    assert (Hn := eta_next_exp _ _ _ _ _ Heq).
    destruct cout1 as [tt1 aa1]. simpl in Ha1. subst aa1.
    destruct v1 as [| v1].
    - exists OOT, 0, <0>. split; [ econstructor 1; unfold_all; simpl; lia |].
      split; [ ib_lia | exact I ].
    - assert (Hc1pos : 1 <= c1) by (inv Hstep; unfold_all; simpl; lia).
      assert (Hxb : ~ bound_var b' (Pos.succ g)).
      { intros Hb. destruct (eta_bv_pt _ _ _ _ _ _ Heq Hb) as [Hb' | [_ Hr]]; [| lia ].
        destruct Hpre as [_ [_ [Hlt _]]]. assert (Hz := Hlt _ (Union_introl _ _ _ _ Hb')). lia. }
      edestruct (replay (k - c1)) with (rho2 := rho2) as [[rhoh [Bh [h [xh [eh [Hv1 Hfh]]]]]] _];
        [ eapply Hclos; lia | exact Heq | exact Hrt | exact Hstep | exact Hpre
        | eapply preord_env_P_monotonic; [| exact Henv ]; lia | exact Hxb |].
      subst v1.
      eexists (Res _), _, _. split.
      { eapply bstep_fuel_run_eq; [ econstructor | reflexivity | reflexivity ].
        eapply bstep_fuel_run_eq; [ econstructor | reflexivity | reflexivity ].
        simpl. rewrite M.gss. reflexivity. }
      split; [ ib_lia |].
      simpl. rewrite preord_val_eq. intros vs1 vs2 j tt xs1 e1 rho1' Hlen Hf1 Hset1.
      rewrite Hfh in Hf1. injection Hf1 as <- <- <-.
      destruct vs1 as [| va1 [|]]; try (simpl in Hset1; discriminate).
      destruct vs2 as [| va2 [|]]; try (simpl in Hlen; discriminate).
      eexists [Pos.succ g], _, _. split; [ simpl; destruct (M.elt_eq g g); [ reflexivity | congruence ] |].
      split; [ reflexivity |].
      intros Hlt Hall.
      edestruct (replay (k - c1))
        with (rho2 := M.set (Pos.succ g) va2
                        (def_funs (Fcons g t' [Pos.succ g] (apply_result t' (Pos.succ g) b') Fnil)
                                  (Fcons g t' [Pos.succ g] (apply_result t' (Pos.succ g) b') Fnil) rho2 rho2))
        as [_ [hv [rho2e [v2 [Hget2 [Hval [Hxe Hsteps]]]]]]];
        [ eapply Hclos; lia | exact Heq | exact Hrt | exact Hstep | exact Hpre | | exact Hxb |].
      + intros z Hz w Hget. edestruct Henv as [w2 [Hget2 Hw]]; [ eassumption | eassumption |].
        exists w2. split; [| eapply preord_val_monotonic; [ eassumption | lia ] ].
        destruct Hpre as [_ [_ [Hltv _]]]. assert (Hzl := Hltv z (Union_intror _ _ _ _ Hz)).
        simpl. rewrite M.gso by lia. rewrite M.gso by lia. assumption.
      + eapply Hsteps.
        rewrite preord_val_eq in Hval. destruct v2 as [? ? | rho2h B2h h2 | ? | ?]; try contradiction.
        edestruct (Hval [va1] [va2] j t' [xh] eh rho1') as [xs2 [e2 [rho2h' [Hf2 [Hset2 Hbody]]]]];
          [ reflexivity | exact Hfh | exact Hset1 |].
        eapply preord_exp_Eapp_r; [ eassumption | | eassumption | symmetry; eassumption | eapply Hbody; [ lia | eassumption ] ].
        simpl. rewrite Hxe. rewrite M.gss. reflexivity.
  Qed.

  Lemma eta_pre_sub m cd cd' e e0 rho :
    eta_pre m cd e0 rho ->
    (next_var cd <= next_var cd')%positive ->
    esize e <= esize e0 -> unique_bindings e ->
    bound_var e \subset bound_var e0 -> occurs_free e \subset occurs_free e0 ->
    eta_pre m cd' e rho.
  Proof.
    intros [Hsz [Hun [Hlt [Hdom Hfm]]]] Hcd Hs Hu Hb Hf.
    split; [ lia |]. split; [ assumption |]. split.
    - intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hlt.
      destruct Hz as [z Hz | z Hz]; [ left; now apply Hb | right; now apply Hf ].
    - split; [ intros z Hz; eapply Hdom; now apply Hb | assumption ].
  Qed.

  Lemma eta_pre_bind m cd e e0 rho x v :
    eta_pre m cd e0 rho ->
    esize e <= esize e0 -> unique_bindings e ->
    bound_var e \subset bound_var e0 -> occurs_free e \subset occurs_free e0 :|: [set x] ->
    bound_var e0 x ->
    eta_pre m cd e (M.set x v rho).
  Proof.
    intros [Hsz [Hun [Hlt [Hdom Hfm]]]] Hs Hu Hb Hf Hx.
    split; [ lia |]. split; [ assumption |]. split.
    - intros z Hz. eapply Hlt.
      destruct Hz as [z Hz | z Hz]; [ left; now apply Hb |].
      apply Hf in Hz. destruct Hz as [z Hz | z Hz]; [ now right | inv Hz; now left ].
    - split; [ intros z Hz; eapply Hdom; now apply Hb |].
      eapply fm_inv_set; [ assumption |]. now eapply Hdom.
  Qed.

  Lemma clos_rel_all k : (forall j, j < k -> eta_rel j) -> clos_rel k.
  Proof.
    induction k as [k IHk] using lt_wf_rec1. intros Hrel.
    assert (Hclos : forall j, j < k -> clos_rel j)
      by (intros j Hj; eapply IHk; [ assumption | intros; eapply Hrel; lia ]).
    intros B m cd B' cd' rho1 rho2 HB Hpre Henv f. rewrite preord_val_eq.
    intros vs1 vs2 j t xs e1 rho1' Hlen Hf1 Hset1.
    edestruct eta_fds_find_def as [cdb [b' [cdb' [g [Hb [Hf2 [Hle1 [Hle2 Hg]]]]]]]]; [ exact HB | exact Hf1 |].
    edestruct (@set_lists_length val) with (rho' := def_funs B' B' rho2 rho2) as [rho2' Hset2];
      [ eassumption | symmetry; eassumption |].
    eexists xs, _, rho2'. split; [ exact Hf2 | split; [ now eauto |] ].
    intros Hlt Hall.
    assert (Hpre' := Hpre). destruct Hpre' as [Hsz [Hun [Hltv [Hdom Hfm]]]].
    assert (Hin := find_def_correct _ _ _ _ _ Hf1).
    edestruct unique_bindings_fun_in_fundefs as [Hun1 [Hf1b [Hf1x [Hdn [Hdxn [Hdx Hnd]]]]]];
      [ eassumption | eassumption |].
    assert (Hbv := fun_in_fundefs_bound_var_fundefs _ _ _ _ _ Hin).
    assert (Henvb : preord_env_P cenv PG (occurs_free e1) j rho1' rho2').
    { eapply preord_env_P_set_lists_l with (P1 := occurs_free e1 \\ FromList xs);
        [| | exact Hall | symmetry; exact Hset1 | exact Hset2 ].
      - eapply clos_env; [ eapply Hclos; lia | exact HB | exact Hpre
                         | eapply preord_env_P_monotonic; [| exact Henv ]; lia |].
        intros z [[Hz Hzx] Hzn] w Hget.
        edestruct Henv as [w2 [Hget2 Hw]]; [| eassumption |].
        + eapply occurs_free_in_fun in Hz; [| eassumption ].
          destruct Hz as [z Hz | z Hz]; [ contradiction |].
          destruct Hz as [z Hz | z Hz]; [ contradiction | assumption ].
        + eexists. split; [ eassumption | eapply preord_val_monotonic; [ eassumption | lia ] ].
      - intros z Hz Hfz. split; assumption. }
    assert (Hpreb : eta_pre (add_funs B m) cdb e1 rho1').
    { split; [ eapply Nat.le_trans; [ eapply esize_find_def; eassumption | assumption ] |].
      split; [ assumption |]. split.
      - intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hltv.
        destruct Hz as [z Hz | z Hz]; [ left; eapply Hbv; now right; right |].
        eapply occurs_free_in_fun in Hz; [| eassumption ].
        destruct Hz as [z Hz | z Hz]; [ left; eapply Hbv; now right; left |].
        destruct Hz as [z Hz | z Hz]; [ left; now eapply name_in_fundefs_bound_var_fundefs | now right ].
      - split.
        + intros z Hz. eapply add_funs_get_None.
          * intros Hc. eapply Hdn. constructor; eassumption.
          * eapply Hdom. eapply Hbv. now right; right.
        + eapply fm_inv_set_lists; [ eapply fm_inv_def_funs; eassumption | | symmetry; exact Hset1 ].
          intros z Hz. eapply add_funs_get_None.
          * intros Hc. eapply Hdxn. constructor; eassumption.
          * eapply Hdom. eapply Hbv. now right; left. }
    unfold eta_body. destruct (returned_tag (add_funs B m) b') as [[t' [|]] |] eqn:Hrt.
    - eapply eta_expanded; [ intros i Hi; eapply Hclos; lia | exact Hb | exact Hrt | exact Hpreb | exact Henvb | exact Hle2 ].
    - eapply Hrel; [ lia | exact Hb | exact Hpreb | exact Henvb ].
    - eapply Hrel; [ lia | exact Hb | exact Hpreb | exact Henvb ].
  Qed.

  Lemma eta_rel_all k : eta_rel k.
  Proof.
    induction k as [k IHk] using lt_wf_rec1. intros e. revert k IHk.
    induction e using exp_ind'; intros k IHk m cd e'0 cd'0 rho1 rho2 Heq Hpre Henv;
      assert (Hprops := inline_bound_compat cenv G G (le_n G)); destruct Hprops;
      assert (Hpre' := Hpre); destruct Hpre' as [Hsz [Hun [Hlt [Hdom Hfm]]]].
    - (* Econstr *)
      rewrite eta_Econstr in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      eapply preord_exp_constr_compat; [ now eauto | now eauto | | ].
      + eapply Forall2_same. intros z Hin. eapply Henv. now constructor.
      + intros j vs1 vs2 Hj Hall. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
        * eapply eta_pre_bind; [ eassumption | simpl; lia | assumption | | | now constructor ].
          -- intros z Hz. now constructor.
          -- intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |]. left. now constructor.
        * eapply preord_env_P_extend.
          -- eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
             normalize_occurs_free. sets.
          -- rewrite preord_val_eq. split; [ reflexivity | eassumption ].
    - (* Ecase [] *)
      simpl in Heq. unfold ret, bind in Heq. inv Heq. eapply preord_exp_case_nil_compat. now eauto.
    - (* Ecase *)
      destruct (eta m e cd) as [e1 cd1] eqn:He.
      destruct (eta_Ecase_shape m v l cd1) as [l' [cd2 [Hl Hfst]]].
      rewrite (eta_Ecase_cons _ _ _ _ _ _ _ _ _ _ He Hl) in Heq. inv Heq.
      assert (Hn1 := eta_next_exp _ _ _ _ _ He).
      inv Hun.
      eapply preord_exp_case_cons_compat; [ now eauto | now eauto | now eauto | exact Hfst | | | ].
      + eapply Henv. now constructor.
      + intros j Hj. eapply IHe; [ intros; eapply IHk; lia | exact He | |].
        * eapply eta_pre_sub; [ eassumption | reflexivity | simpl; lia | assumption | |].
          -- intros z Hz. econstructor; [ eassumption | now left ].
          -- intros z Hz. now eapply Free_Ecase2.
        * eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          intros z Hz. now eapply Free_Ecase2.
      + eapply IHe0; [ exact IHk | exact Hl | |].
        * eapply eta_pre_sub; [ eassumption | exact Hn1 | | assumption | |].
          -- assert (Hs := esize_Ecase_In v ((c, e) :: l) c e (or_introl eq_refl)). simpl in *. lia.
          -- intros z Hz. apply (proj2 (bound_var_Ecase_cons _ _ _ _)). now right.
          -- intros z Hz. now eapply Free_Ecase3.
        * eapply preord_env_P_antimon; [ eassumption |]. intros z Hz. now eapply Free_Ecase3.
    - (* Eproj *)
      rewrite eta_Eproj in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      eapply preord_exp_proj_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + intros j w1 w2 Hj Hw. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
        * eapply eta_pre_bind; [ eassumption | simpl; lia | assumption | | | now constructor ].
          -- intros z Hz. now constructor.
          -- intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |]. left. now constructor.
        * eapply preord_env_P_extend; [| eassumption ].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. sets.
    - (* Eletapp *)
      rewrite eta_Eletapp in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      eapply preord_exp_letapp_compat; [ now eauto | now eauto | now eauto | | | ].
      + eapply Henv. constructor. now left.
      + eapply Forall2_same. intros z Hin. eapply Henv. constructor. now right.
      + intros j w1 w2 Hj Hw. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
        * eapply eta_pre_bind; [ eassumption | simpl; lia | assumption | | | now constructor ].
          -- intros z Hz. now constructor.
          -- intros z Hz. destruct (Pos.eq_dec z x) as [-> | Hneq]; [ now right |]. left. now constructor.
        * eapply preord_env_P_extend; [| eassumption ].
          eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
          normalize_occurs_free. sets.
    - (* Efun *)
      rewrite eta_Efun in Heq. destruct (eta_fds (add_funs f2 m) f2 cd) as [B' cd1] eqn:HB.
      destruct (eta (add_funs f2 m) e cd1) as [k' cd2] eqn:Hk. inv Heq.
      assert (Hn1 := eta_next_fds _ _ _ _ _ HB).
      inv Hun. match goal with H : Disjoint _ (bound_var e) (bound_var_fundefs f2) |- _ => rename H into Hdis end.
      assert (Hpref : fds_pre m cd f2 rho1).
      { split; [ simpl in Hsz; lia |]. split; [ assumption |]. split.
        - intros z Hz. eapply Hlt. destruct Hz as [z Hz | z Hz]; [ left; now constructor | right; now eapply Free_Efun2 ].
        - split; [ intros z Hz; eapply Hdom; now constructor | assumption ]. }
      eapply preord_exp_fun_compat; [ now eauto | now eauto | ].
      eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
      + split; [ simpl in Hsz; lia |]. split; [ assumption |]. split.
        * intros z Hz. enough ((z < next_var cd)%positive) by lia. eapply Hlt.
          destruct Hz as [z Hz | z Hz]; [ left; now eapply Bound_Efun2 |].
          destruct (Decidable_name_in_fundefs f2) as [Hdec]. destruct (Hdec z) as [Hn' | Hn'].
          -- left. eapply Bound_Efun1. now eapply name_in_fundefs_bound_var_fundefs.
          -- right. now eapply Free_Efun1.
        * split.
          -- intros z Hz. eapply add_funs_get_None; [| eapply Hdom; now eapply Bound_Efun2 ].
             intros Hc. eapply Hdis. constructor; [ eassumption | now eapply name_in_fundefs_bound_var_fundefs ].
          -- eapply fm_inv_def_funs; assumption.
      + eapply clos_env; [ eapply clos_rel_all; intros; eapply IHk; lia | exact HB | exact Hpref | |].
        * eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| exact Henv ]; lia |].
          intros z Hz. now eapply Free_Efun2.
        * eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| exact Henv ]; lia |].
          intros z [Hz Hzn]. now eapply Free_Efun1.
    - (* Eapp *)
      simpl in Heq. unfold ret in Heq. inv Heq.
      eapply preord_exp_app_compat; [ now eauto | now eauto | | ].
      + eapply Henv. now constructor.
      + eapply Forall2_same. intros z Hin. eapply Henv. now constructor.
    - (* Eprim_val *)
      rewrite eta_Eprim_val in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq. inv Hun.
      eapply preord_exp_prim_val_compat; [ now eauto | now eauto | ].
      intros j Hj. eapply IHe; [ intros; eapply IHk; lia | exact Hk | |].
      + eapply eta_pre_bind; [ eassumption | simpl; lia | assumption | | | now constructor ].
        * intros z Hz. now constructor.
        * intros z Hz. destruct (Pos.eq_dec z v) as [-> | Hneq]; [ now right |]. left. now constructor.
      + eapply preord_env_P_extend; [| rewrite preord_val_eq; reflexivity ].
        eapply preord_env_P_antimon; [ eapply preord_env_P_monotonic; [| eassumption ]; lia |].
        normalize_occurs_free. sets.
    - (* Eprim *)
      rewrite eta_Eprim in Heq. destruct (eta m e cd) as [k' cd1] eqn:Hk. inv Heq.
      eapply preord_exp_prim_compat; [ now eauto |].
      eapply Forall2_same. intros z Hin. eapply Henv. now constructor.
    - (* Ehalt *)
      simpl in Heq. unfold ret in Heq. inv Heq.
      eapply preord_exp_halt_compat; [ now eauto | now eauto | ].
      eapply Henv. now constructor.
  Qed.

End EtaSem.

(** * The pass *)

Lemma eta_correct_top cenv e c :
  well_scoped e ->
  (max_var e 1 < next_var c)%positive ->
  exists e' c', eta (M.empty _) e c = (e', c') /\
    well_scoped e' /\ occurs_free e' \subset occurs_free e /\ (max_var e' 1 < next_var c')%positive /\
    forall k rho1 rho2,
      preord_env_P cenv (inline_bound (esize e) (esize e)) (occurs_free e) k rho1 rho2 ->
      preord_exp cenv (inline_bound (esize e) (esize e)) (inline_bound (esize e) (esize e)) k
                 (e, rho1) (e', rho2).
Proof.
  intros [Hun Hdis] Hmax.
  destruct (eta (M.empty _) e c) as [e' c'] eqn:Heq. exists e', c'. split; [ reflexivity |].
  assert (Hvars : forall z, (bound_var e :|: occurs_free e) z -> (z < next_var c)%positive).
  { intros z Hz. destruct Hz as [z Hz | z Hz].
    - eapply Pos.le_lt_trans; [ eapply bound_var_leq_max_var; eassumption | exact Hmax ].
    - eapply Pos.le_lt_trans; [ eapply occurs_free_leq_max_var; eassumption | exact Hmax ]. }
  assert (Hn := eta_next_exp _ _ _ _ _ Heq).
  assert (Hfv := proj1 eta_fv _ _ _ _ _ Heq).
  split; [ split |].
  - eapply (proj1 eta_ub); [ eassumption | eassumption | intros z Hz; eapply Hvars; now left ].
  - constructor. intros z0 [z Hb Hf]. apply Hfv in Hf.
    destruct (eta_bv_pt _ _ _ _ _ _ Heq Hb) as [Hb' | [Hle _]].
    + eapply Hdis. constructor; eassumption.
    + assert (Hz := Hvars z (Union_intror _ _ _ _ Hf)). lia.
  - split; [ assumption | split ].
    + assert (Hm := max_var_subset e'). destruct Hm as [z Hz | z Hz].
      * destruct (eta_bv_pt _ _ _ _ _ _ Heq Hz) as [Hb' | [_ Hr]]; [| assumption ].
        assert (Hz' := Hvars _ (Union_introl _ _ _ _ Hb')). lia.
      * apply Hfv in Hz. assert (Hz' := Hvars _ (Union_intror _ _ _ _ Hz)). lia.
    + intros k rho1 rho2 Henv. eapply eta_rel_all; [ exact Heq | | exact Henv ].
      split; [ lia |]. split; [ assumption |]. split; [ assumption |].
      split; [ intros; apply M.gempty |].
      intros h t n Hh. rewrite M.gempty in Hh. discriminate.
Qed.
