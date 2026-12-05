(** * Correctness of [gen_parse] / [gen_top] on printed inputs, in [eval_env_fuel] *)

From Stdlib Require Import List NArith Lia.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Erasure Require Import EAst.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem.
From CertiRocq.Compiler Require Import fo_print fo_sig string_value fo_gen.

Import ListNotations.
Local Open Scope list_scope.

Section Parse.
Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}.
Context (Σf : EAst.global_declarations).

(** ** Fuel-semantics helpers *)

Definition p_ev (ρ : env) (e : term) (r : result) : Prop :=
  exists f t, @eval_env_fuel trace Hf Ht Σf ρ e r f t.

Lemma p_ev_step ρ e r f t : @eval_env_step trace Hf Ht Σf ρ e r f t -> p_ev ρ e r.
Proof. intros H. do 2 eexists. now apply eval_step. Qed.

Lemma p_ev_rel ρ n v : nth_error ρ n = Some v -> p_ev ρ (tRel n) (Val v).
Proof. intros H. eapply p_ev_step. now constructor. Qed.

Lemma p_ev_lam ρ na b : p_ev ρ (tLambda na b) (Val (Clos_v ρ na b)).
Proof. eapply p_ev_step. constructor. Qed.

Lemma p_ev_fix ρ mfix i : p_ev ρ (tFix mfix i) (Val (ClosFix_v ρ mfix i)).
Proof. eapply p_ev_step. constructor. Qed.

Lemma p_ev_letin ρ na b t v r : p_ev ρ b (Val v) -> p_ev (v :: ρ) t r -> p_ev ρ (tLetIn na b t) r.
Proof. intros [? [? H1]] [? [? H2]]. eapply p_ev_step. econstructor; eauto. Qed.

Lemma p_ev_construct ρ ind c args vs :
  Forall2 (fun e v => p_ev ρ e (Val v)) args vs ->
  p_ev ρ (tConstruct ind c args) (Val (Con_v (dcon_of_con ind c) vs)).
Proof.
  intros H. enough (exists fs ts, @eval_fuel_many trace Hf Ht Σf ρ args vs fs ts) as [? [? Hm]].
  { eapply p_ev_step. econstructor; eauto. }
  induction H as [|e v args vs [? [? He]] _ [? [? IH]]].
  - do 2 eexists. constructor.
  - do 2 eexists. econstructor; eauto.
Qed.

Lemma p_ev_case ρ ind n mch brs c vs body r :
  p_ev ρ mch (Val (Con_v (dcon_of_con ind c) vs)) ->
  find_branch ind c #|vs| brs = Some body -> p_ev (List.rev vs ++ ρ) body r ->
  p_ev ρ (tCase (ind, n) mch brs) r.
Proof. intros [? [? H1]] hb [? [? H2]]. eapply p_ev_step. econstructor; eauto. Qed.

(** Applying a function value. *)
Definition p_app1 (f a : value) (r : result) : Prop :=
  match f with
  | Clos_v ρ _ b => p_ev (a :: ρ) b r
  | ClosFix_v ρ mfix i => exists na b, fix_body mfix i = Some (tLambda na b) /\ p_ev (a :: make_rec_env mfix ρ) b r
  | _ => False
  end.

Definition p_app2 (f a b : value) (r : result) : Prop := exists g, p_app1 f a (Val g) /\ p_app1 g b r.

Lemma p_ev_app ρ e1 e2 f a r : p_ev ρ e1 (Val f) -> p_ev ρ e2 (Val a) -> p_app1 f a r -> p_ev ρ (tApp e1 e2) r.
Proof.
  intros [? [? H1]] [? [? H2]] H3. destruct f; try contradiction.
  - destruct H3 as [? [? H3]]. eapply p_ev_step. eapply eval_App_step; eauto.
  - destruct H3 as [na [b [hb [? [? H3]]]]]. eapply p_ev_step. eapply eval_FixApp_step; eauto.
Qed.

Lemma p_ev_app2 ρ f a b fv av bv r :
  p_ev ρ f (Val fv) -> p_ev ρ a (Val av) -> p_ev ρ b (Val bv) -> p_app2 fv av bv r -> p_ev ρ (app2 f a b) r.
Proof. intros hf ha hb [g [h1 h2]]. unfold app2. eapply p_ev_app; [eapply p_ev_app|..]; eauto. Qed.

(** ** Levels: the environment of a level list [L] (level [l] is [nth_error L l]) *)

Lemma p_nth_rev {A} (L : list A) ρ l : l < #|L| -> nth_error (List.rev L ++ ρ) (#|L| - S l) = nth_error L l.
Proof.
  induction L as [|x L IH] using rev_ind; simpl; intros hl; [lia|].
  rewrite length_app in hl |- *. simpl in *. rewrite rev_app_distr. simpl.
  destruct (Nat.eq_dec l #|L|) as [->|hne].
  - replace (#|L| + 1 - S #|L|) with 0 by lia. simpl. now rewrite nth_error_app2, Nat.sub_diag by lia.
  - replace (#|L| + 1 - S l) with (S (#|L| - S l)) by lia. simpl.
    rewrite IH by lia. now rewrite nth_error_app1 by lia.
Qed.

Lemma p_ev_var ρ0 L d l v : d = #|L| -> nth_error L l = Some v -> p_ev (List.rev L ++ ρ0) (var d l) (Val v).
Proof.
  intros -> h. apply p_ev_rel. rewrite p_nth_rev; auto.
  apply nth_error_Some. congruence.
Qed.

Lemma p_nth_app {A} (L X : list A) l v : nth_error L l = Some v -> nth_error (L ++ X) l = Some v.
Proof. intros h. rewrite nth_error_app1; auto. apply nth_error_Some. congruence. Qed.

Lemma p_rev_cons2 {A} (L : list A) x y ρ : y :: x :: List.rev L ++ ρ = List.rev (L ++ [x; y]) ++ ρ.
Proof. now rewrite rev_app_distr. Qed.

Lemma p_rev_cons {A} (L : list A) x ρ : x :: List.rev L ++ ρ = List.rev (L ++ [x]) ++ ρ.
Proof. now rewrite rev_app_distr. Qed.

(** ** Strings *)

Definition p_byte (b : Byte.byte) : value := Con_v (dcon_of_con byte_ind (Byte.to_nat b)) [].

Fixpoint p_str (s : String.t) : value :=
  match s with
  | String.EmptyString => Con_v (dcon_of_con string_ind 0) []
  | String.String b s => Con_v (dcon_of_con string_ind 1) [p_byte b; p_str s]
  end.

Lemma p_str_fs s : p_str s = fs_of_tree (e_of_string s).
Proof. induction s as [|b s IH]; simpl; [reflexivity|]. now rewrite IH. Qed.

Lemma p_ev_byte ρ b : p_ev ρ (e_of_byte b) (Val (p_byte b)).
Proof. apply p_ev_construct. constructor. Qed.

Lemma p_ev_string ρ s : p_ev ρ (e_of_string s) (Val (p_str s)).
Proof. induction s; simpl; apply p_ev_construct; repeat constructor; auto using p_ev_byte. Qed.

Lemma p_ev_empty ρ : p_ev ρ e_empty (Val (p_str ""%bs)).
Proof. apply (p_ev_string ρ ""%bs). Qed.

Definition p_true := p_str "1"%bs.
Definition p_false := p_str ""%bs.

Lemma p_ev_true ρ : p_ev ρ e_true (Val p_true).
Proof. apply (p_ev_string ρ "1"%bs). Qed.

Lemma p_ev_false ρ : p_ev ρ e_false (Val p_false).
Proof. apply p_ev_empty. Qed.

(** A [String.t] case with branches for [""] and [String b s']. *)
Lemma p_ev_str_case ρ mch s nms e0 e1 r :
  #|nms| = 2 -> p_ev ρ mch (Val (p_str s)) ->
  (s = ""%bs -> p_ev ρ e0 r) ->
  (forall b s', s = String.String b s' -> p_ev (p_str s' :: p_byte b :: ρ) e1 r) ->
  p_ev ρ (tCase (string_ind, 0) mch [([], e0); (nms, e1)]) r.
Proof.
  intros hn hm h0 h1. destruct s as [|b s'].
  - eapply p_ev_case; [exact hm|reflexivity|]. simpl. auto.
  - eapply p_ev_case; [exact hm|simpl; now rewrite hn|]. simpl. auto.
Qed.

Lemma p_ev_str_if ρ c t e s r :
  p_ev ρ c (Val (p_str s)) ->
  (s = ""%bs -> p_ev ρ e r) ->
  (forall b s', s = String.String b s' -> p_ev (p_str s' :: p_byte b :: ρ) t r) ->
  p_ev ρ (str_if c t e) r.
Proof. intros. eapply p_ev_str_case; eauto. Qed.

Lemma p_make_rec_env mfix ρ :
  make_rec_env mfix ρ = List.rev (map (ClosFix_v ρ mfix) (seq 0 #|mfix|)) ++ ρ.
Proof.
  unfold make_rec_env. generalize #|mfix| as n. induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, map_app, rev_app_distr. simpl. now rewrite IH.
Qed.

Lemma p_find_branch ind c k brs nms b :
  nth_error brs c = Some (nms, b) -> #|nms| = k -> find_branch ind c k brs = Some b.
Proof.
  revert c. induction brs as [|[nms' b'] brs IH]; intros [|c] h hk; simpl in *; try discriminate.
  - injection h as -> ->. now rewrite hk, Nat.eqb_refl.
  - rewrite Nat.sub_0_r. auto.
Qed.

(** ** The parser fix *)

Section Fix.
Context (sig : fo_sig) (A : fo_ty) (ρ0 : env).

Definition p_bodies : list term :=
  map (fun e => parse_body sig (fix_size sig) e.1 e.2) sig ++
  [beq_body #|sig| (fix_size sig); hi_body #|sig| (fix_size sig); neq_body #|sig| (fix_size sig);
   spec_body #|sig| (fix_size sig); top_body sig A].

Definition p_mfix := map (fun b => {| dname := nNamed "parse"; dbody := b; rarg := 0 |}) p_bodies.

Lemma p_parse_fix j : parse_fix sig A j = tFix p_mfix j.
Proof. reflexivity. Qed.

Definition p_F j := ClosFix_v ρ0 p_mfix j.
Definition p_Fs := map p_F (seq 0 (fix_size sig)).

Lemma p_len_mfix : #|p_mfix| = fix_size sig.
Proof. unfold p_mfix, p_bodies, fix_size. rewrite length_map, length_app, length_map. reflexivity. Qed.

Lemma p_len_Fs : #|p_Fs| = fix_size sig.
Proof. unfold p_Fs. now rewrite length_map, length_seq. Qed.

Lemma p_rec_env : make_rec_env p_mfix ρ0 = List.rev p_Fs ++ ρ0.
Proof. now rewrite p_make_rec_env, p_len_mfix. Qed.

Definition p_pre (L : list value) := forall j, j < fix_size sig -> nth_error L j = Some (p_F j).

Lemma p_pre_app L X : p_pre L -> p_pre (L ++ X).
Proof. intros h j hj. apply p_nth_app. auto. Qed.

Lemma p_pre_Fs X : p_pre (p_Fs ++ X).
Proof.
  apply p_pre_app. intros j hj. unfold p_Fs. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec j (fix_size sig)); [|lia]. reflexivity.
Qed.

Lemma p_call j na b v r :
  nth_error p_bodies j = Some (tLambda na b) -> p_ev (List.rev (p_Fs ++ [v]) ++ ρ0) b r ->
  p_app1 (p_F j) v r.
Proof.
  intros hj h. exists na, b. split.
  - unfold fix_body, p_mfix. now rewrite nth_error_map, hj.
  - now rewrite p_rec_env, p_rev_cons.
Qed.

Lemma p_call2 j na1 na2 b v w r :
  nth_error p_bodies j = Some (tLambda na1 (tLambda na2 b)) ->
  p_ev (List.rev (p_Fs ++ [v; w]) ++ ρ0) b r -> p_app2 (p_F j) v w r.
Proof.
  intros hj h. eexists; split.
  - eapply p_call; [exact hj|]. apply p_ev_lam.
  - simpl. rewrite p_rev_cons, <- app_assoc. exact h.
Qed.

Lemma p_body_helper i : nth_error p_bodies (#|sig| + i) =
  nth_error [beq_body #|sig| (fix_size sig); hi_body #|sig| (fix_size sig); neq_body #|sig| (fix_size sig);
             spec_body #|sig| (fix_size sig); top_body sig A] i.
Proof.
  unfold p_bodies. rewrite nth_error_app2; rewrite length_map; [|lia].
  now replace (#|sig| + i - #|sig|) with i by lia.
Qed.

Lemma p_body_parse j ind cs :
  nth_error sig j = Some (ind, cs) -> nth_error p_bodies j = Some (parse_body sig (fix_size sig) ind cs).
Proof.
  intros h. unfold p_bodies. rewrite nth_error_app1.
  - now rewrite nth_error_map, h.
  - rewrite length_map. apply nth_error_Some. congruence.
Qed.

Ltac p_loc :=
  rewrite nth_error_app2 by (rewrite p_len_Fs; lia); rewrite p_len_Fs;
  match goal with |- nth_error _ (?l - ?n) = _ =>
    first [replace (l - n) with 0 by lia | replace (l - n) with 1 by lia | replace (l - n) with 2 by lia
          | replace (l - n) with 3 by lia | replace (l - n) with 4 by lia | replace (l - n) with 5 by lia
          | replace (l - n) with 6 by lia | replace (l - n) with 7 by lia]
  end; reflexivity.

Ltac p_var :=
  eapply p_ev_var;
  [rewrite ?length_app, ?p_len_Fs; simpl; unfold fix_size; lia
  | first [apply p_pre_Fs; unfold fix_size; lia | p_loc]].

(** [hi], [neq], [beq], [spec] *)

Definition p_bytn n := Con_v (dcon_of_con byte_ind n) [].

Lemma p_nth_seq_map {B} (g : nat -> B) n m : n < m -> nth_error (map g (seq 0 m)) n = Some (g n).
Proof. intros h. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec n m); [reflexivity|lia]. Qed.

Lemma p_ev_nib ρ t f n : n < 256 -> p_ev ρ t (Val (p_bytn n)) -> p_ev ρ (nib f t) (Val (p_bytn (f n))).
Proof.
  intros hn ht. eapply p_ev_case with (vs := []);
    [exact ht|eapply p_find_branch; [rewrite p_nth_seq_map by exact hn; reflexivity|reflexivity]|].
  cbv beta. apply p_ev_construct. constructor.
Qed.

Lemma p_hi n : n < 256 -> p_app1 (p_F (S #|sig|)) (p_bytn n) (Val (p_bytn (nib_hi n))).
Proof.
  intros hn. eapply p_call; [rewrite <- Nat.add_1_r, p_body_helper; reflexivity|].
  apply p_ev_nib; [exact hn|p_var].
Qed.

Lemma p_neq i j : i < 16 -> j < 256 ->
  p_app2 (p_F (#|sig| + 2)) (p_bytn i) (p_bytn j) (Val (if i =? j then p_true else p_false)).
Proof.
  intros hi hj. eapply p_call2; [rewrite p_body_helper; reflexivity|].
  eapply p_ev_case with (vs := []);
    [p_var|eapply p_find_branch; [rewrite p_nth_seq_map by lia; reflexivity|reflexivity]|].
  cbv beta. cbn [List.rev app]. replace (i <? 16) with true by (symmetry; apply Nat.ltb_lt; exact hi).
  eapply p_ev_case with (vs := []);
    [p_var|eapply p_find_branch; [rewrite p_nth_seq_map by exact hj; reflexivity|reflexivity]|].
  cbv beta. destruct (i =? j); [apply p_ev_true|apply p_ev_false].
Qed.

Lemma p_to_nat_eqb b1 b2 : (Byte.to_nat b1 =? Byte.to_nat b2) = Byte.eqb b1 b2.
Proof.
  destruct (Byte.eqb b1 b2) eqn:E.
  - apply Byte.byte_dec_bl in E. subst. apply Nat.eqb_refl.
  - apply Byte.eqb_false in E. apply Nat.eqb_neq. intros h. apply E.
    pose proof (Byte.of_to_nat b1) as h1. rewrite h, Byte.of_to_nat in h1. congruence.
Qed.

Lemma p_nib_eqb n m : (nib_hi n =? nib_hi m) && (nib_lo n =? nib_lo m) = (n =? m).
Proof.
  unfold nib_hi, nib_lo.
  destruct (Nat.eqb_spec n m) as [->|hne]; [now rewrite !Nat.eqb_refl|].
  destruct (Nat.eqb_spec (n / 16) (m / 16)) as [hd|]; [|reflexivity].
  destruct (Nat.eqb_spec (n mod 16) (m mod 16)) as [hm|]; [|reflexivity].
  exfalso. apply hne. rewrite (Nat.div_mod_eq n 16), (Nat.div_mod_eq m 16), hd, hm. reflexivity.
Qed.

Lemma p_beq b1 b2 :
  p_app2 (p_F #|sig|) (p_byte b1) (p_byte b2) (Val (if Byte.eqb b1 b2 then p_true else p_false)).
Proof.
  pose proof (Byte.to_nat_bounded b1) as h1. pose proof (Byte.to_nat_bounded b2) as h2.
  rewrite <- p_to_nat_eqb, <- p_nib_eqb.
  eapply p_call2; [rewrite <- (Nat.add_0_r #|sig|), p_body_helper; reflexivity|].
  assert (hc : p_ev (List.rev (p_Fs ++ [p_byte b1; p_byte b2]) ++ ρ0)
    (app2 (var (S (S (fix_size sig))) (#|sig| + 2))
       (tApp (var (S (S (fix_size sig))) (S #|sig|)) (var (S (S (fix_size sig))) (fix_size sig)))
       (tApp (var (S (S (fix_size sig))) (S #|sig|)) (var (S (S (fix_size sig))) (S (fix_size sig)))))
    (Val (if nib_hi (Byte.to_nat b1) =? nib_hi (Byte.to_nat b2) then p_true else p_false))).
  { eapply p_ev_app2; [p_var| | |].
    1,2: eapply p_ev_app; [p_var|p_var|]; apply p_hi; lia.
    apply p_neq; [apply nib_hi_lt; lia|pose proof (nib_hi_lt (Byte.to_nat b2)); lia]. }
  destruct (nib_hi (Byte.to_nat b1) =? nib_hi (Byte.to_nat b2)).
  - eapply p_ev_str_if; [exact hc|discriminate|]. intros b s' _. simpl andb.
    rewrite (p_rev_cons2 (p_Fs ++ _)), <- app_assoc. simpl.
    eapply p_ev_app2 with (av := p_bytn (nib_lo (Byte.to_nat b1))) (bv := p_bytn (nib_lo (Byte.to_nat b2)));
      [p_var| | |].
    1,2: apply p_ev_nib; [lia|p_var].
    apply p_neq; [apply nib_lo_lt|pose proof (nib_lo_lt (Byte.to_nat b2)); lia].
  - eapply p_ev_str_if; [exact hc| |discriminate]. intros _. apply p_ev_false.
Qed.

Lemma p_spec b :
  p_app1 (p_F (#|sig| + 3)) (p_byte b) (Val (if is_special b then p_true else p_false)).
Proof.
  eapply p_call; [rewrite p_body_helper; reflexivity|].
  replace (is_special b) with (existsb (Byte.eqb b) special_bytes) by (destruct b; reflexivity).
  generalize special_bytes as l. induction l as [|c l IH]; [apply p_ev_false|].
  simpl. destruct (Byte.eqb b c) eqn:E.
  - eapply p_ev_str_if.
    + eapply p_ev_app2; [p_var|p_var|apply p_ev_byte|]. pose proof (p_beq b c) as h. rewrite E in h. exact h.
    + discriminate.
    + intros. apply p_ev_true.
  - eapply p_ev_str_if.
    + eapply p_ev_app2; [p_var|p_var|apply p_ev_byte|]. pose proof (p_beq b c) as h. rewrite E in h. exact h.
    + intros _. exact IH.
    + discriminate.
Qed.

(** ** Literals and delimiters, on an abstract level list [L] *)

Lemma p_var_pre L d j : p_pre L -> d = #|L| -> j < fix_size sig -> p_ev (List.rev L ++ ρ0) (var d j) (Val (p_F j)).
Proof. intros hp hd hj. apply p_ev_var; auto. Qed.

Lemma p_nth_last {B} (L X : list B) x : nth_error (L ++ x :: X) #|L| = Some x.
Proof. rewrite nth_error_app2, Nat.sub_diag; auto. Qed.

Lemma p_nth_last2 {B} (L X : list B) x y : nth_error (L ++ x :: y :: X) (S #|L|) = Some y.
Proof. rewrite nth_error_app2 by lia. now replace (S #|L| - #|L|) with 1 by lia. Qed.

Lemma p_lb : #|sig| < fix_size sig.
Proof. unfold fix_size. lia. Qed.

Lemma p_beq_ev L d b c :
  p_pre L -> d = #|L| ->
  p_ev (List.rev (L ++ [p_byte b; p_str c]) ++ ρ0)
    (app2 (var (S (S d)) #|sig|) (var (S (S d)) d) (e_of_byte b)) (Val p_true).
Proof.
  intros hp hd. eapply p_ev_app2.
  - apply p_var_pre; [apply p_pre_app, hp|rewrite length_app; simpl; lia|apply p_lb].
  - apply p_ev_var; [rewrite length_app; simpl; lia|subst; apply p_nth_last].
  - apply p_ev_byte.
  - pose proof (p_beq b b) as h. now rewrite (Byte.byte_dec_lb eq_refl) in h.
Qed.

Lemma p_match_ok lit L d ls s' fail succ r :
  p_pre L -> d = #|L| -> nth_error L ls = Some (p_str (String.append lit s')) ->
  (forall X l', nth_error (L ++ X) l' = Some (p_str s') ->
     p_ev (List.rev (L ++ X) ++ ρ0) (succ #|L ++ X| l') r) ->
  p_ev (List.rev L ++ ρ0) (match_lit #|sig| lit d ls fail succ) r.
Proof.
  revert L d ls. induction lit as [|b lit IH]; intros L d ls hp hd hls hs; simpl.
  - subst d. specialize (hs [] ls). rewrite app_nil_r in hs. auto.
  - eapply p_ev_str_case; [reflexivity|apply p_ev_var; eauto|discriminate|].
    intros b' s1 h. injection h as <- <-. rewrite p_rev_cons2.
    eapply p_ev_str_if; [apply p_beq_ev; auto|discriminate|].
    intros b1 s2 h. injection h as <- <-. rewrite p_rev_cons2, <- app_assoc. simpl.
    apply IH.
    + now apply p_pre_app.
    + rewrite length_app. simpl. lia.
    + subst d. apply p_nth_last2.
    + intros X l' h. rewrite <- app_assoc in *. simpl in *. now apply (hs (_ :: _ :: _ :: _ :: X)).
Qed.

Lemma p_match_fail lit L d ls s fail succ r :
  p_pre L -> d = #|L| -> nth_error L ls = Some (p_str s) -> (forall s', s <> String.append lit s') ->
  (forall X, p_ev (List.rev (L ++ X) ++ ρ0) (fail #|L ++ X|) r) ->
  p_ev (List.rev L ++ ρ0) (match_lit #|sig| lit d ls fail succ) r.
Proof.
  revert L d ls s. induction lit as [|b lit IH]; intros L d ls s hp hd hls hn hf; simpl.
  - now destruct (hn s).
  - eapply p_ev_str_case; [reflexivity|apply p_ev_var; eauto| |].
    { intros ->. subst d. specialize (hf []). now rewrite app_nil_r in hf. }
    intros b' s1 ->. rewrite p_rev_cons2.
    destruct (Byte.eqb b' b) eqn:E.
    + apply Byte.byte_dec_bl in E. subst b'.
      eapply p_ev_str_if; [apply p_beq_ev; auto|discriminate|].
      intros b1 s2 h. injection h as <- <-. rewrite p_rev_cons2, <- app_assoc. simpl.
      eapply (IH _ _ _ s1).
      * now apply p_pre_app.
      * rewrite length_app. simpl. lia.
      * subst d. apply p_nth_last2.
      * intros s' h. apply (hn s'). simpl. now rewrite h.
      * intros X. rewrite <- app_assoc. simpl. apply (hf (_ :: _ :: _ :: _ :: X)).
    + eapply p_ev_str_if.
      * eapply p_ev_app2.
        -- apply p_var_pre; [apply p_pre_app, hp|rewrite length_app; simpl; lia|apply p_lb].
        -- apply p_ev_var; [rewrite length_app; simpl; lia|subst; apply p_nth_last].
        -- apply p_ev_byte.
        -- pose proof (p_beq b' b) as h. rewrite E in h. exact h.
      * intros _. subst d. replace (S (S #|L|)) with #|L ++ [p_byte b'; p_str s1]| by (rewrite length_app; simpl; lia).
        apply hf.
      * discriminate.
Qed.

Lemma p_delim_ok L d ls s fail succ r :
  p_pre L -> d = #|L| -> nth_error L ls = Some (p_str s) -> fo_print.delim s = true ->
  (forall X, p_ev (List.rev (L ++ X) ++ ρ0) (succ #|L ++ X|) r) ->
  p_ev (List.rev L ++ ρ0) (fo_gen.delim #|sig| d ls fail succ) r.
Proof.
  intros hp hd hls hdl hs. unfold fo_gen.delim.
  eapply p_ev_str_case; [reflexivity|apply p_ev_var; eauto| |].
  { intros ->. subst d. specialize (hs []). now rewrite app_nil_r in hs. }
  intros b s1 ->. simpl in hdl. rewrite p_rev_cons2.
  eapply p_ev_str_if.
  - eapply p_ev_app.
    + apply p_var_pre; [apply p_pre_app, hp|rewrite length_app; simpl; lia|unfold fix_size; lia].
    + apply p_ev_var; [rewrite length_app; simpl; lia|subst; apply p_nth_last].
    + pose proof (p_spec b) as h. rewrite hdl in h. exact h.
  - discriminate.
  - intros b1 s2 h. injection h as <- <-. rewrite p_rev_cons2, <- app_assoc. simpl. subst d.
    replace (S (S (S (S #|L|)))) with #|L ++ [p_byte b; p_str s1; p_byte "1"%byte; p_str ""%bs]|
      by (rewrite length_app; simpl; lia).
    apply hs.
Qed.

Lemma p_delim_fail L d ls b s fail succ r :
  p_pre L -> d = #|L| -> nth_error L ls = Some (p_str (String.String b s)) -> is_special b = false ->
  (forall X, p_ev (List.rev (L ++ X) ++ ρ0) (fail #|L ++ X|) r) ->
  p_ev (List.rev L ++ ρ0) (fo_gen.delim #|sig| d ls fail succ) r.
Proof.
  intros hp hd hls hb hf. unfold fo_gen.delim.
  eapply p_ev_str_case; [reflexivity|apply p_ev_var; eauto|discriminate|].
  intros b' s1 h. injection h as <- <-. rewrite p_rev_cons2.
  eapply p_ev_str_if.
  - eapply p_ev_app.
    + apply p_var_pre; [apply p_pre_app, hp|rewrite length_app; simpl; lia|unfold fix_size; lia].
    + apply p_ev_var; [rewrite length_app; simpl; lia|subst; apply p_nth_last].
    + pose proof (p_spec b) as h. rewrite hb in h. exact h.
  - intros _. subst d. replace (S (S #|L|)) with #|L ++ [p_byte b; p_str s]| by (rewrite length_app; simpl; lia).
    apply hf.
  - discriminate.
Qed.

(** The failure call [fail s] of [parse_ctor]. *)
Lemma p_fail_ok L lf ls fv sv r :
  nth_error L lf = Some fv -> nth_error L ls = Some sv -> p_app1 fv sv r ->
  forall X, p_ev (List.rev (L ++ X) ++ ρ0) (tApp (var #|L ++ X| lf) (var #|L ++ X| ls)) r.
Proof. intros h1 h2 h3 X. eapply p_ev_app; [apply p_ev_var; auto; now apply p_nth_app..|exact h3]. Qed.

(** Two distinct plain names, the first followed by a delimiter. *)
Lemma p_prefix u u' w :
  plain u = true -> plain u' = true -> u <> u' -> fo_print.delim w = true ->
  (forall s', String.append u w <> String.append u' s') \/
  (exists b s', String.append u w = String.append u' (String.String b s') /\ is_special b = false).
Proof.
  revert u'. induction u as [|b u IH]; intros u' hu hu' hne hw.
  - left. intros s' h. destruct u' as [|b' u']; [easy|]. simpl in *.
    destruct w as [|bw w]; [discriminate|]. injection h as -> _. simpl in hw.
    now rewrite hw in hu'.
  - simpl in hu. apply andb_prop in hu as [hb hu]. destruct u' as [|b' u'].
    + right. exists b, (String.append u w). split; [reflexivity|]. now destruct (is_special b).
    + simpl in hu'. apply andb_prop in hu' as [_ hu'].
      destruct (Byte.byte_eq_dec b b') as [<-|hbb].
      * destruct (IH u' hu hu' (fun h => hne (f_equal _ h)) hw) as [h|[b1 [s1 [h1 h2]]]].
        -- left. intros s' h'. injection h' as h'. exact (h s' h').
        -- right. exists b1, s1. split; [simpl; now rewrite h1|exact h2].
      * left. intros s' h. injection h as h. contradiction.
Qed.

(** ** Parsing a sorted tree *)

Section Main.
Context (Σ : global_context) (hdecl : sig_declared Σ sig = true) (hnames : names_ok sig = true)
  (hnoE : sig_lookup sig FoErased = None) (bv : value) (hbv : nth_error ρ0 0 = Some bv).

(** Erased fields are the box value [bv], the head of [ρ0]. *)
Definition p_val (t : term) : value := fs_of_btree bv (ErasureFirstorder.unbox_fo Σ t).

(** The parser of [ind] (function [j]) on a printed [t] followed by a delimited [rest]. *)
Definition p_P (ind : fo_ty) (t : term) : Prop :=
  forall j, sig_pos sig ind = Some j -> forall rest kv r, fo_print.delim rest = true ->
  p_app2 kv (p_val t) (p_str rest) r ->
  p_app2 (p_F j) (p_str (print_acc (fo_of_value Σ t) rest)) kv r.

Lemma p_sorted_vis ind t : fo_sorted_gen sig ind t -> fo_vis ind = true ->
  (exists j, sig_pos sig ind = Some j) /\ is_box t = false.
Proof.
  intros h hv. destruct h as [|ind c args fc hc _]; [discriminate|]. split; [|reflexivity].
  unfold sig_ctor in hc. destruct (sig_lookup sig ind) eqn:E; [|discriminate]. eapply sig_pos_lookup; eauto.
Qed.

Lemma p_sorted_erased ind t : fo_sorted_gen sig ind t -> fo_vis ind = false -> t = tBox.
Proof.
  intros h hv. destruct h as [|ind0 c args fc hc _]; [reflexivity|]. unfold sig_ctor in hc.
  destruct ind0; try discriminate. now rewrite hnoE in hc.
Qed.

Lemma p_fo_args_vis a args : is_box a = false -> fo_of_args Σ (a :: args) = fo_of_value Σ a :: fo_of_args Σ args.
Proof. intros h. unfold fo_of_args. simpl. now rewrite h. Qed.

Lemma p_vis_count As args : Forall2 (fo_sorted_gen sig) As args -> #|filter fo_vis As| = #|fo_of_args Σ args|.
Proof.
  induction 1 as [|A0 a As args hs _ IH]; [reflexivity|]. simpl.
  destruct (fo_vis A0) eqn:hv.
  - destruct (p_sorted_vis _ _ hs hv) as [_ hb]. rewrite (p_fo_args_vis _ _ hb). simpl. now f_equal.
  - rewrite (p_sorted_erased _ _ hs hv). exact IH.
Qed.

Lemma p_delim_print l s : fo_print.delim s = true -> fo_print.delim (print_args l s) = true.
Proof. now destruct l. Qed.

Lemma p_box_ev L d : d = #|L| -> p_ev (List.rev L ++ ρ0) (tRel d) (Val bv).
Proof.
  intros ->. apply p_ev_rel. rewrite nth_error_app2; rewrite List.length_rev; [now rewrite Nat.sub_diag|lia].
Qed.

Lemma p_vars L' ls' vs :
  Forall2 (fun a v => nth_error L' a = Some v) ls' vs ->
  Forall2 (fun e v => p_ev (List.rev L' ++ ρ0) e (Val v)) (map (var #|L'|) ls') vs.
Proof. induction 1; constructor; auto. now apply p_ev_var. Qed.

Lemma p_parse_args (close : bool) As args :
  Forall2 (fun A a => fo_sorted_gen sig A a /\ p_P A a) As args ->
  forall L d l argl rest fail fin r,
  p_pre L -> d = #|L| -> fo_print.delim rest = true ->
  nth_error L l = Some (p_str (print_args (fo_of_args Σ args) (if close then String.String ")"%byte rest else rest))) ->
  (forall X l' ls', nth_error (L ++ X) l' = Some (p_str rest) ->
     Forall2 (fun a v => nth_error (L ++ X) a = Some v) ls' (map p_val args) ->
     p_ev (List.rev (L ++ X) ++ ρ0) (fin #|L ++ X| l' (argl ++ ls')) r) ->
  p_ev (List.rev L ++ ρ0) (parse_args_gen sig close As d l argl fail fin) r.
Proof.
  induction 1 as [|A0 a As args [hs hP] _ IH]; intros L d l argl rest fail fin r hp hd hdl hl hfin;
    cbn [parse_args_gen].
  - destruct close.
    + eapply (p_match_ok ")"%bs _ _ _ rest); eauto.
      intros X l' h. specialize (hfin X l' [] h (Forall2_nil _)). now rewrite app_nil_r in hfin.
    + specialize (hfin [] l []). rewrite !app_nil_r in hfin. subst d. apply hfin; [exact hl|constructor].
  - destruct (fo_vis A0) eqn:hv.
    + destruct (p_sorted_vis _ _ hs hv) as [[j hj] hb]. rewrite (p_fo_args_vis _ _ hb) in hl.
      eapply p_match_ok; [exact hp|exact hd|exact hl|]. intros X l1 h. rewrite hj.
      eapply p_ev_app2.
      * apply p_var_pre; [now apply p_pre_app|reflexivity|]. apply sig_pos_lt in hj. unfold fix_size. lia.
      * apply p_ev_var; [reflexivity|exact h].
      * apply p_ev_lam.
      * apply (hP j hj); [apply p_delim_print; destruct close; [reflexivity|exact hdl]|].
        eexists. split; [apply p_ev_lam|]. simpl.
        rewrite p_rev_cons2, <- app_assoc. apply IH with (rest := rest).
        -- now apply p_pre_app.
        -- rewrite !length_app. simpl. lia.
        -- exact hdl.
        -- rewrite app_assoc. apply p_nth_last2.
        -- intros X' l' ls' h1 h2. rewrite <- !app_assoc in *. simpl in *.
           apply (hfin (X ++ _ :: _ :: X') l' (#|L ++ X| :: ls')); [exact h1|].
           constructor; [|exact h2]. rewrite app_assoc. apply p_nth_last.
    + pose proof (p_sorted_erased _ _ hs hv) as ->. subst d.
      eapply p_ev_letin; [now apply p_box_ev|]. rewrite p_rev_cons. apply IH with (rest := rest).
      * now apply p_pre_app.
      * rewrite length_app. simpl. lia.
      * exact hdl.
      * now apply p_nth_app.
      * intros X' l' ls' h1 h2. rewrite <- !app_assoc in *. simpl in *.
        apply (hfin (bv :: X') l' (#|L| :: ls')); [exact h1|].
        constructor; [apply p_nth_last|exact h2].
Qed.

(** With [close], the arguments fail on a non-special byte. *)
Lemma p_args_fail As L d l b s argl fail fin r :
  p_pre L -> d = #|L| -> nth_error L l = Some (p_str (String.String b s)) -> is_special b = false ->
  (forall X, p_ev (List.rev (L ++ X) ++ ρ0) (fail #|L ++ X|) r) ->
  p_ev (List.rev L ++ ρ0) (parse_args_gen sig true As d l argl fail fin) r.
Proof.
  revert L d l argl. induction As as [|A0 As IH]; intros L d l argl hp hd hl hb hF; cbn [parse_args_gen].
  - eapply p_match_fail; [exact hp|exact hd|exact hl| |exact hF].
    intros s' e. injection e as -> _. discriminate.
  - destruct (fo_vis A0).
    + eapply p_match_fail; [exact hp|exact hd|exact hl| |exact hF].
      intros s' e. injection e as -> _. discriminate.
    + eapply p_ev_letin; [now apply p_box_ev|]. rewrite p_rev_cons.
      eapply IH; [now apply p_pre_app|rewrite length_app; simpl; lia|now apply p_nth_app|exact hb|].
      intros X. rewrite <- app_assoc. apply hF.
Qed.

Lemma p_unbox_true ind cs c fc :
  sig_lookup sig ind = Some cs -> nth_error cs c = Some fc -> ctors_unboxable cs = true ->
  c = 0 /\ #|fc_args fc| = 1 /\ ErasureFirstorder.is_unboxable_ctor Σ (key_ind ind) c = true.
Proof.
  intros hl hn hu. rewrite (is_unboxable_ctor_sig _ _ _ _ _ hdecl hl).
  destruct cs as [|fc0 [|]]; try discriminate. destruct c as [|[]]; try discriminate.
  injection hn as <-. simpl in hu. apply Nat.eqb_eq in hu. repeat split; auto.
  now rewrite (ctors_unboxable_sig _ _ _ hl), <- (Nat.eqb_eq _ 1) in *.
Qed.

Lemma p_unbox_false ind cs c :
  sig_lookup sig ind = Some cs -> ctors_unboxable cs = false ->
  ErasureFirstorder.is_unboxable_ctor Σ (key_ind ind) c = false.
Proof.
  intros hl hu. rewrite (is_unboxable_ctor_sig _ _ _ _ _ hdecl hl).
  destruct c; [now rewrite (ctors_unboxable_sig _ _ _ hl)|reflexivity].
Qed.

Lemma p_val_con ind cs c args :
  sig_lookup sig ind = Some cs -> ctors_unboxable cs = false ->
  p_val (tConstruct (key_ind ind) c args) = Con_v (dcon_of_con (key_ind ind) c) (map p_val args).
Proof.
  intros hl hu. unfold p_val. simpl. rewrite (p_unbox_false _ _ c hl hu). simpl.
  now rewrite map_map.
Qed.

Lemma p_ctor_ok ind cs c fc args L d ls lk lf kv rest r :
  sig_lookup sig ind = Some cs -> nth_error cs c = Some fc ->
  Forall2 (fun A a => fo_sorted_gen sig A a /\ p_P A a) (fc_args fc) args ->
  p_pre L -> d = #|L| ->
  nth_error L ls = Some (p_str (print_acc (fo_of_value Σ (tConstruct (key_ind ind) c args)) rest)) ->
  nth_error L lk = Some kv -> fo_print.delim rest = true ->
  p_app2 kv (p_val (tConstruct (key_ind ind) c args)) (p_str rest) r ->
  p_ev (List.rev L ++ ρ0) (parse_ctor sig ind (ctors_unboxable cs) d ls lk lf c fc) r.
Proof.
  intros hl hn ha hp hd hls hlk hdl hk.
  assert (hc : sig_ctor sig ind c = Some fc) by (unfold sig_ctor; now rewrite hl).
  assert (ha0 : Forall2 (fo_sorted_gen sig) (fc_args fc) args)
    by (eapply Forall2_impl; [exact ha|]; now intros ? ? []).
  assert (hlen : #|args| = #|fc_args fc|) by (symmetry; eapply Forall2_length; exact ha0).
  rewrite (fo_of_value_con_gen _ _ _ _ _ _ hdecl hc) in hls.
  assert (hfin : forall X l'' ls', nth_error (L ++ X) l'' = Some (p_str rest) ->
     Forall2 (fun a v => nth_error (L ++ X) a = Some v) ls' (map p_val args) ->
     p_ev (List.rev (L ++ X) ++ ρ0) (parse_fin ind (ctors_unboxable cs) lk c #|L ++ X| l'' ([] ++ ls')) r).
  { intros X l'' ls' h1 h2. simpl. unfold parse_fin.
    assert (hk' : nth_error (L ++ X) lk = Some kv) by now apply p_nth_app.
    destruct (ctors_unboxable cs) eqn:hu.
    - destruct (p_unbox_true _ _ _ _ hl hn hu) as [-> [h1' hub]]. rewrite <- hlen in h1'.
      destruct args as [|a [|]]; try discriminate.
      inversion h2 as [|la v ? ? hla h3]; subst. inversion h3; subst.
      unfold p_val in hk |- *.
      assert (e : ErasureFirstorder.unbox_fo Σ (tConstruct (key_ind ind) 0 [a]) = ErasureFirstorder.unbox_fo Σ a)
        by (transitivity (if ErasureFirstorder.is_unboxable_ctor Σ (key_ind ind) 0 then ErasureFirstorder.unbox_fo Σ a
                          else tConstruct (key_ind ind) 0 [ErasureFirstorder.unbox_fo Σ a]); [reflexivity|now rewrite hub]).
      rewrite e in hk.
      eapply p_ev_app2; [apply p_ev_var; [reflexivity|exact hk']|apply p_ev_var; [reflexivity|exact hla]
                        |apply p_ev_var; [reflexivity|exact h1]|exact hk].
    - rewrite (p_val_con _ _ _ _ hl hu) in hk.
      eapply p_ev_app2; [apply p_ev_var; [reflexivity|exact hk']| |apply p_ev_var; [reflexivity|exact h1]|exact hk].
      apply p_ev_construct. now apply p_vars. }
  pose proof (p_vis_count _ _ ha0) as hcount.
  unfold parse_ctor. destruct (filter fo_vis (fc_args fc)) as [|A0 As] eqn:hA.
  - destruct (fo_of_args Σ args) as [|v0 vs] eqn:hf; [|discriminate].
    eapply p_match_ok; [exact hp|exact hd|exact hls|]. intros X l' h.
    eapply p_delim_ok; [now apply p_pre_app|reflexivity|exact h|exact hdl|]. intros X'.
    eapply (p_parse_args false); [exact ha|now do 2 apply p_pre_app|reflexivity|exact hdl| |].
    + rewrite hf. now apply p_nth_app.
    + intros X'' l'' ls' h1 h2. rewrite <- !app_assoc in h1, h2 |- *. exact (hfin _ _ _ h1 h2).
  - destruct (fo_of_args Σ args) as [|v0 vs] eqn:hf; [discriminate|].
    eapply (p_match_ok (String.String "("%byte (fc_name fc))); [exact hp|exact hd|exact hls|]. intros X l' h.
    eapply (p_parse_args true); [exact ha|now apply p_pre_app|reflexivity|exact hdl| |].
    + rewrite hf. exact h.
    + intros X' l'' ls' h1 h2. rewrite <- !app_assoc in h1, h2 |- *. exact (hfin _ _ _ h1 h2).
Qed.

Lemma p_valid_plain s : valid_name s = true -> plain s = true.
Proof. now destruct s. Qed.

Lemma p_valid_head s : valid_name s = true -> exists b s', s = String.String b s' /\ is_special b = false.
Proof.
  destruct s as [|b s']; [discriminate|]. intros h. exists b, s'. split; [reflexivity|].
  simpl in h. apply andb_prop in h as [h _]. now destruct (is_special b).
Qed.

(** Attempting another constructor [c'] on the printed form of a [Con name vs] fails. *)
Lemma p_ctor_fail ind c' fc' name vs L d ls lk lf fv rest r ub :
  sig_ctor sig ind c' = Some fc' -> valid_name name = true -> name <> fc_name fc' ->
  fo_print.delim rest = true -> p_pre L -> d = #|L| ->
  nth_error L ls = Some (p_str (print_acc (Con name vs) rest)) -> nth_error L lf = Some fv ->
  p_app1 fv (p_str (print_acc (Con name vs) rest)) r ->
  p_ev (List.rev L ++ ρ0) (parse_ctor sig ind ub d ls lk lf c' fc') r.
Proof.
  intros hc hv hne hdl hp hd hls hlf hfv.
  pose proof (names_ok_valid _ _ _ _ hnames hc) as hv'.
  pose proof (p_fail_ok _ _ _ _ _ _ hlf hls hfv) as hF.
  assert (hF' : forall X X', p_ev (List.rev ((L ++ X) ++ X') ++ ρ0)
                  (tApp (var #|(L ++ X) ++ X'| lf) (var #|(L ++ X) ++ X'| ls)) r)
    by (intros X X'; rewrite <- app_assoc; apply hF).
  unfold parse_ctor. destruct (filter fo_vis (fc_args fc')) as [|A0 As] eqn:hA; destruct vs as [|v0 vs'].
  - destruct (p_prefix name (fc_name fc') rest (p_valid_plain _ hv) (p_valid_plain _ hv') hne hdl)
      as [hn|[b [s1 [e hb]]]].
    + eapply p_match_fail; [exact hp|exact hd|exact hls|exact hn|exact hF].
    + eapply (p_match_ok _ _ _ _ (String.String b s1)); [exact hp|exact hd|rewrite <- e; exact hls|].
      intros X l' h. eapply p_delim_fail; [now apply p_pre_app|reflexivity|exact h|exact hb|apply hF'].
  - eapply p_match_fail; [exact hp|exact hd|exact hls| |exact hF].
    destruct (p_valid_head _ hv') as [b [s1 [e hb]]]. rewrite e. intros s' h. simpl in h.
    injection h as <- _. discriminate.
  - eapply p_match_fail; [exact hp|exact hd|exact hls| |exact hF].
    destruct (p_valid_head _ hv) as [b [s1 [e hb]]]. subst name. intros s' h. simpl in h.
    injection h as -> _. discriminate.
  - destruct (p_prefix name (fc_name fc') (print_args (v0 :: vs') (String.String ")" rest))
                (p_valid_plain _ hv) (p_valid_plain _ hv') hne eq_refl) as [hn|[b [s1 [e hb]]]].
    + eapply p_match_fail; [exact hp|exact hd|exact hls| |exact hF].
      intros s' h. injection h as h. exact (hn s' h).
    + eapply (p_match_ok _ _ _ _ (String.String b s1)); [exact hp|exact hd| |].
      { rewrite hls. cbn [print_acc]. now rewrite e. }
      intros X l' h. eapply p_args_fail; [now apply p_pre_app|reflexivity|exact h|exact hb|apply hF'].
Qed.

Lemma p_nth_skipn {B} (l : list B) n i : nth_error (skipn n l) i = nth_error l (n + i).
Proof. revert l. induction n; intros [|x l]; simpl; auto; now destruct i. Qed.

Lemma p_skipn_S {B} (l : list B) n x l' : skipn n l = x :: l' -> skipn (S n) l = l'.
Proof. revert l. induction n; intros [|y l] h; simpl in *; try discriminate; [now injection h|now apply IHn]. Qed.

Lemma p_attempts ind cs c fc args kv rest r :
  sig_lookup sig ind = Some cs -> nth_error cs c = Some fc ->
  Forall2 (fun A a => fo_sorted_gen sig A a /\ p_P A a) (fc_args fc) args ->
  fo_print.delim rest = true -> p_app2 kv (p_val (tConstruct (key_ind ind) c args)) (p_str rest) r ->
  forall cs' c0 L d ls lk, skipn c0 cs = cs' -> c0 <= c -> p_pre L -> d = #|L| ->
  nth_error L ls = Some (p_str (print_acc (fo_of_value Σ (tConstruct (key_ind ind) c args)) rest)) ->
  nth_error L lk = Some kv ->
  p_ev (List.rev L ++ ρ0) (parse_attempts sig ind (ctors_unboxable cs) d ls lk c0 cs') r.
Proof.
  intros hl hn ha hdl hk cs'. induction cs' as [|fc' cs' IH]; intros c0 L d ls lk hsk hc0 hp hd hls hlk.
  - exfalso. pose proof (p_nth_skipn cs c0 (c - c0)) as h. rewrite hsk in h.
    replace (c0 + (c - c0)) with c in h by lia. rewrite hn in h. now destruct (c - c0).
  - pose proof (p_nth_skipn cs c0 0) as hn0. rewrite hsk, Nat.add_0_r in hn0. simpl in hn0.
    cbn [parse_attempts]. eapply p_ev_letin; [apply p_ev_lam|]. rewrite p_rev_cons.
    assert (hc : sig_ctor sig ind c = Some fc) by (unfold sig_ctor; now rewrite hl).
    destruct (Nat.eq_dec c0 c) as [->|hne].
    + rewrite hn in hn0. injection hn0 as <-.
      eapply p_ctor_ok; eauto using p_pre_app, p_nth_app. rewrite length_app. simpl. lia.
    + assert (hc' : sig_ctor sig ind c0 = Some fc') by (unfold sig_ctor; now rewrite hl).
      rewrite (fo_of_value_con_gen _ _ _ _ _ _ hdecl hc) in hls.
      eapply p_ctor_fail; [exact hc'|exact (names_ok_valid _ _ _ _ hnames hc)| |exact hdl
                          |now apply p_pre_app|rewrite length_app; simpl; lia|now apply p_nth_app|subst d; apply p_nth_last|].
      { intros e. apply hne. symmetry. exact (names_ok_inj _ _ _ _ _ _ hnames hc hc' e). }
      cbn [p_app1]. rewrite p_rev_cons.
      rewrite <- (fo_of_value_con_gen _ _ _ _ _ _ hdecl hc) in hls |- *.
      eapply IH; [exact (p_skipn_S _ _ _ _ hsk)|lia|now apply p_pre_app|rewrite length_app; simpl; lia
                 |subst d; apply p_nth_last|now apply p_nth_app].
Qed.

Lemma p_Forall2_and {B C} (P Q : B -> C -> Prop) l l' :
  Forall2 P l l' -> Forall2 Q l l' -> Forall2 (fun a b => P a b /\ Q a b) l l'.
Proof. induction 1; intros h; inversion h; subst; constructor; auto. Qed.

Theorem p_parse_correct ind t : fo_sorted_gen sig ind t -> p_P ind t.
Proof.
  revert ind t. apply (fo_sorted_gen_elim sig p_P).
  { intros j hj. destruct (sig_pos_spec _ _ _ hj) as [cs [_ hl]]. congruence. }
  intros ind c args fc hc hs hP j hj rest kv r hdl hk.
  destruct (sig_pos_spec _ _ _ hj) as [cs [hjn hl]].
  assert (hn : nth_error cs c = Some fc) by (unfold sig_ctor in hc; now rewrite hl in hc).
  eapply p_call2; [rewrite (p_body_parse _ _ _ hjn); reflexivity|].
  eapply p_attempts; [exact hl|exact hn|now apply p_Forall2_and|exact hdl|exact hk|reflexivity|lia
                     |apply p_pre_Fs|rewrite length_app, p_len_Fs; simpl; lia| |].
  - rewrite <- p_len_Fs. apply p_nth_last.
  - rewrite <- p_len_Fs. apply p_nth_last2.
Qed.

Lemma p_top_correct t j rest kv r :
  fo_sorted_gen sig A t -> sig_pos sig A = Some j -> (rest = ""%bs \/ rest = newline) ->
  p_app2 kv (p_val t) (p_str ""%bs) r ->
  p_app2 (p_F (#|sig| + 4)) (p_str (print_acc (fo_of_value Σ t) rest)) kv r.
Proof.
  intros ht hj hrest hk. pose proof (sig_pos_lt _ _ _ hj).
  eapply p_call2; [rewrite p_body_helper; reflexivity|].
  unfold top_body. rewrite hj.
  eapply p_ev_app2; [p_var|p_var|apply p_ev_lam|].
  apply (p_parse_correct _ _ ht j hj); [destruct hrest as [-> | ->]; reflexivity|].
  eexists; split; [apply p_ev_lam|]. cbn [p_app1]. rewrite p_rev_cons2, <- app_assoc. cbn [app].
  eapply p_ev_str_case; [reflexivity|p_var| |].
  - intros ->. eapply p_ev_app2; [p_var|p_var|apply p_ev_empty|exact hk].
  - intros b s' e. destruct hrest as [-> | ->]; [discriminate e|]. injection e as <- <-.
    rewrite p_rev_cons2, <- app_assoc. cbn [app].
    eapply (p_ev_str_if _ _ _ _ "1"%bs);
      [eapply p_ev_app2; [p_var|p_var|apply p_ev_byte|exact (p_beq Byte.x0a Byte.x0a)]|intros e; discriminate e|].
    intros b1 s1 e. injection e as <- <-. rewrite p_rev_cons2, <- app_assoc. cbn [app].
    eapply p_ev_str_case; [reflexivity|p_var| |intros ? ? e; discriminate e].
    intros _. eapply p_ev_app2; [p_var|p_var|apply p_ev_empty|exact hk].
Qed.

End Main.
End Fix.
End Parse.

Section Final.
Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}
  (Σf : global_declarations) (Σ : global_context) (sig : fo_sig).
Hypotheses (hdecl : sig_declared Σ sig = true) (hnames : names_ok sig = true)
  (hnoE : sig_lookup sig FoErased = None).

(** [gen_parse sig ind] on [print v ++ rest] calls [k] with the value and [rest]; erased fields
    are the head [bv] of the environment. *)
Theorem gen_parse_value_correct ind t ρ bv rest kv r :
  fo_sorted_gen sig ind t -> fo_vis ind = true -> nth_error ρ 0 = Some bv -> fo_print.delim rest = true ->
  p_app2 Σf kv (fs_of_btree bv (ErasureFirstorder.unbox_fo Σ t)) (p_str rest) r ->
  exists fv, p_ev Σf ρ (gen_parse sig ind) (Val fv) /\
    p_app2 Σf fv (p_str (String.append (print (fo_of_value Σ t)) rest)) kv r.
Proof.
  intros ht hv hbv hdl hk. destruct (p_sorted_vis sig ind t ht hv) as [[j hj] _].
  exists (p_F sig ind ρ j). unfold gen_parse. rewrite hj, p_parse_fix. split; [apply p_ev_fix|].
  rewrite <- print_acc_print.
  eapply p_parse_correct; eauto.
Qed.

Theorem gen_parse_correct ind t ρ bv es ek rest kv r :
  fo_sorted_gen sig ind t -> fo_vis ind = true -> nth_error ρ 0 = Some bv -> fo_print.delim rest = true ->
  p_ev Σf ρ es (Val (p_str (String.append (print (fo_of_value Σ t)) rest))) -> p_ev Σf ρ ek (Val kv) ->
  p_app2 Σf kv (fs_of_btree bv (ErasureFirstorder.unbox_fo Σ t)) (p_str rest) r ->
  p_ev Σf ρ (app2 (gen_parse sig ind) es ek) r.
Proof.
  intros ht hv hbv hdl hs hkv hk.
  destruct (gen_parse_value_correct ind t ρ bv rest kv r ht hv hbv hdl hk) as [fv [h1 h2]].
  eapply p_ev_app2; eauto.
Qed.

(** [gen_top sig A] on [print v] or [print v ++ "\n"] calls [k] with the value and [""]. *)
Theorem gen_top_value_correct A t ρ bv rest kv r :
  fo_sorted_gen sig A t -> fo_vis A = true -> nth_error ρ 0 = Some bv -> (rest = ""%bs \/ rest = newline) ->
  p_app2 Σf kv (fs_of_btree bv (ErasureFirstorder.unbox_fo Σ t)) (p_str ""%bs) r ->
  exists fv, p_ev Σf ρ (gen_top sig A) (Val fv) /\
    p_app2 Σf fv (p_str (String.append (print (fo_of_value Σ t)) rest)) kv r.
Proof.
  intros ht hv hbv hr hk. destruct (p_sorted_vis sig A t ht hv) as [[j hj] _].
  exists (p_F sig A ρ (#|sig| + 4)). unfold gen_top. rewrite p_parse_fix. split; [apply p_ev_fix|].
  rewrite <- print_acc_print.
  eapply p_top_correct; eauto.
Qed.

Theorem gen_top_correct A t ρ bv es ek rest kv r :
  fo_sorted_gen sig A t -> fo_vis A = true -> nth_error ρ 0 = Some bv -> (rest = ""%bs \/ rest = newline) ->
  p_ev Σf ρ es (Val (p_str (String.append (print (fo_of_value Σ t)) rest))) -> p_ev Σf ρ ek (Val kv) ->
  p_app2 Σf kv (fs_of_btree bv (ErasureFirstorder.unbox_fo Σ t)) (p_str ""%bs) r ->
  p_ev Σf ρ (app2 (gen_top sig A) es ek) r.
Proof.
  intros ht hv hbv hr hs hkv hk.
  destruct (gen_top_value_correct A t ρ bv rest kv r ht hv hbv hr hk) as [fv [h1 h2]].
  eapply p_ev_app2; eauto.
Qed.

End Final.

(** The checks of [fo_gen_checks] suffice. *)
Lemma fo_gen_checks_parse Σ sig A B :
  fo_gen_checks Σ sig A B = true ->
  sig_declared Σ sig = true /\ names_ok sig = true /\ sig_lookup sig FoErased = None.
Proof.
  unfold fo_gen_checks. intros h. repeat (apply andb_prop in h as [h ?]). repeat split; auto.
  now destruct (sig_lookup sig FoErased).
Qed.
