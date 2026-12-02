(** * Correctness of the generated printer [gen_print] and of [gen_rev] ([fo_gen.v])
    in the fuel semantics [eval_env_fuel]. *)

From Stdlib Require Import ssreflect ssrbool List Lia.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames BasicAst.
From MetaRocq.Erasure Require Import EAst.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From CertiRocq.LambdaANF Require Import algebra.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem.
From CertiRocq.Compiler Require Import fo_print fo_sig string_value fo_gen.

Import ListNotations.
Local Open Scope list_scope.

(** ** Generic fuel-semantics helpers *)

(** [e] evaluates to the value [v] in [rho], for some fuel and trace. *)
Definition evals_to {trace} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}
  (Σ : global_context) (rho : fuel_sem.env) (e : term) (v : value) : Prop :=
  exists f t, @eval_env_fuel trace Hf Ht Σ rho e (Val v) f t.

Section FuelHelpers.
  Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}.
  Context (Σ : global_context).
  Local Notation evals := (@evals_to trace Hf Ht Σ).

  Lemma evals_rel rho n v : nth_error rho n = Some v -> evals rho (tRel n) v.
  Proof. move=> h. do 2 eexists. apply: eval_step. exact: eval_Rel_fuel. Qed.

  Lemma evals_lam rho na b : evals rho (tLambda na b) (Clos_v rho na b).
  Proof. do 2 eexists. apply: eval_step. exact: eval_Lam_fuel. Qed.

  Lemma evals_fix rho mfix idx : evals rho (tFix mfix idx) (ClosFix_v rho mfix idx).
  Proof. do 2 eexists. apply: eval_step. exact: eval_Fix_fuel. Qed.

  Lemma evals_app_clos rho rho' e1 e2 na body v2 v :
    evals rho e1 (Clos_v rho' na body) -> evals rho e2 v2 -> evals (v2 :: rho') body v ->
    evals rho (tApp e1 e2) v.
  Proof.
    move=> [f1 [t1 h1]] [f2 [t2 h2]] [f3 [t3 h3]]. do 2 eexists. apply: eval_step.
    exact: eval_App_step h1 h2 h3.
  Qed.

  Lemma evals_app_fix rho rho' e1 e2 mfix idx na body v2 v :
    evals rho e1 (ClosFix_v rho' mfix idx) -> fix_body mfix idx = Some (tLambda na body) ->
    evals rho e2 v2 -> evals (v2 :: make_rec_env mfix rho') body v ->
    evals rho (tApp e1 e2) v.
  Proof.
    move=> [f1 [t1 h1]] hb [f2 [t2 h2]] [f3 [t3 h3]]. do 2 eexists. apply: eval_step.
    exact: eval_FixApp_step h1 hb eq_refl h2 h3.
  Qed.

  (** Two-argument call of a fixpoint function [fun x y => body]. *)
  Lemma evals_app2_fix rho rho' e a b mfix idx na1 na2 body va vb v :
    evals rho e (ClosFix_v rho' mfix idx) ->
    fix_body mfix idx = Some (tLambda na1 (tLambda na2 body)) ->
    evals rho a va -> evals rho b vb -> evals (vb :: va :: make_rec_env mfix rho') body v ->
    evals rho (tApp (tApp e a) b) v.
  Proof.
    move=> he hb ha hb' hbody. apply: evals_app_clos hb' hbody.
    apply: evals_app_fix he hb ha _. exact: evals_lam.
  Qed.

  Lemma evals_letin rho na b t v1 v :
    evals rho b v1 -> evals (v1 :: rho) t v -> evals rho (tLetIn na b t) v.
  Proof.
    move=> [f1 [t1 h1]] [f2 [t2 h2]]. do 2 eexists. apply: eval_step.
    exact: eval_LetIn_step h1 h2.
  Qed.

  Lemma evals_many rho es vs :
    Forall2 (evals rho) es vs -> exists fs ts, @eval_fuel_many trace Hf Ht Σ rho es vs fs ts.
  Proof.
    elim=> [|e v es' vs' [f [t h]] _ [fs [ts hs]]]; do 2 eexists.
    - exact: eval_many_nil.
    - exact: eval_many_cons h hs.
  Qed.

  Lemma evals_construct rho ind c args vs :
    Forall2 (evals rho) args vs -> evals rho (tConstruct ind c args) (Con_v (dcon_of_con ind c) vs).
  Proof.
    move=> /evals_many [fs [ts h]]. do 2 eexists. apply: eval_step.
    exact: eval_Construct_step eq_refl h.
  Qed.

  Lemma evals_case rho ind npars mch brs c vs body v :
    evals rho mch (Con_v (dcon_of_con ind c) vs) ->
    find_branch ind c #|vs| brs = Some body ->
    evals (List.rev vs ++ rho) body v ->
    evals rho (tCase (ind, npars) mch brs) v.
  Proof.
    move=> [f1 [t1 h1]] hb [f2 [t2 h2]]. do 2 eexists. apply: eval_step.
    exact: eval_Case_step h1 eq_refl hb h2.
  Qed.

  (** Variable at de Bruijn level [l] in the environment [rev L ++ rho] ([fo_gen.var]). *)
  Lemma evals_var L rho d l v :
    #|L| = d -> nth_error L l = Some v -> evals (List.rev L ++ rho) (var d l) v.
  Proof.
    move=> <- h. apply: evals_rel.
    have hl : l < #|L| by apply/nth_error_Some; rewrite h.
    rewrite nth_error_app1; last by rewrite List.length_rev; lia.
    by rewrite -nth_error_rev.
  Qed.
End FuelHelpers.

Lemma find_branch_nth ind c n brs names body :
  nth_error brs c = Some (names, body) -> #|names| = n -> find_branch ind c n brs = Some body.
Proof.
  elim: brs c => [|[names' body'] brs IH] [|c] //=.
  - by move=> [-> ->] ->; rewrite Nat.eqb_refl.
  - rewrite Nat.sub_0_r. exact: IH.
Qed.

Lemma make_rec_env_spec mfix rho :
  make_rec_env mfix rho = List.rev (map (ClosFix_v rho mfix) (seq 0 #|mfix|)) ++ rho.
Proof.
  rewrite /make_rec_env. elim: #|mfix| => [|n IH] //.
  by rewrite seq_S map_app List.rev_app_distr /= IH.
Qed.

Lemma fix_body_map na bodies j :
  fix_body (map (fun b => {| dname := nNamed na; dbody := b; rarg := 0 |}) bodies) j = nth_error bodies j.
Proof. rewrite /fix_body nth_error_map. by case: nth_error. Qed.

(** ** Strings *)

Definition vbyte (b : Byte.byte) : value := fs_of_tree (e_of_byte b).
Definition vstr (s : String.t) : value := fs_of_tree (e_of_string s).

Section Strings.
  Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}.
  Context (Σ : global_context).
  Local Notation evals := (@evals_to trace Hf Ht Σ).

  Lemma evals_byte rho b : evals rho (e_of_byte b) (vbyte b).
  Proof. exact: evals_construct. Qed.

  Lemma evals_cons_gen rho eb b e s :
    evals rho eb (vbyte b) -> evals rho e (vstr s) -> evals rho (e_cons eb e) (vstr (String.String b s)).
  Proof. move=> hb h. apply: evals_construct. by repeat constructor. Qed.

  Lemma evals_cons rho b e s :
    evals rho e (vstr s) -> evals rho (e_cons (e_of_byte b) e) (vstr (String.String b s)).
  Proof. apply: evals_cons_gen. exact: evals_byte. Qed.

  Lemma evals_str_app rho s e acc :
    evals rho e (vstr acc) -> evals rho (str_app s e) (vstr (String.append s acc)).
  Proof. elim: s => [|b s IH] //= h. apply: evals_cons. exact: IH. Qed.

  Lemma evals_e_of_string rho s : evals rho (e_of_string s) (vstr s).
  Proof. elim: s => [|b s IH]; [exact: evals_construct|exact: evals_cons]. Qed.
End Strings.

Section CPSHelpers.
  Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}.
  Context (Σ : global_context).
  Local Notation evals := (@evals_to trace Hf Ht Σ).

  (** The continuation [kv] applied to [w] evaluates to [r]. *)
  Definition kapp (kv w r : value) : Prop :=
    exists rho na b, kv = Clos_v rho na b /\ evals (w :: rho) b r.

  Lemma evals_app_k rho e1 e2 kv w r :
    evals rho e1 kv -> evals rho e2 w -> kapp kv w r -> evals rho (tApp e1 e2) r.
  Proof. move=> h1 h2 [rho' [na [b [e h3]]]]. subst kv. exact: evals_app_clos h1 h2 h3. Qed.

  (** Three-argument call of a fixpoint function [fun x y z => body]. *)
  Lemma evals_app3_fix rho rho' e a b c mfix idx na1 na2 na3 body va vb vc v :
    evals rho e (ClosFix_v rho' mfix idx) ->
    fix_body mfix idx = Some (tLambda na1 (tLambda na2 (tLambda na3 body))) ->
    evals rho a va -> evals rho b vb -> evals rho c vc ->
    evals (vc :: vb :: va :: make_rec_env mfix rho') body v ->
    evals rho (app3 e a b c) v.
  Proof.
    move=> he hb ha hb' hc hbody. rewrite /app3. apply: evals_app_clos hc hbody.
    apply: (@evals_app2_fix _ _ _ Σ rho rho' e a b mfix idx na1 na2 (tLambda na3 body)) he hb ha hb' _.
    exact: evals_lam.
  Qed.
End CPSHelpers.

(** ** Reversal *)

Definition rev_case : term :=
  tCase (string_ind, 0) (tRel 1)
    [([], tRel 0);
     ([nNamed "b"; nNamed "s"], app2 (tRel 4) (tRel 0) (e_cons (tRel 1) (tRel 2)))].

Definition rev_mfix : list (def term) :=
  [{| dname := nNamed "rev"; dbody := tLambda (nNamed "s") (tLambda (nNamed "acc") rev_case);
      rarg := 0 |}].

Lemma gen_rev_eq : gen_rev = tFix rev_mfix 0.
Proof. reflexivity. Qed.

Section Rev.
  Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}.
  Context (Σ : global_context).
  Local Notation evals := (@evals_to trace Hf Ht Σ).

  Lemma rev_case_correct rho0 s acc :
    evals (vstr acc :: vstr s :: make_rec_env rev_mfix rho0) rev_case (vstr (String.rev acc s)).
  Proof.
    elim: s acc => [|b s IH] acc.
    - apply: (evals_case _ _ _ _ _ _ 0 []) => //; exact: evals_rel.
    - apply: (evals_case _ _ _ _ _ _ 1 [vbyte b; vstr s]) => //; first exact: evals_rel.
      apply: (evals_app2_fix _ _ rho0 _ _ _ rev_mfix 0) => //; try exact: evals_rel.
      + apply: evals_cons_gen; exact: evals_rel.
      + exact: IH.
  Qed.

  Theorem gen_rev_correct rho es ea s acc :
    evals rho es (vstr s) -> evals rho ea (vstr acc) ->
    evals rho (app2 gen_rev es ea) (vstr (String.rev acc s)).
  Proof.
    move=> hs ha. apply: (evals_app2_fix _ _ rho _ _ _ rev_mfix 0) hs ha _ => //.
    - exact: evals_fix.
    - exact: rev_case_correct.
  Qed.
End Rev.

(** ** Printer *)

(** The body of [print_body] under its three binders. *)
Definition print_inner (sig : fo_sig) (n : nat) (ind : fo_ty) (cs : list fo_ctor) : term :=
  let d := S (S (S n)) in
  if ctors_unboxable cs then
    match cs with
    | [fc] => print_ctor sig d (var d (S n)) (S (S n)) fc n
    | _ => tApp (var d (S (S n))) (var d (S n))
    end
  else
    tCase (key_ind ind, 0) (var d n)
      (map (fun fc => let m := #|fc_args fc| in
             (anon m, print_ctor sig (d + m) (var (d + m) (S n)) (S (S n)) fc d)) cs).

Lemma print_body_inner sig n ind cs :
  print_body sig n ind cs =
  tLambda (nNamed "v") (tLambda (nNamed "acc") (tLambda (nNamed "k") (print_inner sig n ind cs))).
Proof. reflexivity. Qed.

Definition print_mfix (sig : fo_sig) : list (def term) :=
  map (fun b => {| dname := nNamed "print"; dbody := b; rarg := 0 |})
    (map (fun e => print_body sig #|sig| e.1 e.2) sig).

Lemma print_fix_eq sig j : print_fix sig j = tFix (print_mfix sig) j.
Proof. reflexivity. Qed.

Lemma print_mfix_body sig j ind cs :
  nth_error sig j = Some (ind, cs) ->
  fix_body (print_mfix sig) j =
  Some (tLambda (nNamed "v") (tLambda (nNamed "acc") (tLambda (nNamed "k") (print_inner sig #|sig| ind cs)))).
Proof. move=> h. by rewrite /print_mfix fix_body_map nth_error_map h. Qed.

Lemma length_print_mfix sig : #|print_mfix sig| = #|sig|.
Proof. by rewrite /print_mfix !length_map. Qed.

(** Runtime values of (unboxed) trees: arbitrary at erased positions. *)
Inductive vrel : term -> value -> Prop :=
| vrel_box v : vrel tBox v
| vrel_con i c args vs : Forall2 vrel args vs -> vrel (tConstruct i c args) (Con_v (dcon_of_con i c) vs).

Section SortedGen.
  Variables (sig : fo_sig).
  Hypothesis herr : sig_lookup sig FoErased = None.

  Lemma fo_sorted_gen_vis A a : fo_sorted_gen sig A a -> fo_vis A = ~~ is_box a.
  Proof.
    case=> [|ind c args fc hc _] //. case: ind hc => // hc.
    by move: hc; rewrite /sig_ctor herr.
  Qed.

  Lemma fo_sorted_gen_lookup A a : fo_sorted_gen sig A a -> fo_vis A -> exists cs, sig_lookup sig A = Some cs.
  Proof. case=> [|{}A c args fc /sig_ctor_In [cs [h _]] _] //. by exists cs. Qed.

  Lemma filter_vis_args As args :
    Forall2 (fo_sorted_gen sig) As args ->
    #|filter fo_vis As| = #|filter (fun a => ~~ is_box a) args|.
  Proof. elim=> //= A a As' args' /fo_sorted_gen_vis -> _ IH. by case: is_box => /=; rewrite IH. Qed.
End SortedGen.
Section Printer.
  Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}.
  Context (Σ : global_context).
  Local Notation evals := (@evals_to trace Hf Ht Σ).

  (** [Σ'] is the environment of the (unboxed) values; [rho0] that of the [tFix]. *)
  Variables (Σ' : global_context) (sig : fo_sig) (rho0 : fuel_sem.env).
  Hypothesis hdecl : sig_declared Σ' sig.
  Hypothesis herr : sig_lookup sig FoErased = None.

  Local Notation n := #|sig|.
  Local Notation mfix := (print_mfix sig).
  Local Notation ub t := (ErasureFirstorder.unbox_fo Σ' t).
  Local Notation fo t := (fo_of_value Σ' t).

  (** Level list starting with the [n] printer closures. *)
  Definition fix_prefix (L : list value) :=
    forall j, j < n -> nth_error L j = Some (ClosFix_v rho0 mfix j).

  Definition Fs := map (ClosFix_v rho0 mfix) (seq 0 n).

  Lemma fix_prefix_app L L' : fix_prefix L -> fix_prefix (L ++ L').
  Proof.
    move=> h j hj. rewrite nth_error_app1 ?h //.
    have : nth_error L j <> None by rewrite h.
    by move/nth_error_Some.
  Qed.

  Lemma fix_prefix_Fs : fix_prefix Fs.
  Proof.
    move=> j hj. by rewrite /Fs nth_error_map nth_error_seq; case: Nat.ltb_spec => //; lia.
  Qed.

  Lemma length_Fs : #|Fs| = n.
  Proof. by rewrite /Fs length_map length_seq. Qed.

  Lemma nth_error_Fs_app L k m : m = n + k -> nth_error (Fs ++ L) m = nth_error L k.
  Proof.
    move=> ->. rewrite nth_error_app2; rewrite length_Fs; last lia.
    by rewrite Nat.add_comm Nat.add_sub.
  Qed.

  Local Notation kapps := (@kapp trace Hf Ht Σ).

  Lemma rec_env_levels vx vacc vk :
    vk :: vacc :: vx :: make_rec_env mfix rho0 = List.rev (Fs ++ [vx; vacc; vk]) ++ rho0.
  Proof. by rewrite make_rec_env_spec length_print_mfix List.rev_app_distr -app_assoc. Qed.

  (** Correctness of the printer function of [ind] on [t], for any runtime value of [t] and any
      continuation. *)
  Definition print_ok (ind : fo_ty) (t : term) : Prop :=
    forall cs acc v kv r, sig_lookup sig ind = Some cs -> vrel (ub t) v ->
      kapps kv (vstr (print_acc (fo t) acc)) r ->
      evals (kv :: vstr acc :: v :: make_rec_env mfix rho0) (print_inner sig n ind cs) r.

  (** Values of the arguments [args] at levels [l, l+1, ...] of [L]. *)
  Definition args_at (L : list value) (l : nat) (args : list term) :=
    forall i a, nth_error args i = Some a -> exists v, nth_error L (l + i) = Some v /\ vrel (ub a) v.

  Lemma args_at_S L l a args : args_at L l (a :: args) -> args_at L (S l) args.
  Proof. move=> h i a' hi. move: (h (S i) a' hi). by rewrite -plus_n_Sm. Qed.

  Lemma nth_error_app_l {B} (L X : list B) i x : nth_error L i = Some x -> nth_error (L ++ X) i = Some x.
  Proof. move=> h. rewrite nth_error_app1 ?h //. apply/nth_error_Some. by rewrite h. Qed.

  Lemma args_at_app L X l args : args_at L l args -> args_at (L ++ X) l args.
  Proof.
    move=> h i a hi. case: (h i a hi) => [v [hv hr]]. exists v. split => //. exact: nth_error_app_l.
  Qed.

  Lemma print_call_ok L d A a accE acc kE kv r l :
    #|L| = d -> fix_prefix L -> fo_sorted_gen sig A a -> fo_vis A -> print_ok A a ->
    args_at L l [a] -> evals (List.rev L ++ rho0) accE (vstr acc) ->
    evals (List.rev L ++ rho0) kE kv -> kapps kv (vstr (print_acc (fo a) acc)) r ->
    evals (List.rev L ++ rho0) (print_call sig d A (var d l) accE kE) r.
  Proof.
    move=> hd hL hs hv hok hl hacc hk hkv.
    move: (fo_sorted_gen_lookup _ _ _ hs hv) => [cs hcs].
    move: (hl 0 a eq_refl); rewrite Nat.add_0_r => -[v [hlv hrel]].
    move: (sig_pos_lookup _ _ _ hcs) => [j hj].
    move: (sig_pos_spec _ _ _ hj) => [cs' [hnth hcs']].
    move: hcs'; rewrite hcs => -[?]; subst cs'.
    have hjn : j < n by apply/nth_error_Some; rewrite hnth.
    rewrite /print_call hj.
    apply: (@evals_app3_fix _ _ _ Σ _ rho0 _ _ _ _ mfix j).
    - apply: evals_var hd _. exact: hL.
    - exact: print_mfix_body hnth.
    - exact: evals_var hd hlv.
    - exact: hacc.
    - exact: hk.
    - exact: hok.
  Qed.

  Lemma print_args_ok As args :
    Forall2 (fun A a => fo_sorted_gen sig A a /\ print_ok A a) As args ->
    forall L d l accE acc fin r, #|L| = d -> fix_prefix L -> args_at L l args ->
    evals (List.rev L ++ rho0) accE (vstr acc) ->
    (forall X sE, evals (List.rev (L ++ X) ++ rho0) sE (vstr (print_args (fo_of_args Σ' args) acc)) ->
       evals (List.rev (L ++ X) ++ rho0) (fin #|L ++ X| sE) r) ->
    evals (List.rev L ++ rho0) (print_args_gen sig d As l accE fin) r.
  Proof.
    elim=> [|A a As' args' [hs hok] _ IH] L d l accE acc fin r hd hL hlv hacc hfin.
    - move: (hfin [] accE). rewrite app_nil_r hd => h. exact: h hacc.
    - cbn [print_args_gen].
      have hv := fo_sorted_gen_vis _ herr _ _ hs.
      case hvA: (fo_vis A) hv => hv.
      + apply: (IH L d (S l) accE acc _ r hd hL (args_at_S _ _ _ _ hlv) hacc).
        move=> X sE hsE.
        have hla : args_at (L ++ X) l [a].
        { apply: args_at_app. move=> [|i] a' /= h; last by case: i h. case: h => <-. exact: hlv 0 a eq_refl. }
        set kb := fin (S #|L ++ X|) (e_cons (e_of_byte " ") (var (S #|L ++ X|) #|L ++ X|)).
        apply: (print_call_ok (L ++ X) _ A a sE _ (tLambda (nNamed "s") kb)
                  (Clos_v (List.rev (L ++ X) ++ rho0) (nNamed "s") kb) r l eq_refl
                  (fix_prefix_app _ _ hL) hs hvA hok hla hsE (evals_lam _ _ _ _)).
        do 3 eexists. split; first reflexivity. rewrite /kb.
        set w := vstr _.
        have e1 : w :: List.rev (L ++ X) ++ rho0 = List.rev (L ++ (X ++ [w])) ++ rho0
          by rewrite app_assoc (List.rev_app_distr (L ++ X)); reflexivity.
        have e2 : S #|L ++ X| = #|L ++ (X ++ [w])| by rewrite !length_app /=; lia.
        rewrite /kb e1 e2. apply: hfin.
        rewrite /fo_of_args /= -hv /=. apply: evals_cons.
        apply: evals_var => //. by rewrite app_assoc nth_error_app2 // Nat.sub_diag.
      + apply: (IH L d (S l) accE acc fin r hd hL (args_at_S _ _ _ _ hlv) hacc).
        move=> X sE. move: (hfin X sE). by rewrite /fo_of_args /= -hv.
  Qed.

  Lemma print_ctor_ok L d fc args accE acc kl kv r l0 :
    #|L| = d -> fix_prefix L ->
    Forall2 (fun A a => fo_sorted_gen sig A a /\ print_ok A a) (fc_args fc) args ->
    args_at L l0 args -> evals (List.rev L ++ rho0) accE (vstr acc) ->
    nth_error L kl = Some kv ->
    kapps kv (vstr (print_acc (Con (fc_name fc) (fo_of_args Σ' args)) acc)) r ->
    evals (List.rev L ++ rho0) (print_ctor sig d accE kl fc l0) r.
  Proof.
    move=> hd hL hargs hlv hacc hk hkv. rewrite /print_ctor.
    have hlen := filter_vis_args _ herr _ _ (Forall2_impl hargs (fun _ _ h => proj1 h)).
    have hlen' : #|filter fo_vis (fc_args fc)| = #|fo_of_args Σ' args| by rewrite /fo_of_args length_map.
    move: hkv. case: (filter fo_vis _) hlen' => [|A As] hlen'.
    - case: (fo_of_args Σ' args) hlen' => [|? ?] //= _ hkv.
      apply: evals_app_k hkv; [exact: evals_var hd hk|exact: evals_str_app].
    - move=> hkv.
      have hkv' : kapps kv (vstr (String.String "(" (String.append (fc_name fc)
                    (print_args (fo_of_args Σ' args) (String.String ")" acc))))) r.
      { move: hkv hlen'. by case: (fo_of_args Σ' args). }
      apply: (print_args_ok _ _ hargs L d l0 _ (String.String ")" acc)) => //; first exact: evals_cons.
      move=> X sE hsE. apply: evals_app_k hkv'.
      + apply: evals_var => //. exact: nth_error_app_l.
      + apply: evals_cons. exact: evals_str_app.
  Qed.

  Lemma print_inner_ok ind t : fo_sorted_gen sig ind t -> print_ok ind t.
  Proof.
    apply: (fo_sorted_gen_elim sig print_ok) => [cs acc v|]; first by rewrite herr.
    move=> {}ind c args fc hc hs hP cs acc v kv r hcs hrel hkv.
    have hc' : nth_error cs c = Some fc by move: hc; rewrite /sig_ctor hcs.
    have hargs := Forall2_and _ _ _ _ hs hP.
    have hunb := is_unboxable_ctor_sig _ _ _ _ c hdecl hcs.
    have hcu := ctors_unboxable_sig _ _ _ hcs.
    rewrite (fo_of_value_con_gen _ _ _ _ _ _ hdecl hc) in hkv.
    rewrite rec_env_levels /print_inner.
    have hFs : fix_prefix (Fs ++ _) := fix_prefix_app _ _ fix_prefix_Fs.
    case hu: (ctors_unboxable cs).
    - move: hu hc' hcu. case: cs hcs => [|fc0 [|? ?]] // hcs hu hc' hcu.
      move: hc' hunb hargs hs hrel. clear hP hc. case: c => [|c] hc' hunb hargs hs hrel; last by clear hunb hrel; case: c hc'.
      move: hc' hargs hs hkv => [<-] hargs hs hkv. move: (hu) => /Nat.eqb_eq hlen.
      have hla := Forall2_length hargs. rewrite hlen in hla.
      case: args hargs hs hla hrel hkv => [|a [|? ?]] // hargs hs _ hrel hkv.
      have e : ErasureFirstorder.unbox_fo Σ' (tConstruct (key_ind ind) 0 [a]) = ErasureFirstorder.unbox_fo Σ' a.
      { change ((if ErasureFirstorder.is_unboxable_ctor Σ' (key_ind ind) 0 then ErasureFirstorder.unbox_fo Σ' a
                 else tConstruct (key_ind ind) 0 (map (ErasureFirstorder.unbox_fo Σ') [a])) = ErasureFirstorder.unbox_fo Σ' a).
        by rewrite hunb hcu hu. }
      rewrite e in hrel.
      apply: (print_ctor_ok _ _ _ [a]) hkv => //.
      + rewrite length_app length_Fs /=; lia.
      + move=> [|i] a' /= h; last by case: i h. case: h => <-. exists v. split => //.
        by rewrite (nth_error_Fs_app _ 0); last lia.
      + apply: evals_var; first by rewrite length_app length_Fs /=; lia.
        by rewrite (nth_error_Fs_app _ 1); last lia.
      + by rewrite (nth_error_Fs_app _ 2); last lia.
    - have hnu : ErasureFirstorder.is_unboxable_ctor Σ' (key_ind ind) c = false.
      { rewrite hunb. clear hunb. move: hrel; case: c {hc hc'} => [|c] //. by rewrite hcu. }
      move: hrel. rewrite ErasureFirstorder.unbox_fo_constr ?hnu //=.
      move hvs: (map _ args) => uargs hrel.
      inversion hrel as [|? ? ? vs hvs' e1 e2]; subst v.
      have hlen : #|vs| = #|fc_args fc|
        by rewrite -(Forall2_length hvs') -hvs length_map (Forall2_length hargs).
      apply: (evals_case _ _ _ _ _ _ c vs).
      + apply: evals_var; first by rewrite length_app length_Fs /=; lia.
        by rewrite (nth_error_Fs_app _ 0); last lia.
      + apply: find_branch_nth; first by rewrite nth_error_map hc'.
        by rewrite repeat_length hlen.
      + rewrite app_assoc -List.rev_app_distr.
        apply: print_ctor_ok hkv => //.
        * by rewrite !length_app length_Fs /= hlen; lia.
        * exact: fix_prefix_app.
        * move=> k a hk. rewrite -app_assoc (nth_error_Fs_app _ (3 + k)); last lia.
          have hu' : nth_error uargs k = Some (ErasureFirstorder.unbox_fo Σ' a) by rewrite -hvs nth_error_map hk.
          case: (Forall2_nth_error_Some_l _ _ _ _ _ _ _ hu' hvs') => [w [hw hr]].
          by exists w.
        * apply: evals_var; first by rewrite !length_app length_Fs /= hlen; lia.
          by rewrite -app_assoc (nth_error_Fs_app _ 1); last lia.
        * by rewrite -app_assoc (nth_error_Fs_app _ 2); last lia.
  Qed.
End Printer.

Section PrinterTop.
  Context {trace : Type} {Hf : @LambdaBox_resource nat} {Ht : @LambdaBox_resource trace}.
  Context (Σ : global_context).
  Local Notation evals := (@evals_to trace Hf Ht Σ).

  (** [v] is any runtime value of [t]: arbitrary at erased positions, which are not printed. *)
  Theorem gen_print_correct Σ' sig ind t rho ex ea acc v :
    sig_declared Σ' sig -> sig_lookup sig FoErased = None ->
    isSome (sig_lookup sig ind) -> fo_sorted_gen sig ind t ->
    vrel (ErasureFirstorder.unbox_fo Σ' t) v ->
    evals rho ex v -> evals rho ea (vstr acc) ->
    evals rho (app2 (gen_print sig ind) ex ea) (vstr (print_acc (fo_of_value Σ' t) acc)).
  Proof.
    move=> hdecl herr hl hs hrel hx ha.
    case hcs: (sig_lookup sig ind) hl => [cs|] // _.
    move: (sig_pos_lookup _ _ _ hcs) => [j hj].
    move: (sig_pos_spec _ _ _ hj) => [cs' [hnth hcs']].
    rewrite /gen_print hj /app2.
    apply: evals_app_clos ha _; first by apply: evals_app_clos hx _; exact: evals_lam.
    rewrite print_fix_eq.
    apply: (@evals_app3_fix _ _ _ Σ _ _ _ _ _ _ (print_mfix sig) j).
    - exact: evals_fix.
    - exact: print_mfix_body hnth.
    - by apply: evals_rel.
    - by apply: evals_rel.
    - exact: evals_lam.
    - apply: (print_inner_ok _ Σ' sig _ hdecl herr _ _ hs cs' acc v _ _ hcs' hrel).
      do 3 eexists. split; first reflexivity. by apply: evals_rel.
  Qed.
End PrinterTop.
