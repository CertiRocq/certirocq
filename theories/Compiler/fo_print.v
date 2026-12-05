(** * Printing and strict parsing of first-order terms as S-expressions, in plain Gallina *)

From Stdlib Require Import List Bool Lia.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require Import bytestring.

Import ListNotations.
Local Open Scope bs_scope.

(** First-order terms: a constructor name applied to arguments. *)
Inductive fo : Set := Con (name : String.t) (args : list fo).

(** Nested induction principle. *)
Definition fo_ind' (P : fo -> Prop) (H : forall c l, Forall P l -> P (Con c l)) : forall v, P v :=
  fix f v :=
    match v with
    | Con c l =>
      H c l ((fix g l : Forall P l :=
                match l with
                | [] => Forall_nil P
                | a :: l => Forall_cons a (f a) (g l)
                end) l)
    end.

(** Bytes that may not occur in names: space, newline, parentheses. *)
Definition is_special (b : Byte.byte) : bool :=
  match b with Byte.x20 | Byte.x0a | Byte.x28 | Byte.x29 => true | _ => false end.
Definition is_lpar (b : Byte.byte) : bool := match b with Byte.x28 => true | _ => false end.
Definition is_rpar (b : Byte.byte) : bool := match b with Byte.x29 => true | _ => false end.
Definition is_space (b : Byte.byte) : bool := match b with Byte.x20 => true | _ => false end.

Fixpoint plain (s : String.t) : bool :=
  match s with
  | String.EmptyString => true
  | String.String b s => negb (is_special b) && plain s
  end.

Definition valid_name (s : String.t) : bool :=
  match s with
  | String.EmptyString => false
  | String.String _ _ => plain s
  end.

Fixpoint wf_fo (v : fo) : bool :=
  match v with Con c l => valid_name c && forallb wf_fo l end.

(** Printing, in accumulator-passing style (linear time). *)
Definition print_args_with (f : fo -> String.t -> String.t) :=
  fix go (l : list fo) (acc : String.t) : String.t :=
    match l with
    | [] => acc
    | a :: l => String.String " "%byte (f a (go l acc))
    end.

Fixpoint print_acc (v : fo) (acc : String.t) : String.t :=
  match v with
  | Con c [] => String.append c acc
  | Con c l => String.String "("%byte (String.append c (print_args_with print_acc l (String.String ")"%byte acc)))
  end.

Notation print_args := (print_args_with print_acc).

Definition print (v : fo) : String.t := print_acc v String.EmptyString.

(** Printed well-formed terms are not empty (the input harness exits with status 1 on the
    empty string). *)
Lemma print_wf_nonempty v : wf_fo v = true -> print v <> String.EmptyString.
Proof.
  intros h. destruct v as [c [|a l]]; cbn in *; [| discriminate].
  destruct c; [discriminate h | cbn; discriminate].
Qed.

(** Parsing. [parse_name s] splits off the longest prefix of non-special bytes. *)
Fixpoint parse_name (s : String.t) : String.t * String.t :=
  match s with
  | String.EmptyString => (String.EmptyString, String.EmptyString)
  | String.String b s' =>
    if is_special b then (String.EmptyString, s)
    else let (c, r) := parse_name s' in (String.String b c, r)
  end.

Definition parse_atom (s : String.t) : option (fo * String.t) :=
  match parse_name s with
  | (String.EmptyString, _) => None
  | (c, r) => Some (Con c [], r)
  end.

(** Every call consumes at least one byte before recursing, so fuel [S (length s)] suffices. *)
Fixpoint parse_term (fuel : nat) (s : String.t) : option (fo * String.t) :=
  match fuel with
  | 0 => None
  | S n =>
    match s with
    | String.EmptyString => None
    | String.String b s' =>
      if is_lpar b then
        match parse_name s' with
        | (String.EmptyString, _) => None
        | (c, r) =>
          match parse_args n r with
          | Some ((_ :: _) as l, r') => Some (Con c l, r')
          | _ => None
          end
        end
      else parse_atom s
    end
  end
with parse_args (fuel : nat) (s : String.t) : option (list fo * String.t) :=
  match fuel with
  | 0 => None
  | S n =>
    match s with
    | String.EmptyString => None
    | String.String b s' =>
      if is_space b then
        match parse_term n s' with
        | Some (a, r) =>
          match parse_args n r with
          | Some (l, r') => Some (a :: l, r')
          | None => None
          end
        | None => None
        end
      else if is_rpar b then Some ([], s')
      else None
    end
  end.

Definition parse (s : String.t) : option fo :=
  match parse_term (S (String.length s)) s with
  | Some (v, String.EmptyString) => Some v
  | _ => None
  end.

(** Variant accepting one trailing newline. *)
Definition parse_nl (s : String.t) : option fo :=
  match parse_term (S (String.length s)) s with
  | Some (v, String.EmptyString) => Some v
  | Some (v, String.String Byte.x0a String.EmptyString) => Some v
  | _ => None
  end.

(** Proofs *)

Lemma is_lpar_spec b : is_lpar b = true -> b = Byte.x28.
Proof. destruct b; easy. Qed.
Lemma is_rpar_spec b : is_rpar b = true -> b = Byte.x29.
Proof. destruct b; easy. Qed.
Lemma is_space_spec b : is_space b = true -> b = Byte.x20.
Proof. destruct b; easy. Qed.
Lemma is_lpar_special b : is_lpar b = true -> is_special b = true.
Proof. destruct b; easy. Qed.

Definition delim (r : String.t) : bool :=
  match r with
  | String.EmptyString => true
  | String.String b _ => is_special b
  end.

Lemma length_append c r : String.length (c ++ r) = String.length c + String.length r.
Proof. induction c; simpl; auto. Qed.

Lemma parse_name_app c r : plain c = true -> delim r = true -> parse_name (c ++ r) = (c, r).
Proof.
  induction c as [|b c IH]; simpl; intros Hc Hr.
  - destruct r; simpl in *; [reflexivity|]. now rewrite Hr.
  - apply andb_prop in Hc as [Hb Hc]. apply negb_true_iff in Hb. now rewrite Hb, IH.
Qed.

Lemma parse_name_spec s c r : parse_name s = (c, r) -> s = c ++ r /\ plain c = true.
Proof.
  revert c r; induction s as [|b s IH]; simpl; intros c r H.
  - now inversion H.
  - destruct (is_special b) eqn:Hb.
    + now inversion H.
    + destruct (parse_name s) as [c' r'] eqn:E. inversion H; subst.
      destruct (IH _ _ eq_refl) as [-> Hc]. simpl. now rewrite Hb, Hc.
Qed.

Lemma print_acc_nil c acc : print_acc (Con c []) acc = c ++ acc.
Proof. reflexivity. Qed.

Lemma print_acc_cons c a l acc :
  print_acc (Con c (a :: l)) acc =
  String.String "("%byte (c ++ print_args (a :: l) (String.String ")"%byte acc)).
Proof. reflexivity. Qed.

Lemma print_acc_length v acc : String.length acc <= String.length (print_acc v acc).
Proof.
  revert acc; induction v as [c l IH] using fo_ind'; intros acc.
  assert (Hl : forall acc, String.length acc <= String.length (print_args l acc)).
  { induction IH as [|a l Ha Hl IHl]; intros acc'; simpl; [lia|].
    specialize (IHl acc'). specialize (Ha (print_args l acc')). lia. }
  destruct l as [|a l]; [simpl; rewrite length_append; lia|].
  rewrite print_acc_cons. specialize (Hl (String.String ")"%byte acc)).
  revert Hl. generalize (print_args (a :: l) (String.String ")"%byte acc)). intros t Ht.
  simpl in *. rewrite length_append. lia.
Qed.

Lemma parse_term_lpar n s :
  parse_term (S n) (String.String "("%byte s) =
  match parse_name s with
  | (String.EmptyString, _) => None
  | (c, r) =>
    match parse_args n r with
    | Some ((_ :: _) as l, r') => Some (Con c l, r')
    | _ => None
    end
  end.
Proof. reflexivity. Qed.

Lemma parse_term_complete v :
  wf_fo v = true -> forall n acc, delim acc = true -> String.length (print_acc v acc) < n ->
  parse_term n (print_acc v acc) = Some (v, acc).
Proof.
  induction v as [c l IH] using fo_ind'; intros Hwf n acc Hd Hlen.
  simpl in Hwf. apply andb_prop in Hwf as [Hc Hl].
  destruct c as [|b c']; [discriminate|]. set (c := String.String b c') in *.
  destruct n as [|n]; [lia|].
  destruct l as [|a l].
  - rewrite print_acc_nil in *.
    assert (Hb : negb (is_special b) = true) by (simpl in Hc; now apply andb_prop in Hc).
    assert (Hlp : is_lpar b = false).
    { destruct (is_lpar b) eqn:E; auto. apply is_lpar_special in E. now rewrite E in Hb. }
    simpl. rewrite Hlp. unfold parse_atom.
    change (String.String b (c' ++ acc)) with (c ++ acc).
    rewrite parse_name_app; [reflexivity|exact Hc|exact Hd].
  - rewrite print_acc_cons in *. simpl in Hlen. rewrite length_append in Hlen.
    rewrite parse_term_lpar, parse_name_app; [|exact Hc|reflexivity]. unfold c.
    enough (H : forall n, String.length (print_args (a :: l) (String.String ")"%byte acc)) < n ->
               parse_args n (print_args (a :: l) (String.String ")"%byte acc)) = Some (a :: l, acc)).
    { rewrite H; [reflexivity|]. simpl in Hlen |- *. lia. }
    clear Hlen Hc. revert IH Hl. generalize (a :: l) as k; clear a l; intros k IH Hl.
    induction IH as [|a l Ha Hl' IHl]; intros [|m] Hlen; simpl in Hlen; try lia.
    + reflexivity.
    + simpl in Hl. apply andb_prop in Hl as [Hwa Hwl].
      simpl. pose proof (print_acc_length a (print_args l (String.String ")"%byte acc))).
      rewrite Ha, IHl; auto. all: try (destruct l; reflexivity). all: lia.
Qed.

Lemma wf_fo_eq c l : wf_fo (Con c l) = valid_name c && forallb wf_fo l.
Proof. reflexivity. Qed.

Lemma parse_term_eq n b s :
  parse_term (S n) (String.String b s) =
  if is_lpar b then
    match parse_name s with
    | (String.EmptyString, _) => None
    | (c, r) =>
      match parse_args n r with
      | Some ((_ :: _) as l, r') => Some (Con c l, r')
      | _ => None
      end
    end
  else parse_atom (String.String b s).
Proof. reflexivity. Qed.

Lemma parse_args_eq n b s :
  parse_args (S n) (String.String b s) =
  if is_space b then
    match parse_term n s with
    | Some (a, r) =>
      match parse_args n r with
      | Some (l, r') => Some (a :: l, r')
      | None => None
      end
    | None => None
    end
  else if is_rpar b then Some ([], s)
  else None.
Proof. reflexivity. Qed.

Lemma parse_sound n :
  (forall s v r, parse_term n s = Some (v, r) -> s = print_acc v r /\ wf_fo v = true) /\
  (forall s l r, parse_args n s = Some (l, r) ->
     s = print_args l (String.String ")"%byte r) /\ forallb wf_fo l = true).
Proof.
  induction n as [|n [IHt IHa]]; split; intros s ? r H; try discriminate.
  - destruct s as [|b s]; [discriminate|]. rewrite parse_term_eq in H.
    destruct (is_lpar b) eqn:Eb.
    + apply is_lpar_spec in Eb; subst b.
      destruct (parse_name s) as [[|b c] r0] eqn:En; [discriminate|].
      destruct (parse_args n r0) as [[[|a l] r1]|] eqn:Ea; try discriminate.
      injection H as <- <-. apply parse_name_spec in En as [-> Hc].
      apply IHa in Ea as [-> Hl]. rewrite print_acc_cons. split; [reflexivity|].
      rewrite wf_fo_eq, Hl, andb_true_r. exact Hc.
    + unfold parse_atom in H.
      destruct (parse_name (String.String b s)) as [[|b' c] r0] eqn:En; [discriminate|].
      injection H as <- <-. apply parse_name_spec in En as [-> Hc]. split; [reflexivity|].
      rewrite wf_fo_eq. simpl forallb. rewrite andb_true_r. exact Hc.
  - destruct s as [|b s]; [discriminate|]. rewrite parse_args_eq in H.
    destruct (is_space b) eqn:Eb.
    + apply is_space_spec in Eb; subst b.
      destruct (parse_term n s) as [[a r0]|] eqn:Et; [|discriminate].
      destruct (parse_args n r0) as [[l' r1]|] eqn:Ea; [|discriminate].
      injection H as <- <-. apply IHt in Et as [-> Ha]. apply IHa in Ea as [-> Hl].
      split; [reflexivity|]. simpl. now rewrite Ha, Hl.
    + destruct (is_rpar b) eqn:Er; [|discriminate]. apply is_rpar_spec in Er; subst b.
      injection H as <- <-. split; reflexivity.
Qed.

(** Main theorems. *)

Theorem parse_print v : wf_fo v = true -> parse (print v) = Some v.
Proof.
  intros H. unfold parse, print. rewrite parse_term_complete; auto.
Qed.

Theorem print_parse s v : parse s = Some v -> print v = s /\ wf_fo v = true.
Proof.
  unfold parse. intros H.
  destruct (parse_term _ s) as [[v' [|b r]]|] eqn:E; try discriminate.
  injection H as <-. apply (proj1 (parse_sound _)) in E as [-> Hw]. now split.
Qed.

Theorem print_inj v1 v2 : wf_fo v1 = true -> wf_fo v2 = true -> print v1 = print v2 -> v1 = v2.
Proof.
  intros H1 H2 E. apply parse_print in H1, H2. rewrite E, H2 in H1. now injection H1.
Qed.

(** Trailing-newline variant. *)

Definition newline : String.t := String.String Byte.x0a String.EmptyString.

Lemma append_assoc x y z : (x ++ y) ++ z = x ++ (y ++ z).
Proof. induction x; simpl; congruence. Qed.

Lemma print_acc_app v x y : print_acc v (x ++ y) = print_acc v x ++ y.
Proof.
  revert x; induction v as [c l IH] using fo_ind'; intros x.
  assert (Hl : forall x, print_args l (x ++ y) = print_args l x ++ y).
  { induction IH as [|a l Ha Hl IHl]; intros x'; [reflexivity|]. simpl. now rewrite IHl, Ha. }
  destruct l as [|a l]; [simpl; now rewrite append_assoc|].
  rewrite !print_acc_cons.
  change (String.String ")"%byte (x ++ y)) with ((String.String ")"%byte x) ++ y).
  rewrite Hl. simpl. now rewrite append_assoc.
Qed.

Lemma print_acc_print v acc : print_acc v acc = print v ++ acc.
Proof. apply (print_acc_app v String.EmptyString acc). Qed.

Theorem parse_nl_print v : wf_fo v = true -> parse_nl (print v) = Some v.
Proof. intros H. unfold parse_nl, print. rewrite parse_term_complete; auto. Qed.

Theorem parse_nl_print_nl v : wf_fo v = true -> parse_nl (print v ++ newline) = Some v.
Proof.
  intros H. unfold parse_nl. rewrite <- print_acc_print, parse_term_complete; auto.
Qed.

Theorem parse_nl_sound s v :
  parse_nl s = Some v -> wf_fo v = true /\ (s = print v \/ s = print v ++ newline).
Proof.
  unfold parse_nl. intros H.
  destruct (parse_term _ s) as [[v' r]|] eqn:E; [|discriminate].
  apply (proj1 (parse_sound _)) in E as [-> Hw].
  rewrite print_acc_print.
  destruct r as [|b [|]]; try discriminate.
  - injection H as <-. split; auto. left. clear. induction (print v'); simpl; congruence.
  - destruct b; try discriminate. injection H as <-. auto.
  - destruct b; discriminate.
Qed.


(** * Per-type conversions [to_fo] / [of_fo] *)

Fixpoint name_eqb (x y : String.t) : bool :=
  match x, y with
  | String.EmptyString, String.EmptyString => true
  | String.String a x, String.String b y => Byte.eqb a b && name_eqb x y
  | _, _ => false
  end.

Definition obind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

(** Round-trip lemmas for components are registered in these databases. *)
Create HintDb fo_rt.
Create HintDb fo_wf.

Ltac fo_step :=
  match goal with
  | H : _ = Some _ |- _ => rewrite H
  | H : forall _, _ = Some _ |- _ => rewrite H
  | H : _ = true |- _ => rewrite H
  | H : forall _, _ = true |- _ => rewrite H
  end.

(** Proves [of_fo (to_fo a) = Some a] and [wf_fo (to_fo a) = true] by induction on [a]. *)
Ltac fo_auto :=
  let a := fresh "a" in
  intros a; induction a; simpl;
  repeat (first [progress autorewrite with fo_rt fo_wf | fo_step]; simpl);
  reflexivity.

Definition to_fo_bool (b : bool) : fo := if b then Con "true" [] else Con "false" [].
Definition of_fo_bool (v : fo) : option bool :=
  match v with
  | Con c [] => if name_eqb c "true" then Some true else if name_eqb c "false" then Some false else None
  | _ => None
  end.
Lemma of_to_bool : forall b, of_fo_bool (to_fo_bool b) = Some b. Proof. fo_auto. Qed.
Lemma wf_to_bool : forall b, wf_fo (to_fo_bool b) = true. Proof. fo_auto. Qed.

Fixpoint to_fo_nat (n : nat) : fo :=
  match n with O => Con "O" [] | S n => Con "S" [to_fo_nat n] end.
Fixpoint of_fo_nat (v : fo) : option nat :=
  match v with
  | Con c args =>
    if name_eqb c "O" then match args with [] => Some O | _ => None end
    else if name_eqb c "S" then
      match args with [a] => obind (of_fo_nat a) (fun n => Some (S n)) | _ => None end
    else None
  end.
Lemma of_to_nat : forall n, of_fo_nat (to_fo_nat n) = Some n. Proof. fo_auto. Qed.
Lemma wf_to_nat : forall n, wf_fo (to_fo_nat n) = true. Proof. fo_auto. Qed.
#[export] Hint Rewrite of_to_nat : fo_rt.
#[export] Hint Rewrite wf_to_nat : fo_wf.

Section List.
  Context {A : Type} (f : A -> fo) (g : fo -> option A).

  Fixpoint to_fo_list (l : list A) : fo :=
    match l with [] => Con "nil" [] | x :: l => Con "cons" [f x; to_fo_list l] end.
  Fixpoint of_fo_list (v : fo) : option (list A) :=
    match v with
    | Con c args =>
      if name_eqb c "nil" then match args with [] => Some [] | _ => None end
      else if name_eqb c "cons" then
        match args with
        | [a; b] => obind (g a) (fun x => obind (of_fo_list b) (fun l => Some (x :: l)))
        | _ => None
        end
      else None
    end.

  Lemma of_to_list : (forall x, g (f x) = Some x) -> forall l, of_fo_list (to_fo_list l) = Some l.
  Proof. intros H. fo_auto. Qed.
  Lemma wf_to_list : (forall x, wf_fo (f x) = true) -> forall l, wf_fo (to_fo_list l) = true.
  Proof. intros H. fo_auto. Qed.
End List.

Definition to_fo_list_nat := to_fo_list to_fo_nat.
Definition of_fo_list_nat := of_fo_list of_fo_nat.
Lemma of_to_list_nat l : of_fo_list_nat (to_fo_list_nat l) = Some l.
Proof. exact (of_to_list _ _ of_to_nat l). Qed.
Lemma wf_to_list_nat l : wf_fo (to_fo_list_nat l) = true.
Proof. exact (wf_to_list _ wf_to_nat l). Qed.

Section Prod.
  Context {A B : Type} (fA : A -> fo) (gA : fo -> option A) (fB : B -> fo) (gB : fo -> option B).

  Definition to_fo_prod (p : A * B) : fo := let (a, b) := p in Con "pair" [fA a; fB b].
  Definition of_fo_prod (v : fo) : option (A * B) :=
    match v with
    | Con c [a; b] =>
      if name_eqb c "pair" then obind (gA a) (fun x => obind (gB b) (fun y => Some (x, y)))
      else None
    | _ => None
    end.

  Lemma of_to_prod : (forall x, gA (fA x) = Some x) -> (forall y, gB (fB y) = Some y) ->
    forall p, of_fo_prod (to_fo_prod p) = Some p.
  Proof. intros HA HB. fo_auto. Qed.
  Lemma wf_to_prod : (forall x, wf_fo (fA x) = true) -> (forall y, wf_fo (fB y) = true) ->
    forall p, wf_fo (to_fo_prod p) = true.
  Proof. intros HA HB. fo_auto. Qed.
End Prod.

(** Bytes: the constructor name of [b] is ["x"] followed by two lowercase hex digits. *)
Definition hex_digit (b0 b1 b2 b3 : bool) : Byte.byte :=
  match b3, b2, b1, b0 with
  | false, false, false, false => "0" | false, false, false, true => "1"
  | false, false, true, false => "2" | false, false, true, true => "3"
  | false, true, false, false => "4" | false, true, false, true => "5"
  | false, true, true, false => "6" | false, true, true, true => "7"
  | true, false, false, false => "8" | true, false, false, true => "9"
  | true, false, true, false => "a" | true, false, true, true => "b"
  | true, true, false, false => "c" | true, true, false, true => "d"
  | true, true, true, false => "e" | true, true, true, true => "f"
  end%byte.

Definition of_hex_digit (h : Byte.byte) : option (bool * bool * bool * bool) :=
  match h with
  | "0" => Some (false, false, false, false) | "1" => Some (true, false, false, false)
  | "2" => Some (false, true, false, false) | "3" => Some (true, true, false, false)
  | "4" => Some (false, false, true, false) | "5" => Some (true, false, true, false)
  | "6" => Some (false, true, true, false) | "7" => Some (true, true, true, false)
  | "8" => Some (false, false, false, true) | "9" => Some (true, false, false, true)
  | "a" => Some (false, true, false, true) | "b" => Some (true, true, false, true)
  | "c" => Some (false, false, true, true) | "d" => Some (true, false, true, true)
  | "e" => Some (false, true, true, true) | "f" => Some (true, true, true, true)
  | _ => None
  end%byte.

Definition to_fo_byte (b : Byte.byte) : fo :=
  let '(b0, (b1, (b2, (b3, (b4, (b5, (b6, b7))))))) := Byte.to_bits b in
  Con (String.String "x" (String.String (hex_digit b4 b5 b6 b7)
         (String.String (hex_digit b0 b1 b2 b3) String.EmptyString))) [].

Definition of_fo_byte (v : fo) : option Byte.byte :=
  match v with
  | Con (String.String x (String.String hi (String.String lo String.EmptyString))) [] =>
    if Byte.eqb x "x" then
      match of_hex_digit hi, of_hex_digit lo with
      | Some (b4, b5, b6, b7), Some (b0, b1, b2, b3) =>
        Some (Byte.of_bits (b0, (b1, (b2, (b3, (b4, (b5, (b6, b7))))))))
      | _, _ => None
      end
    else None
  | _ => None
  end.

Lemma of_to_byte b : of_fo_byte (to_fo_byte b) = Some b.
Proof. destruct b; reflexivity. Qed.
Lemma wf_to_byte b : wf_fo (to_fo_byte b) = true.
Proof. destruct b; reflexivity. Qed.
#[export] Hint Rewrite of_to_byte : fo_rt.
#[export] Hint Rewrite wf_to_byte : fo_wf.

Fixpoint to_fo_string (s : String.t) : fo :=
  match s with
  | String.EmptyString => Con "EmptyString" []
  | String.String b s => Con "String" [to_fo_byte b; to_fo_string s]
  end.
Fixpoint of_fo_string (v : fo) : option String.t :=
  match v with
  | Con c args =>
    if name_eqb c "EmptyString" then match args with [] => Some String.EmptyString | _ => None end
    else if name_eqb c "String" then
      match args with
      | [a; b] => obind (of_fo_byte a) (fun x => obind (of_fo_string b) (fun s => Some (String.String x s)))
      | _ => None
      end
    else None
  end.
Lemma of_to_string : forall s, of_fo_string (to_fo_string s) = Some s. Proof. fo_auto. Qed.
Lemma wf_to_string : forall s, wf_fo (to_fo_string s) = true. Proof. fo_auto. Qed.

Inductive tree := Leaf | Node (l : tree) (n : nat) (r : tree).

Fixpoint to_fo_tree (t : tree) : fo :=
  match t with
  | Leaf => Con "Leaf" []
  | Node l n r => Con "Node" [to_fo_tree l; to_fo_nat n; to_fo_tree r]
  end.
Fixpoint of_fo_tree (v : fo) : option tree :=
  match v with
  | Con c args =>
    if name_eqb c "Leaf" then match args with [] => Some Leaf | _ => None end
    else if name_eqb c "Node" then
      match args with
      | [a1; a2; a3] =>
        obind (of_fo_tree a1) (fun l => obind (of_fo_nat a2) (fun n =>
          obind (of_fo_tree a3) (fun r => Some (Node l n r))))
      | _ => None
      end
    else None
  end.
Lemma of_to_tree : forall t, of_fo_tree (to_fo_tree t) = Some t. Proof. fo_auto. Qed.
Lemma wf_to_tree : forall t, wf_fo (to_fo_tree t) = true. Proof. fo_auto. Qed.

Example print_ex :
  print (to_fo_prod to_fo_list_nat to_fo_string ([0; 1], "A")) =
  "(pair (cons O (cons (S O) nil)) (String x41 EmptyString))".
Proof. reflexivity. Qed.

Example parse_ex :
  obind (parse "(Node Leaf (S O) (Node Leaf O Leaf))") of_fo_tree = Some (Node Leaf 1 (Node Leaf 0 Leaf)).
Proof. reflexivity. Qed.
