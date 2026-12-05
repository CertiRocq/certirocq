(** * Generated λ□ printers ([gen_print]), parsers ([gen_parse], [gen_top]) and wrapper ([wrap])

    [var d l] is the de Bruijn level [l] at depth [d]; entry [j] of [sig] sits at level [j]. *)

From Stdlib Require Import ssreflect ssrbool List NArith Lia.
From Stdlib Require Strings.Byte.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames BasicAst Universes.
From MetaRocq.Erasure Require Import EAst EWellformed.
From MetaRocq.Erasure Require EGlobalEnv EImplementBox.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From CertiRocq.Compiler Require Import metarocq_pipeline fo_print fo_sig string_value.

Import ListNotations.
Local Open Scope bs_scope.

(** ** Helpers *)

Definition var (d l : nat) : term := tRel (d - S l).
Definition app2 (f a b : term) : term := tApp (tApp f a) b.
Definition anon (n : nat) : list name := repeat nAnon n.

Definition e_empty : term := tConstruct string_ind 0 [].
Definition e_cons (b t : term) : term := tConstruct string_ind 1 [b; t].

(** [str_app s t] evaluates to [String.append s v] if [t] evaluates to [v]. *)
Fixpoint str_app (s : String.t) (t : term) : term :=
  match s with
  | String.EmptyString => t
  | String.String b s => e_cons (e_of_byte b) (str_app s t)
  end.

Lemma str_app_empty s : str_app s e_empty = e_of_string s.
Proof. by elim: s => //= b s ->. Qed.

(* The empty string, which no printed value is: the input harness ([Codegen/Harness_input.v])
   exits with status 1 on it. *)
Definition err_msg : String.t := "".
Definition e_err : term := e_of_string err_msg.

(** Position of the first entry of [ind] in [sig]: the index of its function in the [tFix]. *)
Fixpoint sig_pos (sig : fo_sig) (ind : fo_ty) : option nat :=
  match sig with
  | [] => None
  | (J, _) :: sig => if eqb J ind then Some 0 else option_map S (sig_pos sig ind)
  end.

Lemma sig_pos_spec sig ind j :
  sig_pos sig ind = Some j -> exists cs, nth_error sig j = Some (ind, cs) /\ sig_lookup sig ind = Some cs.
Proof.
  elim: sig j => [|[J cs] sig IH] j //=.
  case: (eqb_specT J ind) => [<- [<-]|_]; first by exists cs.
  case h: sig_pos => [j'|] //= [<-]. exact: IH.
Qed.

Lemma sig_pos_lookup sig ind cs : sig_lookup sig ind = Some cs -> exists j, sig_pos sig ind = Some j.
Proof.
  elim: sig => [|[J cs'] sig IH] //=.
  case: (eqb_specT J ind) => _; first by exists 0.
  move=> /IH [j ->]. by exists (S j).
Qed.

(** Single constructor with one argument: unboxed by [EUnboxing] ([sig_unboxable]). *)
Definition ctors_unboxable (cs : list fo_ctor) : bool :=
  match cs with [fc] => #|fc_args fc| =? 1 | _ => false end.

Lemma ctors_unboxable_sig sig ind cs :
  sig_lookup sig ind = Some cs -> sig_unboxable sig ind 0 = ctors_unboxable cs.
Proof. by rewrite /sig_unboxable => ->. Qed.

Definition mk_fix (na : String.t) (bodies : list term) (j : nat) : term :=
  tFix (map (fun b => {| dname := nNamed na; dbody := b; rarg := 0 |}) bodies) j.

(** ** Reversal *)

(** [rev s acc]: context of the second branch [s'; b; acc; s; rev]. *)
Definition gen_rev : term :=
  mk_fix "rev" [tLambda (nNamed "s") (tLambda (nNamed "acc")
    (tCase (string_ind, 0) (tRel 1)
       [([], tRel 0);
        ([nNamed "b"; nNamed "s"], app2 (tRel 4) (tRel 0) (e_cons (tRel 1) (tRel 2)))]))] 0.

(** ** Printer *)

(** CPS printers: every call is a tail call, so the GC does not rescan a deep stack. *)

Definition app3 (f a b c : term) : term := tApp (app2 f a b) c.

(** Call of the printer of [A] at depth [d] with continuation [k]; [k acc] if [A] has no entry
    (excluded by [sig_closed]). *)
Definition print_call (sig : fo_sig) (d : nat) (A : fo_ty) (x acc k : term) : term :=
  match sig_pos sig A with Some j => app3 (var d j) x acc k | None => tApp k acc end.

(** Sorts of printed (not erased) fields. *)
Definition fo_vis (A : fo_ty) : bool := match A with FoErased => false | _ => true end.

(** Prints the arguments of sorts [As] at levels [l, l+1, ...], last first; erased fields skipped. *)
Fixpoint print_args_gen (sig : fo_sig) (d : nat) (As : list fo_ty) (l : nat) (acc : term)
  (fin : nat -> term -> term) : term :=
  match As with
  | [] => fin d acc
  | A :: As =>
    if fo_vis A then
      print_args_gen sig d As (S l) acc (fun d' s =>
        print_call sig d' A (var d' l) s
          (tLambda (nNamed "s") (fin (S d') (e_cons (e_of_byte " ") (var (S d') d')))))
    else print_args_gen sig d As (S l) acc fin
  end.

(** [k (print_acc (Con name args) acc)], arguments at levels [l0, l0+1, ...], [k] at level [kl]. *)
Definition print_ctor (sig : fo_sig) (d : nat) (acc : term) (kl : nat) (fc : fo_ctor) (l0 : nat) : term :=
  match filter fo_vis (fc_args fc) with
  | [] => tApp (var d kl) (str_app (fc_name fc) acc)
  | _ => print_args_gen sig d (fc_args fc) l0 (e_cons (e_of_byte ")") acc)
          (fun d' s => tApp (var d' kl) (e_cons (e_of_byte "(") (str_app (fc_name fc) s)))
  end.

(** Printer of [ind]: [v], [acc], [k] at levels [n], [S n], [S (S n)]. *)
Definition print_body (sig : fo_sig) (n : nat) (ind : fo_ty) (cs : list fo_ctor) : term :=
  let d := S (S (S n)) in
  tLambda (nNamed "v") (tLambda (nNamed "acc") (tLambda (nNamed "k")
    (if ctors_unboxable cs then
       match cs with
       | [fc] => print_ctor sig d (var d (S n)) (S (S n)) fc n
       | _ => tApp (var d (S (S n))) (var d (S n))
       end
     else
       tCase (key_ind ind, 0) (var d n)
         (map (fun fc => let m := #|fc_args fc| in
                (anon m, print_ctor sig (d + m) (var (d + m) (S n)) (S (S n)) fc d)) cs)))).

Definition print_fix (sig : fo_sig) (j : nat) : term :=
  mk_fix "print" (map (fun e => print_body sig #|sig| e.1 e.2) sig) j.

(** [v ↦ acc ↦ print_acc v acc]: the printer with the identity continuation. *)
Definition gen_print (sig : fo_sig) (ind : fo_ty) : term :=
  match sig_pos sig ind with
  | Some j => tLambda (nNamed "v") (tLambda (nNamed "acc")
               (app3 (print_fix sig j) (tRel 1) (tRel 0) (tLambda (nNamed "s") (tRel 0))))
  | None => tLambda (nNamed "v") (tLambda (nNamed "acc") (tRel 0))
  end.

(** ** Parser

    One [tFix]: [parse_j] per entry, then [beq], [hi], [neq], [spec], [top]. *)

Definition fix_size (sig : fo_sig) : nat := #|sig| + 5.

Definition e_true : term := e_cons (e_of_byte "1") e_empty.
Definition e_false : term := e_empty.

(** [if c then t else e]; [t] is under the two binders of [String]. *)
Definition str_if (c t e : term) : term := tCase (string_ind, 0) c [([], e); (anon 2, t)].

(** [nib f t]: the byte [f (Byte.to_nat t)], for [f] below 256 on [0 .. 255]. *)
Definition nib (f : nat -> nat) (t : term) : term :=
  tCase (byte_ind, 0) t (map (fun i => ([], tConstruct byte_ind (f i) [])) (seq 0 256)).

Definition nib_hi (i : nat) : nat := Nat.div i 16.
Definition nib_lo (i : nat) : nat := Nat.modulo i 16.

(** Helper bodies; [nf] is the size of the fix, arguments at levels [nf], [S nf].
    [beq x y]: [x = y], as [neq (hi x) (hi y) && neq (lo x) (lo y)] with [lo] inlined. *)
Definition beq_body (lb nf : nat) : term :=
  let d := S (S nf) in
  let d2 := S (S d) in
  tLambda (nNamed "x") (tLambda (nNamed "y")
    (str_if (app2 (var d (lb + 2)) (tApp (var d (S lb)) (var d nf)) (tApp (var d (S lb)) (var d (S nf))))
       (app2 (var d2 (lb + 2)) (nib nib_lo (var d2 nf)) (nib nib_lo (var d2 (S nf))))
       e_false)).

(** [hi b]: the high nibble of [b], as the byte [Byte.to_nat b / 16]. *)
Definition hi_body (lb nf : nat) : term :=
  let d := S nf in
  tLambda (nNamed "b") (nib nib_hi (var d nf)).

(** [neq u v]: [u = v], for [u] below [x10] (a nibble). *)
Definition neq_body (lb nf : nat) : term :=
  let d := S (S nf) in
  tLambda (nNamed "u") (tLambda (nNamed "v")
    (tCase (byte_ind, 0) (var d nf)
       (map (fun i => ([], if Nat.ltb i 16 then
                             tCase (byte_ind, 0) (var d (S nf))
                               (map (fun j => ([], if Nat.eqb i j then e_true else e_false)) (seq 0 256))
                           else e_false)) (seq 0 256)))).

(** [spec b]: [is_special b]. *)
Definition special_bytes : list Byte.byte := [Byte.x20; Byte.x0a; Byte.x28; Byte.x29].

Definition spec_body (lb nf : nat) : term :=
  let d := S nf in
  tLambda (nNamed "b")
    (fold_right (fun c e => str_if (app2 (var d lb) (var d nf) (e_of_byte c)) e_true e) e_false special_bytes).

(** Match the literal [lit] on the string at level [ls], then [succ d' l'] with the rest at
    level [l']; on mismatch [fail d']. *)
Fixpoint match_lit (lb : nat) (lit : String.t) (d ls : nat) (fail : nat -> term) (succ : nat -> nat -> term) : term :=
  match lit with
  | String.EmptyString => succ d ls
  | String.String b lit =>
    tCase (string_ind, 0) (var d ls)
      [([], fail d);
       ([nNamed "b"; nNamed "s"],
        str_if (app2 (var (S (S d)) lb) (var (S (S d)) d) (e_of_byte b))
          (match_lit lb lit (S (S (S (S d)))) (S d) fail succ) (fail (S (S d))))]
  end.

(** End of a name: the string at level [ls] is empty or starts with a special byte (not
    consumed); then [succ d']. *)
Definition delim (lb d ls : nat) (fail : nat -> term) (succ : nat -> term) : term :=
  tCase (string_ind, 0) (var d ls)
    [([], succ d);
     ([nNamed "b"; nNamed "s"],
      str_if (tApp (var (S (S d)) (lb + 3)) (var (S (S d)) d)) (succ (S (S (S (S d))))) (fail (S (S d))))].

(** Parses [" " a1 " " a2 ... ")"] from level [l], then [fin] on the argument levels. *)
Fixpoint parse_args_gen (sig : fo_sig) (close : bool) (As : list fo_ty) (d l : nat) (args : list nat)
  (fail : nat -> term) (fin : nat -> nat -> list nat -> term) : term :=
  match As with
  | [] => if close then match_lit #|sig| ")" d l fail (fun d' l' => fin d' l' args) else fin d l args
  | A :: As =>
    if fo_vis A then
      match_lit #|sig| " " d l fail (fun d1 l1 =>
        match sig_pos sig A with
        | Some j =>
          app2 (var d1 j) (var d1 l1)
            (tLambda (nNamed "a") (tLambda (nNamed "s")
               (parse_args_gen sig close As (S (S d1)) (S d1) (List.app args [d1]) fail fin)))
        | None => e_err
        end)
    else tLetIn (nNamed "a") (tRel d) (parse_args_gen sig close As (S d) l (List.app args [d]) fail fin)
  end.

Definition parse_fin (ind : fo_ty) (unboxed : bool) (lk c : nat) (d' l' : nat) (args : list nat) : term :=
  app2 (var d' lk)
    (if unboxed then match args with [a] => var d' a | _ => e_err end
     else tConstruct (key_ind ind) c (map (var d') args))
    (var d' l').

(** Attempt constructor [c] ([fc]) of [ind] on the string at level [ls]; continuation [k] at
    level [lk], failure function at level [lf] (applied to the string). *)
Definition parse_ctor (sig : fo_sig) (ind : fo_ty) (unboxed : bool) (d ls lk lf c : nat)
  (fc : fo_ctor) : term :=
  let fail d' := tApp (var d' lf) (var d' ls) in
  let fin := parse_fin ind unboxed lk c in
  match filter fo_vis (fc_args fc) with
  | [] => match_lit #|sig| (fc_name fc) d ls fail
            (fun d' l' => delim #|sig| d' l' fail (fun d'' => parse_args_gen sig false (fc_args fc) d'' l' [] fail fin))
  | _ => match_lit #|sig| (String.String "(" (fc_name fc)) d ls fail
            (fun d' l' => parse_args_gen sig true (fc_args fc) d' l' [] fail fin)
  end.

(** Constructors [c, c+1, ...] in order: [let fail := λ s'. <attempts c+1 ... on s'> in <attempt c on s>]. *)
Fixpoint parse_attempts (sig : fo_sig) (ind : fo_ty) (unboxed : bool) (d ls lk c : nat)
  (cs : list fo_ctor) : term :=
  match cs with
  | [] => e_err
  | fc :: cs' =>
    tLetIn (nNamed "fail") (tLambda (nNamed "s") (parse_attempts sig ind unboxed (S d) d lk (S c) cs'))
      (parse_ctor sig ind unboxed (S d) ls lk d c fc)
  end.

(** [s] at level [nf], [k] at level [S nf]. *)
Definition parse_body (sig : fo_sig) (nf : nat) (ind : fo_ty) (cs : list fo_ctor) : term :=
  tLambda (nNamed "s") (tLambda (nNamed "k")
    (parse_attempts sig ind (ctors_unboxable cs) (S (S nf)) nf (S nf) 0 cs)).

(** [top s k]: parse an [A] from [s], accept the rest [""] or ["\n"], then [k a ""]. *)
Definition top_body (sig : fo_sig) (A : fo_ty) : term :=
  let nf := fix_size sig in
  let d := S (S nf) in
  tLambda (nNamed "s") (tLambda (nNamed "k")
    match sig_pos sig A with
    | None => e_err
    | Some j =>
      app2 (var d j) (var d nf) (tLambda (nNamed "a") (tLambda (nNamed "rest")
        (let ok d' := app2 (var d' (S nf)) (var d' d) e_empty in
         let d2 := S (S d) in let d4 := S (S d2) in
         tCase (string_ind, 0) (var d2 (S d))
           [([], ok d2);
            ([nNamed "b"; nNamed "r"],
             str_if (app2 (var d4 #|sig|) (var d4 d2) (e_of_byte Byte.x0a))
               (tCase (string_ind, 0) (var (S (S d4)) (S d2)) [([], ok (S (S d4))); (anon 2, e_err)])
               e_err)])))
    end).

Definition parse_fix (sig : fo_sig) (A : fo_ty) (j : nat) : term :=
  let lb := #|sig| in let nf := fix_size sig in
  mk_fix "parse" (map (fun e => parse_body sig nf e.1 e.2) sig ++
                  [beq_body lb nf; hi_body lb nf; neq_body lb nf; spec_body lb nf; top_body sig A]) j.

(** The parser of [ind] (its [top] is unused). *)
Definition gen_parse (sig : fo_sig) (ind : fo_ty) : term :=
  match sig_pos sig ind with
  | Some j => parse_fix sig ind j
  | None => tLambda (nNamed "s") (tLambda (nNamed "k") e_err)
  end.

Definition gen_top (sig : fo_sig) (A : fo_ty) : term := parse_fix sig A (#|sig| + 4).

(** ** Wrapper *)

(** Input (reversed) at [tRel 0]. [g] is closed and arbitrary (not necessarily a λ); [g a]
    runs in the data-only environment [rest; a; input]. *)
Definition fo_wrapper (sig : fo_sig) (A B : fo_ty) (g : term) : term :=
  tLetIn (nNamed "box") EImplementBox.iBox
    (app2 (gen_top sig A) (app2 gen_rev (tRel 1) e_empty)
      (tLambda (nNamed "a") (tLambda (nNamed "rest") (app2 (gen_print sig B) (tApp g (tRel 1)) e_empty)))).

(** The wrapped program, as [convert_fun_prog] expects it: [tLambda _ body] with [tRel 0] the
    reversed input. [g] closed, so no lifting. Compile [(wrap_env Σ, wrap sig A B g)]. *)
Definition wrap (sig : fo_sig) (A B : fo_ty) (g : term) : term :=
  tLambda (nNamed "input") (fo_wrapper sig A B g).

(** ** Checks *)

Definition byte_name (i : nat) : String.t :=
  let hex n := String.String (match Byte.of_nat (if n <? 10 then 48 + n else 87 + n) with
                              | Some b => b | None => "0"%byte end) String.EmptyString in
  String.append "x" (String.append (hex (i / 16)) (hex (i mod 16))).

(** The erased declarations of [Byte.byte] and [String.t]. *)
Definition byte_mib : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0;
     ind_bodies := [{| ind_name := "byte"; ind_propositional := false; ind_kelim := IntoAny;
                       ind_ctors := map (fun i => mkConstructor (byte_name i) 0) (seq 0 256);
                       ind_projs := [] |}] |}.

Definition string_mib : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0;
     ind_bodies := [{| ind_name := "t"; ind_propositional := false; ind_kelim := IntoAny;
                       ind_ctors := [mkConstructor "EmptyString" 0; mkConstructor "String" 2];
                       ind_projs := [] |}] |}.

(** [String.t] and [Byte.byte] as used by the generated code (arities only). *)
Definition string_sig : fo_sig :=
  [(FoTy string_ind [], [mk_fo_ctor "EmptyString" []; mk_fo_ctor "String" [FoTy byte_ind []; FoTy string_ind []]]);
   (FoTy byte_ind [], map (fun i => mk_fo_ctor (byte_name i) []) (seq 0 256))].

Definition string_declared (Σ : global_context) : bool := sig_declared Σ string_sig.

(** Erasure keeps only the inductives the program mentions: add [Byte.byte] and [String.t]
    when absent. [string_declared (wrap_env Σ)] rules out clashes. *)
Definition add_decl (kn : kername) (d : global_decl) (Σ : global_context) : global_context :=
  match EGlobalEnv.lookup_env Σ kn with Some _ => Σ | None => (kn, d) :: Σ end.

Definition wrap_env (Σ : global_context) : global_context :=
  add_decl (inductive_mind string_ind) (InductiveDecl string_mib)
    (add_decl (inductive_mind byte_ind) (InductiveDecl byte_mib) Σ).

Lemma lookup_env_add_decl Σ kn d kn' d' :
  EGlobalEnv.lookup_env Σ kn' = Some d' -> EGlobalEnv.lookup_env (add_decl kn d Σ) kn' = Some d'.
Proof.
  move=> hl. rewrite /add_decl. case h: (EGlobalEnv.lookup_env Σ kn) => [?|] //.
  cbn [EGlobalEnv.lookup_env fst snd]. case: (eqb_specT kn' kn) => [e|_] //. by move: h; rewrite -e hl.
Qed.

Lemma lookup_env_wrap_env Σ kn d :
  EGlobalEnv.lookup_env Σ kn = Some d -> EGlobalEnv.lookup_env (wrap_env Σ) kn = Some d.
Proof. move=> h. by do 2 apply: lookup_env_add_decl. Qed.

Lemma entry_declared_extends Σ Σ' e :
  (forall kn d, EGlobalEnv.lookup_env Σ kn = Some d -> EGlobalEnv.lookup_env Σ' kn = Some d) ->
  entry_declared Σ e -> entry_declared Σ' e.
Proof.
  move=> hext. rewrite /entry_declared /EGlobalEnv.is_coind /EGlobalEnv.lookup_inductive_kind
    /EGlobalEnv.lookup_inductive /EGlobalEnv.lookup_minductive.
  case h: (EGlobalEnv.lookup_env Σ (inductive_mind (key_ind e.1))) => [d|] //. by rewrite (hext _ _ h).
Qed.

Lemma sig_declared_wrap_env Σ sig : sig_declared Σ sig -> sig_declared (wrap_env Σ) sig.
Proof.
  move=> /forallb_forall h. apply/forallb_forall => e /h.
  apply: entry_declared_extends. exact: lookup_env_wrap_env.
Qed.

(** Run by the pipeline before generating. *)
Definition fo_gen_checks (Σ : global_context) (sig : fo_sig) (A B : fo_ty) : bool :=
  sig_declared Σ sig && sig_closed_gen sig && ~~ isSome (sig_lookup sig FoErased) && names_ok sig &&
  isSome (sig_lookup sig A) && isSome (sig_lookup sig B) && string_declared (wrap_env Σ).

Definition fo_wrapper_wf (Σ : global_context) (sig : fo_sig) (A B : fo_ty) (g : term) : bool :=
  @wellformed (certirocq_flags env_flags) (wrap_env Σ) 0 (wrap sig A B g).

(** ** Wellformedness *)

(** ** Wellformedness *)

Lemma fresh_global_lookup kn Σ : EGlobalEnv.lookup_env Σ kn = None -> EGlobalEnv.fresh_global kn Σ.
Proof.
  elim: Σ => [|[kn' d] Σ IH] //= h; first by constructor.
  move: h. case: (eqb_specT kn kn') => // hne h. constructor; [by move=> /= e; apply: hne|exact: IH].
Qed.

Lemma wf_glob_add_decl {efl : EEnvFlags} kn mib Σ :
  wf_minductive mib -> wf_glob Σ -> wf_glob (add_decl kn (InductiveDecl mib) Σ).
Proof.
  move=> hm hw. rewrite /add_decl. case h: EGlobalEnv.lookup_env => [?|] //.
  constructor => //. exact: fresh_global_lookup.
Qed.

Lemma wf_glob_wrap_env Σ :
  @wf_glob (certirocq_flags env_flags) Σ -> @wf_glob (certirocq_flags env_flags) (wrap_env Σ).
Proof. move=> h. rewrite /wrap_env. by do 2 (apply: wf_glob_add_decl; first by vm_compute). Qed.

Lemma extends_wrap_env Σ : EGlobalEnv.extends Σ (wrap_env Σ).
Proof. move=> kn d. exact: lookup_env_wrap_env. Qed.

Section Wf.
Context (Σ : global_context).
Notation wfe := (@wellformed (certirocq_flags env_flags) Σ).

Lemma wf_lam k na b : wfe k (tLambda na b) = wfe (S k) b. Proof. cbn [wellformed]; reflexivity. Qed.
(* [eq_refl] at the [true && _] form keeps kernel conversion cheap. *)
Lemma wf_app k u v : wfe k (tApp u v) = wfe k u && wfe k v.
Proof. exact: (@eq_refl _ (true && wfe k u && wfe k v)). Qed.
Lemma wf_letin k na b t : wfe k (tLetIn na b t) = wfe k b && wfe (S k) t.
Proof. exact: (@eq_refl _ (true && wfe k b && wfe (S k) t)). Qed.
Lemma wf_case_eq k ind n c brs :
  wfe k (tCase (ind, n) c brs) =
    wf_brs Σ ind #|brs| && wfe k c && forallb (fun br => wfe (#|br.1| + k) br.2) brs.
Proof.
  exact: (@eq_refl _ (true && (wf_brs Σ ind #|brs| && wfe k c &&
                                forallb (fun br => wfe (#|br.1| + k) br.2) brs))).
Qed.
Lemma wf_fix_eq k mfix idx :
  wfe k (tFix mfix idx) =
    forallb (fun d => isLambda d.(dbody) || false) mfix &&
    ((idx <? #|mfix|) && forallb (test_def (wfe (#|mfix| + k))) mfix).
Proof.
  exact: (@eq_refl _ (true && forallb (fun d => isLambda d.(dbody) || false) mfix &&
                      ((idx <? #|mfix|) && forallb (test_def (wfe (#|mfix| + k))) mfix))).
Qed.

Lemma wf_rel k i : i < k -> wfe k (tRel i).
Proof. move=> h. by apply/Nat.ltb_lt. Qed.

Lemma wf_var d l : l < d -> wfe d (var d l).
Proof. move=> h. rewrite /var /=. apply/Nat.ltb_lt. lia. Qed.

Lemma wf_app2 k f a b : wfe k f -> wfe k a -> wfe k b -> wfe k (app2 f a b).
Proof. move=> hf ha hb. by rewrite /app2 !wf_app hf ha hb. Qed.

Lemma wf_construct k ind c args mdecl idecl cdecl :
  EGlobalEnv.lookup_constructor Σ ind c = Some (mdecl, idecl, cdecl) ->
  EAst.ind_npars mdecl = 0 -> EAst.cstr_nargs cdecl = #|args| -> forallb (wfe k) args ->
  wfe k (tConstruct ind c args).
Proof.
  move=> hl hp hn ha. change (wfe k (tConstruct ind c args)) with
    (isSome (EGlobalEnv.lookup_constructor Σ ind c) &&
     (match EGlobalEnv.lookup_constructor_pars_args Σ ind c with
      | Some (p, a) => (p + a) == #|args| | None => true end && forallb (wfe k) args)).
  rewrite /EGlobalEnv.lookup_constructor_pars_args hl. cbv [bind ret Monad_option]. simpl. rewrite hp hn ha andbT. by apply/eqb_specT.
Qed.

Lemma wf_case k ind n c brs mdecl idecl :
  EGlobalEnv.lookup_inductive Σ ind = Some (mdecl, idecl) -> #|EAst.ind_ctors idecl| = #|brs| ->
  wfe k c -> forallb (fun br => wfe (#|br.1| + k) br.2) brs -> wfe k (tCase (ind, n) c brs).
Proof.
  move=> hl hn hc hb. rewrite wf_case_eq /wf_brs hl hn hc hb !andbT. by apply/eqb_specT.
Qed.

Lemma wf_mk_fix k na bodies j :
  j < #|bodies| -> Forall (fun b => isLambda b) bodies -> Forall (wfe (#|bodies| + k)) bodies ->
  wfe k (mk_fix na bodies j).
Proof.
  move=> hj hl hw. rewrite /mk_fix wf_fix_eq length_map. apply/andP; split; [|apply/andP; split].
  - rewrite forallb_map. apply/forallb_forall => b hb. by move/Forall_forall: hl => /(_ b hb) /= ->.
  - by apply/Nat.ltb_lt.
  - rewrite forallb_map. apply/forallb_forall => b hb. by move/Forall_forall: hw => /(_ b hb).
Qed.

Definition ctor_ok ind c (fc : fo_ctor) := exists (mdecl : EAst.mutual_inductive_body) idecl cdecl,
  EGlobalEnv.lookup_constructor Σ ind c = Some (mdecl, idecl, cdecl) /\
  EAst.ind_npars mdecl = 0 /\ EAst.cstr_nargs cdecl = #|fc_args fc|.

Lemma entry_ctor ind cs c fc :
  entry_declared Σ (ind, cs) -> nth_error cs c = Some fc -> ctor_ok (key_ind ind) c fc.
Proof.
  move=> he hn. have hd : sig_declared Σ [(ind, cs)] by rewrite /sig_declared /= he.
  have hc : sig_ctor [(ind, cs)] ind c = Some fc by rewrite /sig_ctor /= eqb_refl.
  case: (sig_declared_ctor _ _ _ _ _ hd hc) => [m [i [cd [h1 [h2 [_ [_ h3]]]]]]]. by exists m, i, cd.
Qed.

Lemma entry_ind ind cs :
  entry_declared Σ (ind, cs) ->
  exists mdecl idecl, EGlobalEnv.lookup_inductive Σ (key_ind ind) = Some (mdecl, idecl) /\ #|EAst.ind_ctors idecl| = #|cs|.
Proof.
  move=> he. have hd : sig_declared Σ [(ind, cs)] by rewrite /sig_declared /= he.
  have hl : sig_lookup [(ind, cs)] ind = Some cs by rewrite /= eqb_refl.
  case: (sig_declared_lookup _ _ _ _ hd hl) => [m [i [h1 [_ [_ [h2 _]]]]]].
  exists m, i. split => //. by rewrite -(length_map cstr_name) h2 length_map.
Qed.

Lemma entry_In sig e : sig_declared Σ sig -> In e sig -> entry_declared Σ e.
Proof. move=> /forallb_forall h. exact: h. Qed.

Lemma sig_pos_lt sig A j : sig_pos sig A = Some j -> j < #|sig|.
Proof. move=> /sig_pos_spec [cs [h _]]. apply/nth_error_Some. by rewrite h. Qed.

Lemma forallb_var d args : Forall (fun a => a < d) args -> forallb (wfe d) (map (var d) args).
Proof. elim=> // a l ha _ IH. cbn [map forallb]. by rewrite IH (wf_var _ _ ha). Qed.

Section Strings.
Hypothesis hS : string_declared Σ.

Lemma string_entry : entry_declared Σ (FoTy string_ind [], [mk_fo_ctor "EmptyString" []; mk_fo_ctor "String" [FoTy byte_ind []; FoTy string_ind []]]).
Proof. apply: (entry_In string_sig) => //. by left. Qed.

Lemma byte_entry : entry_declared Σ (FoTy byte_ind [], map (fun i => mk_fo_ctor (byte_name i) []) (seq 0 256)).
Proof. apply: (entry_In string_sig) => //. by right; left. Qed.

Lemma wf_empty k : wfe k e_empty.
Proof.
  case: (entry_ctor _ _ 0 _ string_entry eq_refl) => [m [i [cd [h1 [h2 h3]]]]].
  rewrite /e_empty. apply: (wf_construct k _ _ _ _ _ _ h1 h2) => //; by rewrite h3.
Qed.

Lemma wf_cons k b t : wfe k b -> wfe k t -> wfe k (e_cons b t).
Proof.
  move=> hb ht. case: (entry_ctor _ _ 1 _ string_entry eq_refl) => [m [i [cd [h1 [h2 h3]]]]].
  rewrite /e_cons. apply: (wf_construct k _ _ _ _ _ _ h1 h2); first by rewrite h3.
  by rewrite /= hb ht.
Qed.

Lemma wf_byte k i : i < 256 -> wfe k (tConstruct byte_ind i []).
Proof.
  move=> hi. have hn : nth_error (map (fun i => mk_fo_ctor (byte_name i) []) (seq 0 256)) i =
    Some (mk_fo_ctor (byte_name i) []).
  { rewrite nth_error_map nth_error_seq. by move: hi => /Nat.ltb_lt ->. }
  case: (entry_ctor _ _ _ _ byte_entry hn) => [m [id [cd [h1 [h2 h3]]]]].
  apply: (wf_construct k _ _ _ _ _ _ h1 h2) => //; by rewrite h3.
Qed.

Lemma wf_e_of_byte k b : wfe k (e_of_byte b).
Proof. apply: wf_byte. move: (Byte.to_nat_bounded b). lia. Qed.

Lemma wf_str_app k s t : wfe k t -> wfe k (str_app s t).
Proof. elim: s => [|b s IH] ht; cbn [str_app] => //. apply: wf_cons; [exact: wf_e_of_byte|exact: IH]. Qed.

Lemma wf_err k : wfe k e_err.
Proof. rewrite /e_err -str_app_empty. apply: wf_str_app. exact: wf_empty. Qed.

Lemma wf_true k : wfe k e_true.
Proof. apply: wf_cons; [exact: wf_e_of_byte|exact: wf_empty]. Qed.

Lemma wf_str_case k c b0 nms b2 :
  #|nms| = 2 -> wfe k c -> wfe k b0 -> wfe (S (S k)) b2 ->
  wfe k (tCase (string_ind, 0) c [([], b0); (nms, b2)]).
Proof.
  move=> hn hc h0 h2. case: (entry_ind _ _ string_entry) => [m [i [hl hi]]].
  apply: wf_case hl _ hc _ => //=. by rewrite hn h0 h2.
Qed.

Lemma wf_str_if k c t e : wfe k c -> wfe (S (S k)) t -> wfe k e -> wfe k (str_if c t e).
Proof. move=> hc ht he. exact: wf_str_case. Qed.

Lemma wf_gen_rev k : wfe k gen_rev.
Proof.
  rewrite /gen_rev. apply: wf_mk_fix => //; constructor => //. rewrite wf_lam wf_lam.
  apply: wf_str_case => //; first [apply: wf_rel => /=; lia | idtac].
  apply: wf_app2; [apply: wf_rel => /=; lia|apply: wf_rel => /=; lia|apply: wf_cons; apply: wf_rel => /=; lia].
Qed.

Ltac wfs := repeat first
  [ progress rewrite ?wf_lam ?wf_letin
  | apply: wf_var; lia
  | apply: wf_rel; lia
  | apply: wf_app2
  | apply: wf_cons
  | apply: wf_e_of_byte
  | apply: wf_empty
  | apply: wf_err
  | apply: wf_true
  | apply: wf_str_if
  | apply: wf_str_case; [reflexivity|..]
  | rewrite wf_app; apply/andP; split ].

(** Printer. *)
Section Sig.
Context (sig : fo_sig) (hsig : sig_declared Σ sig).

Lemma wf_print_args d As l acc fin :
  #|sig| <= d -> l + #|As| <= d -> wfe d acc ->
  (forall d' t, d <= d' -> wfe d' t -> wfe d' (fin d' t)) ->
  wfe d (print_args_gen sig d As l acc fin).
Proof.
  elim: As l fin => [|A As IH] l fin h1 h2 ha hf; cbn [print_args_gen]; first exact: hf.
  cbn [length] in h2.
  case: fo_vis; last by apply: IH => //; lia.
  apply: IH => //; first lia. move=> d' t hd ht. rewrite /print_call.
  have hk : wfe d' (tLambda (nNamed "s") (fin (S d') (e_cons (e_of_byte " ") (var (S d') d')))).
  { rewrite wf_lam. apply: hf; first lia. apply: wf_cons; first exact: wf_e_of_byte. apply: wf_var; lia. }
  case h: sig_pos => [j|]; rewrite wf_app; apply/andP; split => //.
  move: (sig_pos_lt _ _ _ h) => hj. apply: wf_app2 => //; apply: wf_var; lia.
Qed.

Lemma wf_print_ctor d acc kl fc l0 :
  #|sig| <= d -> l0 + #|fc_args fc| <= d -> kl < d -> wfe d acc -> wfe d (print_ctor sig d acc kl fc l0).
Proof.
  rewrite /print_ctor => h1 h2 hk ha. case: filter => [|_ _].
  - rewrite wf_app; apply/andP; split; [apply: wf_var; lia|exact: wf_str_app].
  - apply: wf_print_args => //; first by apply: wf_cons => //; exact: wf_e_of_byte.
    move=> d' t hd ht. rewrite wf_app; apply/andP; split; first by apply: wf_var; lia.
    apply: wf_cons; first exact: wf_e_of_byte. exact: wf_str_app.
Qed.

Lemma wf_print_body ind cs : In (ind, cs) sig -> wfe #|sig| (print_body sig #|sig| ind cs).
Proof.
  move=> hin. move: (entry_In _ _ hsig hin) => he. clear hin. rewrite /print_body. rewrite !wf_lam.
  case: ifP => hu.
  - case: cs hu he => [|fc [|]] //= /Nat.eqb_eq hu he. apply: wf_print_ctor; lia || wfs.
  - case: (entry_ind _ _ he) => [m [i [hl hi]]]. apply: wf_case hl _ _ _.
    + by rewrite length_map.
    + wfs.
    + rewrite forallb_map. apply/forallb_forall => fc _ /=. rewrite repeat_length.
      rewrite (Nat.add_comm #|fc_args fc|). apply: wf_print_ctor; [lia|lia|lia|wfs].
Qed.

Lemma wf_gen_print k ind : wfe k (gen_print sig ind).
Proof.
  rewrite /gen_print. case h: sig_pos => [j|]; last by wfs.
  rewrite !wf_lam wf_app; apply/andP; split; last by wfs.
  apply: wf_app2; [|apply: wf_rel => /=; lia|apply: wf_rel => /=; lia].
  apply: wf_mk_fix; rewrite ?length_map.
  - exact: sig_pos_lt h.
  - apply/Forall_map/Forall_forall => -[??] _. done.
  - apply/Forall_map/Forall_forall => -[ind' cs] hin /=.
    apply: wellformed_up; [exact: wf_print_body|lia].
Qed.

(** Parser: all helper levels [< #|sig| + 5 <= d]. *)
Lemma Forall_lt_mono d d' l : d <= d' -> Forall (fun a => a < d) l -> Forall (fun a => a < d') l.
Proof. move=> h. elim=> // a l' ha _ IH. constructor => //. lia. Qed.

Lemma wf_false k : wfe k e_false.
Proof. exact: wf_empty. Qed.

Lemma wf_var1 d l : l < d -> wfe (S d) (var d l).
Proof. move=> h. rewrite /var /=. apply/Nat.ltb_lt. lia. Qed.

(** The parser runs under one outer variable (the box value): levels are shifted by one. *)
Lemma wf_match_lit lit d ls fail succ :
  #|sig| + 5 <= d -> ls < d ->
  (forall d', d <= d' -> wfe (S d') (fail d')) ->
  (forall d' l', d <= d' -> l' < d' -> wfe (S d') (succ d' l')) ->
  wfe (S d) (match_lit #|sig| lit d ls fail succ).
Proof.
  elim: lit d ls => [|b lit IH] d ls h1 h2 hf hs; cbn [match_lit]; first by apply: hs.
  apply: wf_str_case; [done|apply: wf_var1; lia|apply: hf; lia|].
  apply: wf_str_if.
  - apply: wf_app2; [apply: wf_var1; lia|apply: wf_var1; lia|exact: wf_e_of_byte].
  - apply: IH; try lia.
    + move=> d' hd; apply: hf; lia.
    + move=> d' l' hd hl; apply: hs; lia.
  - apply: hf; lia.
Qed.

Lemma wf_delim d ls fail succ :
  #|sig| + 5 <= d -> ls < d -> (forall d', d <= d' -> wfe (S d') (fail d')) ->
  (forall d', d <= d' -> wfe (S d') (succ d')) -> wfe (S d) (delim #|sig| d ls fail succ).
Proof.
  move=> h1 h2 hf hs. rewrite /delim.
  apply: wf_str_case; [done|apply: wf_var1; lia|apply: hs; lia|].
  apply: wf_str_if; [|apply: hs; lia|apply: hf; lia].
  rewrite wf_app; apply/andP; split; apply: wf_var1; lia.
Qed.

Lemma wf_parse_args close As d l args fail fin :
  #|sig| + 5 <= d -> l < d -> Forall (fun a => a < d) args ->
  (forall d', d <= d' -> wfe (S d') (fail d')) ->
  (forall d' l' args', d <= d' -> l' < d' -> Forall (fun a => a < d') args' ->
     #|args'| = #|args| + #|As| -> wfe (S d') (fin d' l' args')) ->
  wfe (S d) (parse_args_gen sig close As d l args fail fin).
Proof.
  elim: As d l args => [|A As IH] d l args h1 h2 ha hf hfin; cbn [parse_args_gen].
  - case: close.
    + apply: wf_match_lit => // d' l' hd hl. apply: hfin => //; last by cbn [length]; lia.
      apply: Forall_lt_mono ha. lia.
    + apply: hfin => //; cbn [length]; lia.
  - case: (fo_vis A).
    + apply: wf_match_lit => // d1 l1 hd hl. case h: sig_pos => [j|]; last exact: wf_err.
      move: (sig_pos_lt _ _ _ h) => hj.
      apply: wf_app2; [apply: wf_var1; lia|apply: wf_var1; lia|]. rewrite !wf_lam.
      apply: IH; try lia.
      * apply Stdlib.Lists.List.Forall_app; split; last by constructor; [lia|].
        apply: Forall_lt_mono ha. lia.
      * move=> d' hd'; apply: hf; lia.
      * move=> d' l' args' hd' hl' ha' hn. apply: hfin => //; first lia.
        rewrite hn length_app /=; lia.
    + rewrite wf_letin. apply/andP; split; first by apply: wf_rel; lia.
      apply: IH; try lia.
      * apply Stdlib.Lists.List.Forall_app; split; last by constructor; [lia|].
        apply: Forall_lt_mono ha. lia.
      * move=> d' hd'; apply: hf; lia.
      * move=> d' l' args' hd' hl' ha' hn. apply: hfin => //; first lia.
        rewrite hn length_app /=; lia.
Qed.

Lemma wf_parse_ctor ind cs unboxed d ls lk lf c fc :
  entry_declared Σ (ind, cs) -> nth_error cs c = Some fc ->
  #|sig| + 5 <= d -> ls < d -> lk < d -> lf < d ->
  wfe (S d) (parse_ctor sig ind unboxed d ls lk lf c fc).
Proof.
  move=> he hn h1 h2 h3 h4. case: (entry_ctor _ _ _ _ he hn) => [m [i [cd [hlc [hp hna]]]]].
  have hfail : forall d', d <= d' -> wfe (S d') (tApp (var d' lf) (var d' ls)).
  { move=> d' hd. rewrite wf_app; apply/andP; split; apply: wf_var1; lia. }
  have hfin : forall d' l' args, d <= d' -> l' < d' -> Forall (fun a => a < d') args ->
    #|args| = #|fc_args fc| -> wfe (S d') (parse_fin ind unboxed lk c d' l' args).
  { move=> d' l' args hd hl' ha hlen. rewrite /parse_fin.
    apply: wf_app2; [apply: wf_var1; lia| |apply: wf_var1; lia].
    case: unboxed.
    - case: args ha {hlen} => [|a [|? ?]] ha; try exact: wf_err. apply: wf_var1. by inversion ha.
    - apply: (wf_construct _ _ _ _ _ _ _ hlc hp); first by rewrite length_map hna hlen.
      apply/forallb_forall => x /in_map_iff [a [<- hin]]. apply: wf_var1. exact: (proj1 (Forall_forall _ _) ha _ hin). }
  rewrite /parse_ctor. case: (filter fo_vis (fc_args fc)) => [|A As].
  - apply: wf_match_lit => // d' l' hd hl. apply: wf_delim => //; try lia.
    + move=> d'' hd'; apply: hfail; lia.
    + move=> d'' hd'. apply: wf_parse_args => //; try lia.
      * move=> d3 hd3; apply: hfail; lia.
      * move=> d3 l3 args hd3 hl3 ha hlen. apply: hfin => //; lia.
  - apply: wf_match_lit => // d' l' hd hl. apply: wf_parse_args => //; try lia.
    + move=> d'' hd'; apply: hfail; lia.
    + move=> d'' l'' args hd' hl' ha hlen. apply: hfin => //; lia.
Qed.

Lemma wf_parse_attempts ind cs0 unboxed cs d ls lk c :
  entry_declared Σ (ind, cs0) ->
  (forall i fc, nth_error cs i = Some fc -> nth_error cs0 (c + i) = Some fc) ->
  #|sig| + 5 <= d -> ls < d -> lk < d ->
  wfe (S d) (parse_attempts sig ind unboxed d ls lk c cs).
Proof.
  move=> he. elim: cs d ls c => [|fc cs IH] d ls c hn h1 h2 h3; cbn [parse_attempts].
  - exact: wf_err.
  - rewrite wf_letin wf_lam. apply/andP; split.
    + apply: IH; try lia. move=> i fc' h. rewrite -(hn (S i)) //. f_equal; lia.
    + apply: wf_parse_ctor; try eassumption; try lia. rewrite -(hn 0) //. f_equal; lia.
Qed.

Lemma wf_parse_body nf ind cs : In (ind, cs) sig -> #|sig| + 5 <= nf -> wfe (S nf) (parse_body sig nf ind cs).
Proof.
  move=> hin h. rewrite /parse_body !wf_lam. apply: wf_parse_attempts; try lia.
  - exact: entry_In hin.
  - by [].
Qed.

Lemma wf_nib k f t : (forall i, i < 256 -> f i < 256) -> wfe k t -> wfe k (nib f t).
Proof.
  move=> hf ht. rewrite /nib.
  case: (entry_ind _ _ byte_entry) => [m [i [hl hi]]].
  apply: (wf_case _ _ _ _ _ _ _ hl); first by rewrite hi !length_map.
  - exact: ht.
  - rewrite forallb_map. apply/forallb_forall => i' /in_seq hi'; cbn [fst snd length Nat.add].
    apply: wf_byte. apply: hf. lia.
Qed.

Lemma nib_hi_lt i : i < 256 -> nib_hi i < 16.
Proof. move=> h. rewrite /nib_hi. apply: Nat.Div0.div_lt_upper_bound; lia. Qed.

Lemma nib_lo_lt i : nib_lo i < 16.
Proof. rewrite /nib_lo. apply: Nat.mod_upper_bound. lia. Qed.

Lemma wf_beq nf : #|sig| + 5 <= nf -> wfe nf (beq_body #|sig| nf).
Proof.
  move=> h. rewrite /beq_body.
  have hl : forall k t, wfe k t -> wfe k (nib nib_lo t).
  { move=> k t. apply: wf_nib => i _. move: (nib_lo_lt i). lia. }
  wfs; apply: hl; wfs.
Qed.

Lemma wf_hi nf : #|sig| + 5 <= nf -> wfe nf (hi_body #|sig| nf).
Proof.
  move=> h. rewrite /hi_body wf_lam. apply: wf_nib; last by apply: wf_var; lia.
  move=> i hi. move: (nib_hi_lt i hi). lia.
Qed.

Lemma wf_neq nf : #|sig| + 5 <= nf -> wfe nf (neq_body #|sig| nf).
Proof.
  move=> h. rewrite /neq_body !wf_lam.
  case: (entry_ind _ _ byte_entry) => [m [i [hl hi]]].
  apply: (wf_case _ _ _ _ _ _ _ hl); first by rewrite hi !length_map.
  - apply: wf_var; lia.
  - rewrite forallb_map. apply/forallb_forall => i' /in_seq hi'; cbn [fst snd length Nat.add].
    case: (Nat.ltb i' 16); last by rewrite /e_false; exact: wf_empty.
    apply: (wf_case _ _ _ _ _ _ _ hl); first by rewrite hi !length_map.
    + apply: wf_var; lia.
    + rewrite forallb_map. apply/forallb_forall => j' /in_seq hj'; cbn [fst snd length Nat.add].
      case: (Nat.eqb i' j'); [exact: wf_true|rewrite /e_false; exact: wf_empty].
Qed.

Lemma wf_spec nf : #|sig| + 5 <= nf -> wfe nf (spec_body #|sig| nf).
Proof. move=> h. rewrite /spec_body /special_bytes /e_false. cbn [fold_right]. wfs. Qed.

Lemma wf_top A : wfe (fix_size sig) (top_body sig A).
Proof.
  rewrite /top_body. cbv zeta. have h : #|sig| + 5 <= fix_size sig by rewrite /fix_size.
  case e: sig_pos => [j|]; last by wfs. move: (sig_pos_lt _ _ _ e) => hj. wfs.
Qed.

Lemma wf_parse_fix k A j : 0 < k -> j < fix_size sig -> wfe k (parse_fix sig A j).
Proof.
  move=> hk hj. rewrite /parse_fix. cbv zeta.
  have hl : #|map (fun e => parse_body sig (fix_size sig) e.1 e.2) sig ++
              [beq_body #|sig| (fix_size sig); hi_body #|sig| (fix_size sig);
               neq_body #|sig| (fix_size sig); spec_body #|sig| (fix_size sig); top_body sig A]|
            = fix_size sig by rewrite length_app length_map.
  have h : #|sig| + 5 <= fix_size sig by rewrite /fix_size.
  apply: wf_mk_fix; rewrite ?hl //.
  - apply Stdlib.Lists.List.Forall_app; split; last by repeat constructor.
    apply/Forall_map/Forall_forall => -[??] _. done.
  - apply Stdlib.Lists.List.Forall_app; split.
    + apply/Forall_map/Forall_forall => -[ind cs] hin.
      apply: wellformed_up; [exact: wf_parse_body|lia].
    + repeat constructor; (apply: wellformed_up; [|by instantiate (1 := fix_size sig); lia]);
        [exact: wf_beq|exact: wf_hi|exact: wf_neq|exact: wf_spec|exact: wf_top].
Qed.

Lemma wf_gen_parse k ind : 0 < k -> wfe k (gen_parse sig ind).
Proof.
  move=> hk. rewrite /gen_parse. case h: sig_pos => [j|]; last by wfs.
  apply: wf_parse_fix => //. move: (sig_pos_lt _ _ _ h). rewrite /fix_size. lia.
Qed.

Lemma wf_gen_top k A : 0 < k -> wfe k (gen_top sig A).
Proof. move=> hk. apply: wf_parse_fix => //. rewrite /fix_size. lia. Qed.

Lemma wf_iBox k : wfe k EImplementBox.iBox.
Proof. by rewrite wf_fix_eq /= /test_def /=. Qed.

Lemma wf_wrap A B g : wfe 0 g -> wfe 0 (wrap sig A B g).
Proof.
  move=> hg. rewrite /wrap wf_lam /fo_wrapper wf_letin. apply/andP; split; first exact: wf_iBox.
  apply: wf_app2; [apply: wf_gen_top; lia|apply: wf_app2; [exact: wf_gen_rev|apply: wf_rel; lia|exact: wf_empty]|].
  rewrite !wf_lam. apply: wf_app2; [exact: wf_gen_print| |exact: wf_empty].
  rewrite wf_app; apply/andP; split; [apply: (wellformed_up hg); lia|apply: wf_rel; lia].
Qed.
End Sig.
End Strings.
End Wf.

(** The wrapped program is wellformed in [wrap_env Σ] (checked by [fo_gen_checks]). *)
Theorem wrap_wellformed Σ sig A B g :
  @wf_glob (certirocq_flags env_flags) Σ -> sig_declared Σ sig -> string_declared (wrap_env Σ) ->
  @wellformed (certirocq_flags env_flags) Σ 0 g ->
  @wf_glob (certirocq_flags env_flags) (wrap_env Σ) /\
  @wellformed (certirocq_flags env_flags) (wrap_env Σ) 0 (wrap sig A B g).
Proof.
  move=> hΣ hsig hS hg. have hΣ' := wf_glob_wrap_env _ hΣ. split => //.
  apply: wf_wrap => //; first exact: sig_declared_wrap_env.
  apply: (extends_wellformed hΣ'); [exact: extends_wrap_env|exact: hg].
Qed.

(** ** Sanity tests: a small call-by-value interpreter, independent of [fuel_sem] *)

Module FoGenTest.

Inductive tval :=
| TCon (ind : inductive) (c : nat) (args : list tval)
| TClos (env : list tval) (body : term)
| TFix (env : list tval) (mfix : mfixpoint term) (idx : nat).

Definition rec_env (ρ : list tval) (mfix : mfixpoint term) : list tval :=
  List.rev (mapi (fun i _ => TFix ρ mfix i) mfix) ++ ρ.

Fixpoint ev (fuel : nat) (ρ : list tval) (t : term) {struct fuel} : option tval :=
  match fuel with
  | 0 => None
  | S f =>
    match t with
    | tRel i => nth_error ρ i
    | tLambda _ b => Some (TClos ρ b)
    | tFix mfix idx => Some (TFix ρ mfix idx)
    | tLetIn _ b t => match ev f ρ b with Some v => ev f (v :: ρ) t | None => None end
    | tApp u a =>
      match ev f ρ u, ev f ρ a with
      | Some (TClos ρ' b), Some va => ev f (va :: ρ') b
      | Some (TFix ρ' mfix idx), Some va =>
        match nth_error mfix idx with
        | Some d => match dbody d with tLambda _ b => ev f (va :: rec_env ρ' mfix) b | _ => None end
        | None => None
        end
      | _, _ => None
      end
    | tConstruct ind c args =>
      let fix evs l := match l with
        | [] => Some []
        | a :: l => match ev f ρ a, evs l with Some v, Some vs => Some (v :: vs) | _, _ => None end
        end in
      option_map (TCon ind c) (evs args)
    | tCase (ind, _) d brs =>
      match ev f ρ d with
      | Some (TCon ind' c vs) =>
        match nth_error brs c with
        | Some (nms, b) => if eqb ind ind' && (#|nms| =? #|vs|) then ev f (List.rev vs ++ ρ) b else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
  end.

Fixpoint tval_of_tree (t : term) : tval :=
  match t with
  | tConstruct ind c args => TCon ind c (map tval_of_tree args)
  | _ => TCon string_ind 0 []
  end.

Fixpoint string_of_tval (v : tval) : option String.t :=
  match v with
  | TCon _ 0 [] => Some String.EmptyString
  | TCon _ 1 [TCon _ b []; v] =>
    match Byte.of_nat b, string_of_tval v with Some b, Some s => Some (String.String b s) | _, _ => None end
  | _ => None
  end.

Definition fuel := Nat.pow 10 5.

Definition run_print (sig : fo_sig) (B : fo_ty) (v : term) : option String.t :=
  match ev fuel [] (app2 (gen_print sig B) v e_empty) with Some r => string_of_tval r | None => None end.

(** The harness hands the reversed input. *)
Definition run_wrapper (sig : fo_sig) (A B : fo_ty) (g : term) (s : String.t) : option String.t :=
  match ev fuel [] (tApp (wrap sig A B g) (e_of_string (String.rev String.EmptyString s))) with
  | Some r => string_of_tval r
  | None => None
  end.

Definition kn_test (s : String.t) : kername := (MPfile ["fo_gen_test"], s).
Definition bool_i := mkInd (MPfile ["Datatypes"; "Init"; "Corelib"], "bool") 0.
Definition tree_i := mkInd (kn_test "tree") 0.   (* Leaf | Node tree bool tree *)
Definition box_i := mkInd (kn_test "box") 0.     (* Box tree: unboxed *)
Definition ev_i := mkInd (kn_test "evod") 0.     (* mutual: E0 | ES od *)
Definition od_i := mkInd (kn_test "evod") 1.     (* OS ev: unboxed *)
Definition pr_i := mkInd (kn_test "pr") 0.       (* Pr box od *)

Definition K (i : inductive) : fo_ty := FoTy i [].

Definition sig : fo_sig :=
  [((K pr_i), [mk_fo_ctor "Pr" [(K box_i); (K od_i)]]);
   ((K bool_i), [mk_fo_ctor "true" []; mk_fo_ctor "false" []]);
   ((K tree_i), [mk_fo_ctor "Leaf" []; mk_fo_ctor "Node" [(K tree_i); (K bool_i); (K tree_i)]]);
   ((K box_i), [mk_fo_ctor "Box" [(K tree_i)]]);
   ((K ev_i), [mk_fo_ctor "E0" []; mk_fo_ctor "ES" [(K od_i)]]);
   ((K od_i), [mk_fo_ctor "OS" [(K ev_i)]])].

Definition oib (na : String.t) (cs : list (String.t * nat)) : one_inductive_body :=
  {| ind_name := na; ind_propositional := false; ind_kelim := IntoAny;
     ind_ctors := map (fun c => mkConstructor c.1 c.2) cs; ind_projs := [] |}.
Definition mib (l : list one_inductive_body) : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_bodies := l |}.

Definition Σ : global_context :=
  [(kn_test "pr", InductiveDecl (mib [oib "pr" [("Pr", 2)]]));
   (inductive_mind bool_i, InductiveDecl (mib [oib "bool" [("true", 0); ("false", 0)]]));
   (kn_test "tree", InductiveDecl (mib [oib "tree" [("Leaf", 0); ("Node", 3)]]));
   (kn_test "box", InductiveDecl (mib [oib "box" [("Box", 1)]]));
   (kn_test "evod", InductiveDecl (mib [oib "ev" [("E0", 0); ("ES", 1)]; oib "od" [("OS", 1)]]))].

(** As erasure produces it: no [String.t] / [Byte.byte]; [wrap_env] adds them. *)
Example wrap_env_adds :
  (#|wrap_env Σ|, string_declared Σ, string_declared (wrap_env Σ), #|wrap_env (wrap_env Σ)|) = (7, false, true, 7).
Proof. vm_compute. reflexivity. Qed.

Definition tt := tConstruct bool_i 0 [].
Definition ff := tConstruct bool_i 1 [].
Definition leaf := tConstruct tree_i 0 [].
Definition node l b r := tConstruct tree_i 1 [l; b; r].
Definition t1 := node (node leaf tt leaf) ff leaf.
Definition e2 := tConstruct ev_i 1 [tConstruct od_i 0 [tConstruct ev_i 1 [tConstruct od_i 0 [tConstruct ev_i 0 []]]]].
Definition p1 := tConstruct pr_i 0 [tConstruct box_i 0 [t1]; tConstruct od_i 0 [e2]].

(** Pre-unboxing trees and their printed forms. *)
Definition expect (t : term) := print (fo_of_value Σ t).

Definition idf : term := tLambda (nNamed "x") (tRel 0).
Definition negb_f : term := tLambda (nNamed "x") (tCase (bool_i, 0) (tRel 0) [([], ff); ([], tt)]).
(** Shape of erased programs: [tApp (tConst kn) BOX], here with the constant inlined. *)
Definition box_f : term := tFix [{| dname := nAnon; dbody := tLambda nAnon (tRel 1); rarg := 0 |}] 0.
Definition idf_box : term := tApp (tLambda nAnon (tLambda (nNamed "x") (tRel 0))) box_f.

Example checks_ok : fo_gen_checks Σ sig (K pr_i) (K pr_i) && fo_wrapper_wf Σ sig (K pr_i) (K pr_i) idf
  && fo_wrapper_wf Σ sig (K bool_i) (K bool_i) negb_f && fo_wrapper_wf Σ sig (K tree_i) (K box_i) idf
  && fo_wrapper_wf Σ sig (K tree_i) (K tree_i) idf_box = true.
Proof. vm_compute. reflexivity. Qed.

Example expect_p1 : expect p1 = "(Pr (Box (Node (Node Leaf true Leaf) false Leaf)) (OS (ES (OS (ES (OS E0))))))".
Proof. vm_compute. reflexivity. Qed.

Example print_ok :
  [run_print sig (K pr_i) (ErasureFirstorder.unbox_fo Σ p1); run_print sig (K tree_i) t1;
   run_print sig (K ev_i) (ErasureFirstorder.unbox_fo Σ e2); run_print sig (K bool_i) ff] =
  [Some (expect p1); Some (expect t1); Some (expect e2); Some (expect ff)].
Proof. vm_compute. reflexivity. Qed.

Example wrapper_ok :
  [run_wrapper sig (K pr_i) (K pr_i) idf (expect p1);
   run_wrapper sig (K pr_i) (K pr_i) idf (String.append (expect p1) "
");
   run_wrapper sig (K tree_i) (K tree_i) idf (expect t1);
   run_wrapper sig (K tree_i) (K tree_i) idf_box (expect t1);
   run_wrapper sig (K tree_i) (K box_i) idf (expect t1);
   run_wrapper sig (K bool_i) (K bool_i) negb_f "true";
   run_wrapper sig (K bool_i) (K bool_i) negb_f "false";
   run_wrapper sig (K bool_i) (K bool_i) negb_f "tru";
   run_wrapper sig (K bool_i) (K bool_i) negb_f "truex";
   run_wrapper sig (K tree_i) (K tree_i) idf "(Node Leaf true Leaf";
   run_wrapper sig (K pr_i) (K pr_i) idf (String.append (expect p1) " ")] =
  [Some (expect p1); Some (expect p1); Some (expect t1); Some (expect t1);
   Some (String.append "(Box " (String.append (expect t1) ")"));
   Some "false"; Some "true"; Some err_msg; Some err_msg; Some err_msg; Some err_msg].
Proof. vm_compute. reflexivity. Qed.

(** Size of the generated wrapper (term nodes). *)
Eval vm_compute in EInduction.size (fo_wrapper sig (K pr_i) (K pr_i) idf).
Eval vm_compute in EInduction.size (fo_wrapper (sig_restrict sig [K bool_i]) (K bool_i) (K bool_i) negb_f).

End FoGenTest.
