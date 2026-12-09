(* Unknown calls with two arguments in direct style, without the closure in between.
   A function that only builds a closure gets a second entry, kept in its closures. *)

From Stdlib Require Import Lists.List PArith.BinPos NArith.BinNat Arith.PeanoNat Bool.Bool.
Require Import LambdaANF.term LambdaANF.term_util LambdaANF.List_util LambdaANF.state LambdaANF.merge_dup_funs
        LambdaANF.case_inline LambdaANF.freshen LambdaANF.inline.
Require Import Common.compM.
Require Import MetaRocq.Utils.bytestring.

Import ListNotations.

Local Open Scope nat_scope.

Section ApplyN.

  (* The closure constructor, the constructor of closures with a second entry, the tag of
     functions with three parameters and the tag of the selectors *)
  Context (clo_tag c2 : ctor_tag) (t3 ts : fun_tag).

  Local Notation "x <- m ;; k" := (bind m (fun x => k))
                                    (at level 100, m at next level, right associativity).

  Definition fresh_ftag (arity : N) : St fun_tag :=
    fun c =>
      match c with
      | mkCompData x ct it f e fenv names imap log =>
        (f, mkCompData x ct it (Pos.succ f) e
                       (M.set f (arity, fromN 0%N (N.to_nat arity)) fenv) names imap log)
      end.

  (* [e] with new binders, and its free variables renamed by [s] *)
  Definition freshen (e : exp) (s : M.t var) : St exp :=
    fun c =>
      match run_compM (freshen_term e s) c tt with
      | (Ret e', (c', _)) => (e', c')
      | (Err _, (c', _)) => (e, c')
      end.

  (* Registers the two function tags, and the constructor in the type of [clo_tag].
     Without closure constructor there are no closures, and the table stays as it is. *)
  Definition register_tags : St unit :=
    fun c =>
      match c with
      | mkCompData x ct it f e fenv names imap log =>
        let e' := match M.get clo_tag e with
                  | Some info =>
                    M.set c2 {| ctor_name := BasicAst.nNamed "clo2"%bs
                              ; ctor_ind_name := BasicAst.nAnon
                              ; ctor_ind_tag := ctor_ind_tag info
                              ; ctor_arity := 3%N
                              ; ctor_ordinal := 1%N |} e
                  | None => e
                  end in
        (tt, mkCompData x ct it f e'
                        (M.set t3 (3%N, fromN 0%N 3) (M.set ts (1%N, fromN 0%N 1) fenv))
                        names imap log)
      end.

  Definition mem (x : var) (l : list var) : bool := existsb (Pos.eqb x) l.

  Fixpoint size (e : exp) {struct e} : nat :=
    match e with
    | Econstr _ _ _ k | Eproj _ _ _ _ k | Eletapp _ _ _ _ k | Eprim_val _ _ k
    | Eprim _ _ _ k => S (size k)
    | Ecase _ bs =>
      S ((fix go (bs : list (ctor_tag * exp)) : nat :=
            match bs with
            | [] => 0
            | (_, e') :: bs' => size e' + go bs'
            end) bs)
    | Efun fds k => size_fds fds + size k
    | Eapp _ _ _ | Ehalt _ => 1
    end
  with size_fds (fds : fundefs) {struct fds} : nat :=
    match fds with
    | Fcons _ _ _ e fds' => S (size e + size_fds fds')
    | Fnil => 0
    end.

  (** Functions that only build a closure *)

  (* [h] if the expression projects, builds records and returns the closure of [h] *)
  Fixpoint curry_target (b : exp) {struct b} : option var :=
    match b with
    | Eproj _ _ _ _ k => curry_target k
    | Econstr x c ys k =>
      match k with
      | Ehalt x' =>
        if Pos.eqb c clo_tag && Pos.eqb x x' then
          match ys with
          | [h; _] => Some h
          | _ => None
          end
        else None
      | _ => curry_target k
      end
    | _ => None
    end.

  (* The second entries: a map from [g] to [g2], and the definitions of the [g2].
     [g2(env, a, b)] calls [g(env, a)] and then the result with [b]. *)
  Fixpoint second_entries (all : fundefs) (fds : fundefs) {struct fds} : St (M.t var * fundefs) :=
    match fds with
    | Fnil => ret (M.empty var, Fnil)
    | Fcons g t xs body fds' =>
      r <- second_entries all fds' ;;
      let '(w, new) := r in
      match xs, curry_target body with
      | [_; _], Some h =>
        match find_def h all with
        | Some (ht, [_; _], _) =>
          g2 <- fresh_from g "_second" ;;
          env2 <- fresh "env" ;;
          a2 <- fresh "a" ;;
          b2 <- fresh "b" ;;
          y <- fresh "y" ;;
          cd <- fresh "code" ;;
          en <- fresh "env" ;;
          ret (M.set g g2 w,
               Fcons g2 t3 [env2; a2; b2]
                     (Eletapp y g t [env2; a2]
                              (Eproj cd clo_tag 0%N y
                                     (Eproj en clo_tag 1%N y (Eapp cd ht [en; b2])))) new)
        | _ => ret (w, new)
        end
      | _, _ => ret (w, new)
      end
    end.

  (** Call sites *)

  Definition eq_tag2 (p q : fun_tag * fun_tag) : bool :=
    Pos.eqb (fst p) (fst q) && Pos.eqb (snd p) (snd q).

  Fixpoint assoc {A B} (eq : A -> A -> bool) (x : A) (l : list (A * B)) : option B :=
    match l with
    | [] => None
    | (y, b) :: l' => if eq x y then Some b else assoc eq x l'
    end.

  (* The helpers for unknown calls: for each tag, the number of arguments and the name *)
  Definition helpers := list (fun_tag * (nat * var)).

  (* The tag and the number of arguments for which [g] is the helper *)
  Fixpoint tag_of (g : var) (l : helpers) : option (fun_tag * nat) :=
    match l with
    | [] => None
    | (t, (n, h)) :: l' => if Pos.eqb g h then Some (t, n) else tag_of g l'
    end.

  (* [cd = f.0; en = f.1; g(e1, args)] is a call of the closure [f] *)
  Definition is_call (cd : var) (c : ctor_tag) (n : N) (f : var)
             (en : var) (c' : ctor_tag) (n' : N) (f' : var)
             (g : var) (e1 : var) (args : list var) : bool :=
    Pos.eqb c clo_tag && Pos.eqb c' clo_tag && N.eqb n 0 && N.eqb n' 1 &&
    Pos.eqb f f' && Pos.eqb g cd && Pos.eqb e1 en &&
    negb (mem cd args) && negb (mem en args) && negb (Nat.eqb (length args) 0).

  Section Rewrite.

    Context (w : M.t var)                           (* the functions with a second entry *)
            (ap1 : helpers)
            (ap2 : list (fun_tag * fun_tag * var))  (* [apply2] for each pair of tags *)
            (sel0 sel1 : var).                      (* the selectors of the code and the environment *)

    (* [k] with its first call [apply1(y, b)] replaced by [apply2(f, a, b)], if [y] has no
       other use *)
    Definition merge (ta : fun_tag) (y f a : var) (k : exp) : option exp :=
      match k with
      | Eletapp z g t' ys k' =>
        match ys, tag_of g ap1 with
        | [y'; b], Some (tb, _) =>
          if Pos.eqb y' y && negb (Pos.eqb b y) && Nat.eqb (occ y k') 0 then
            match assoc eq_tag2 (ta, tb) ap2 with
            | Some h => Some (Eletapp z h t3 [f; a; b] k')
            | None => None
            end
          else None
        | _, _ => None
        end
      | Eapp g t' ys =>
        match ys, tag_of g ap1 with
        | [y'; b], Some (tb, _) =>
          if Pos.eqb y' y && negb (Pos.eqb b y) then
            match assoc eq_tag2 (ta, tb) ap2 with
            | Some h => Some (Eapp h t3 [f; a; b])
            | None => None
            end
          else None
        | _, _ => None
        end
      | _ => None
      end.

    Fixpoint rw (e : exp) {struct e} : exp :=
      match e with
      | Econstr x c ys k =>
        let k' := rw k in
        if Pos.eqb c clo_tag then
          match ys with
          | [g; en] =>
            match M.get g w with
            | Some g2 => Econstr x c2 [g; en; g2] k'
            | None => Econstr x c ys k'
            end
          | _ => Econstr x c ys k'
          end
        else Econstr x c ys k'
      | Ecase x bs => Ecase x (List.map (fun b => (fst b, rw (snd b))) bs)
      | Eproj cd c n f k1 =>
        (* a field of a record that may be a closure *)
        let other :=
            fun (_ : unit) =>
              if Pos.eqb c clo_tag then
                match n with
                | 0%N => Eletapp cd sel0 ts [f] (rw k1)
                | 1%N => Eletapp cd sel1 ts [f] (rw k1)
                | _ => Eproj cd c n f (rw k1)
                end
              else Eproj cd c n f (rw k1) in
        match k1 with
        | Eproj en c' n' f' (Eletapp y g t' (e1 :: args) k) =>
          match assoc Pos.eqb t' ap1 with
          | Some (m, h) =>
            if is_call cd c n f en c' n' f' g e1 args && Nat.eqb (length args) m &&
               Nat.eqb (occ cd k) 0 && Nat.eqb (occ en k) 0 then
              let k' := rw k in
              match args with
              | [a] =>
                (* [y] is only used by the second call *)
                if Nat.eqb (occ y k) 2 then
                  match merge t' y f a k' with
                  | Some e' => e'
                  | None => Eletapp y h t' [f; a] k'
                  end
                else Eletapp y h t' [f; a] k'
              | _ => Eletapp y h t' (f :: args) k'
              end
            else other tt
          | None => other tt
          end
        | Eproj en c' n' f' (Eapp g t' (e1 :: args)) =>
          match assoc Pos.eqb t' ap1 with
          | Some (m, h) =>
            if is_call cd c n f en c' n' f' g e1 args && Nat.eqb (length args) m
            then Eapp h t' (f :: args)
            else other tt
          | None => other tt
          end
        | _ => other tt
        end
      | Eletapp x f ft ys k => Eletapp x f ft ys (rw k)
      | Efun fds k => Efun (rw_fds fds) (rw k)
      | Eapp f ft ys => Eapp f ft ys
      | Eprim_val x p k => Eprim_val x p (rw k)
      | Eprim x p ys k => Eprim x p ys (rw k)
      | Ehalt x => Ehalt x
      end
    with rw_fds (fds : fundefs) {struct fds} : fundefs :=
      match fds with
      | Fcons f ft xs e fds' => Fcons f ft xs (rw e) (rw_fds fds')
      | Fnil => Fnil
      end.

  End Rewrite.

  Definition add_tag (t : fun_tag) (n : nat) (l : list (fun_tag * nat)) : list (fun_tag * nat) :=
    if existsb (fun p => Pos.eqb t (fst p)) l then l else (t, n) :: l.

  (* The tags of the unknown calls, with their number of arguments *)
  Fixpoint site_tags (e : exp) (acc : list (fun_tag * nat)) {struct e} : list (fun_tag * nat) :=
    match e with
    | Econstr _ _ _ k => site_tags k acc
    | Ecase _ bs =>
      (fix go (bs : list (ctor_tag * exp)) (acc : list (fun_tag * nat)) : list (fun_tag * nat) :=
         match bs with
         | [] => acc
         | (_, e') :: bs' => go bs' (site_tags e' acc)
         end) bs acc
    | Eproj cd c n f k1 =>
      match k1 with
      | Eproj en c' n' f' (Eletapp _ g t' (e1 :: args) k) =>
        if is_call cd c n f en c' n' f' g e1 args then site_tags k (add_tag t' (length args) acc)
        else site_tags k1 acc
      | Eproj en c' n' f' (Eapp g t' (e1 :: args)) =>
        if is_call cd c n f en c' n' f' g e1 args then add_tag t' (length args) acc else acc
      | _ => site_tags k1 acc
      end
    | Eletapp _ _ _ _ k => site_tags k acc
    | Efun fds k => site_tags k (site_tags_fds fds acc)
    | Eapp _ _ _ => acc
    | Eprim_val _ _ k => site_tags k acc
    | Eprim _ _ _ k => site_tags k acc
    | Ehalt _ => acc
    end
  with site_tags_fds (fds : fundefs) (acc : list (fun_tag * nat)) {struct fds}
       : list (fun_tag * nat) :=
    match fds with
    | Fcons _ _ _ e fds' => site_tags_fds fds' (site_tags e acc)
    | Fnil => acc
    end.

  (** The helper functions *)

  (* [code = f.0; env = f.1; code(env, args)] for a closure with tag [c] *)
  Definition callk (c : ctor_tag) (t : fun_tag) (f : var) (args : list var) : St exp :=
    cd <- fresh "code" ;;
    en <- fresh "env" ;;
    ret (Eproj cd c 0%N f (Eproj en c 1%N f (Eapp cd t (en :: args)))).

  Definition both (t : fun_tag) (f : var) (args : list var) : St exp :=
    e1 <- callk clo_tag t f args ;;
    e2 <- callk c2 t f args ;;
    ret (Ecase f [(clo_tag, e1); (c2, e2)]).

  Fixpoint fresh_list (n : nat) : St (list var) :=
    match n with
    | O => ret []
    | S n' => x <- fresh "a" ;; xs <- fresh_list n' ;; ret (x :: xs)
    end.

  Definition apply1_def (t : fun_tag) (n : nat) (h : var) : St fundefs :=
    f <- fresh "f" ;;
    args <- fresh_list n ;;
    body <- both t f args ;;
    ret (Fcons h t (f :: args) body Fnil).

  (* [h1] is the helper for the tag [tb] *)
  Definition apply2_def (ta tb : fun_tag) (h1 h : var) : St fundefs :=
    f <- fresh "f" ;;
    a <- fresh "a" ;;
    b <- fresh "b" ;;
    cd <- fresh "code" ;;
    en <- fresh "env" ;;
    y <- fresh "y" ;;
    cd2 <- fresh "code" ;;
    en2 <- fresh "env" ;;
    let slow := Eproj cd clo_tag 0%N f
                      (Eproj en clo_tag 1%N f
                             (Eletapp y cd ta [en; a] (Eapp h1 tb [y; b]))) in
    let fast := Eproj cd2 c2 2%N f (Eproj en2 c2 1%N f (Eapp cd2 t3 [en2; a; b])) in
    ret (Fcons h t3 [f; a; b] (Ecase f [(clo_tag, slow); (c2, fast)]) Fnil).

  (* The field [n] of a closure *)
  Definition sel_def (n : N) (h : var) : St fundefs :=
    f <- fresh "f" ;;
    x <- fresh "x" ;;
    x' <- fresh "x" ;;
    ret (Fcons h ts [f] (Ecase f [(clo_tag, Eproj x clo_tag n f (Ehalt x));
                                  (c2, Eproj x' c2 n f (Ehalt x'))]) Fnil).

  Fixpoint make_apply1 (l : list (fun_tag * nat)) : St (helpers * fundefs) :=
    match l with
    | [] => ret ([], Fnil)
    | (t, n) :: l' =>
      r <- make_apply1 l' ;;
      h <- fresh "apply" ;;
      d <- apply1_def t n h ;;
      ret ((t, (n, h)) :: fst r, fundefs_append d (snd r))
    end.

  Fixpoint make_apply2 (pairs : list ((fun_tag * (nat * var)) * (fun_tag * (nat * var))))
    : St (list (fun_tag * fun_tag * var) * fundefs) :=
    match pairs with
    | [] => ret ([], Fnil)
    | ((ta, _), (tb, (_, h1))) :: pairs' =>
      r <- make_apply2 pairs' ;;
      h <- fresh "apply2" ;;
      d <- apply2_def ta tb h1 h ;;
      ret ((ta, tb, h) :: fst r, fundefs_append d (snd r))
    end.

  Fixpoint all_pairs {A B} (l : list A) (l' : list B) : list (A * B) :=
    match l with
    | [] => []
    | x :: l0 => (List.map (fun y => (x, y)) l' ++ all_pairs l0 l')%list
    end.

  (* The program with the helpers, for the functions [fds] and the main expression.
     [tags]: the tags of the unknown calls. *)
  Definition apply_prog (tags : list (fun_tag * nat)) (fds : fundefs) (main : exp) : St exp :=
    _ <- register_tags ;;
    r <- (match tags with
          | [] => ret (M.empty var, Fnil)
          | _ => second_entries fds fds
          end) ;;
    let '(w, new) := r in
    r1 <- make_apply1 (site_tags_fds new tags) ;;
    let '(ap1, d1) := r1 in
    let one := List.filter (fun p => Nat.eqb (fst (snd p)) 1) ap1 in
    r2 <- make_apply2 (all_pairs one one) ;;
    let '(ap2, d2) := r2 in
    s0 <- fresh "sel" ;;
    d3 <- sel_def 0%N s0 ;;
    s1 <- fresh "sel" ;;
    d4 <- sel_def 1%N s1 ;;
    ret (Efun (fundefs_append d1 (fundefs_append d2 (fundefs_append d3 (fundefs_append d4
                 (fundefs_append (rw_fds w ap1 ap2 s0 s1 new) (rw_fds w ap1 ap2 s0 s1 fds))))))
              (rw w ap1 ap2 s0 s1 main)).

  Definition apply_n (e : exp) : St exp :=
    match e with
    | Efun fds main => apply_prog (site_tags e []) fds main
    | _ => apply_prog (site_tags e []) Fnil e
    end.

  (** What to inline after the pass *)

  Definition is_callk (e : exp) : bool :=
    match e with
    | Eproj _ _ 0%N _ (Eproj _ _ 1%N _ (Eapp _ _ _)) => true
    | _ => false
    end.

  (* A helper that tests the constructor of its first parameter *)
  Definition is_dispatch (xs : list var) (e : exp) : bool :=
    match xs, e with
    | f :: _, Ecase x [(c, _); (c', _)] => Pos.eqb x f && Pos.eqb c clo_tag && Pos.eqb c' c2
    | _, _ => false
    end.

  (* The helper of an unknown call *)
  Definition is_apply1 (xs : list var) (e : exp) : bool :=
    match e with
    | Ecase _ [(_, e1); (_, e2)] => is_dispatch xs e && is_callk e1 && is_callk e2
    | _ => false
    end.

  Definition is_true (o : option bool) : bool :=
    match o with
    | Some true => true
    | _ => false
    end.

  (* The helpers of unknown calls, the small functions, the functions that only build a
     closure, and whether the current function is a second entry *)
  Definition ap_st : Type := M.t bool * M.t bool * M.t bool * bool.

  Definition ap_init : ap_st := (M.empty bool, M.empty bool, M.empty bool, false).

  (* Tail calls of the helpers of unknown calls are inlined. In a second entry, the call of
     the function that builds the closure is inlined, and the tail call of a small function. *)
  Definition InlineApply (bound : nat) : InlineHeuristic ap_st :=
    {| update_funDef :=
         fun (fds : fundefs) (sigma : r_map) (s : ap_st) =>
           let '(hs, sm, cu, b) := s in
           let s' :=
               (fix upd (fds : fundefs) (hs sm cu : M.t bool) : ap_st :=
                  match fds with
                  | Fcons f t xs e fds' =>
                    upd fds' (if is_apply1 xs e then M.set f true hs else hs)
                        (if Nat.leb (size e) bound then M.set f true sm else sm)
                        (match curry_target e with
                         | Some _ => M.set f true cu
                         | None => cu
                         end)
                  | Fnil => (hs, sm, cu, b)
                  end) fds hs sm cu in
           (s', s');
       update_inFun :=
         fun (f : var) (t : fun_tag) (xs : list var) (e : exp) (sigma : r_map) (s : ap_st) =>
           let '(hs, sm, cu, _) := s in
           if is_dispatch xs e then ap_init else (hs, sm, cu, Pos.eqb t t3);
       update_App :=
         fun (f : var) (t : fun_tag) (ys : list var) (s : ap_st) =>
           let '(hs, sm, cu, b) := s in
           ((hs, sm, cu, false), is_true (M.get f hs) || (b && is_true (M.get f sm)));
       update_letApp :=
         fun (f : var) (t : fun_tag) (ys : list var) (s : ap_st) =>
           let '(hs, sm, cu, b) := s in
           ((hs, sm, cu, false), s, b && is_true (M.get f cu))
    |}.

End ApplyN.
