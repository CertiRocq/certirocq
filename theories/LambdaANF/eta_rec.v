(* For functions defined with an induction principle, such as [Pos.eq_dec]: delays the recursive
   call until its result is called, and gives the function the parameter of its result *)

From Stdlib Require Import Lists.List PArith.BinPos Arith.PeanoNat Bool.Bool.
Require Import LambdaANF.term LambdaANF.term_util LambdaANF.state LambdaANF.case_inline.
Require Import MetaRocq.Utils.bytestring.

Import ListNotations.

Section Sink.

  (* The uses of [y] in [e] that are not inside a function defined in [e] *)
  Fixpoint top_occ (y : var) (e : exp) {struct e} : nat :=
    match e with
    | Econstr _ _ ys k => occ_list y ys + top_occ y k
    | Ecase x bs =>
      occ_list y [x] +
      (fix go (bs : list (ctor_tag * exp)) : nat :=
         match bs with
         | [] => 0
         | (_, e') :: bs' => top_occ y e' + go bs'
         end) bs
    | Eproj _ _ _ z k => occ_list y [z] + top_occ y k
    | Eletapp _ f _ ys k => occ_list y (f :: ys) + top_occ y k
    | Efun _ k => top_occ y k
    | Eapp f _ ys => occ_list y (f :: ys)
    | Eprim_val _ _ k => top_occ y k
    | Eprim _ _ ys k => occ_list y ys + top_occ y k
    | Ehalt x => occ_list y [x]
    end.

  (* [y] is only used as the function of a call *)
  Fixpoint only_called (y : var) (e : exp) {struct e} : bool :=
    match e with
    | Econstr _ _ ys k => Nat.eqb (occ_list y ys) 0 && only_called y k
    | Ecase x bs =>
      negb (Pos.eqb x y) &&
      (fix go (bs : list (ctor_tag * exp)) : bool :=
         match bs with
         | [] => true
         | (_, e') :: bs' => only_called y e' && go bs'
         end) bs
    | Eproj _ _ _ z k => negb (Pos.eqb z y) && only_called y k
    | Eletapp _ _ _ ys k => Nat.eqb (occ_list y ys) 0 && only_called y k
    | Efun fds k => only_called_fds y fds && only_called y k
    | Eapp _ _ ys => Nat.eqb (occ_list y ys) 0
    | Eprim_val _ _ k => only_called y k
    | Eprim _ _ ys k => Nat.eqb (occ_list y ys) 0 && only_called y k
    | Ehalt x => negb (Pos.eqb x y)
    end
  with only_called_fds (y : var) (fds : fundefs) {struct fds} : bool :=
    match fds with
    | Fcons _ _ _ e fds' => only_called y e && only_called_fds y fds'
    | Fnil => true
    end.

  Definition mem (x : var) (l : list var) : bool := existsb (Pos.eqb x) l.

  (* [subs]: the variables that hold a strict part of [x], the parameter [i] of [f].
     Outside nested functions, the body only calls [f], with argument [i] in [subs]. *)
  Fixpoint dec_spine (f : var) (i : nat) (x : var) (subs : list var) (e : exp) {struct e} : bool :=
    match e with
    | Econstr _ _ _ k => dec_spine f i x subs k
    | Ecase _ bs =>
      (fix go (bs : list (ctor_tag * exp)) : bool :=
         match bs with
         | [] => true
         | (_, e') :: bs' => dec_spine f i x subs e' && go bs'
         end) bs
    | Eproj z _ _ w k => dec_spine f i x (if Pos.eqb w x || mem w subs then z :: subs else subs) k
    | Eletapp _ g _ ys k =>
      Pos.eqb g f && mem (nth i ys g) subs && dec_spine f i x subs k
    | Efun _ k => dec_spine f i x subs k
    | Eapp g _ ys => Pos.eqb g f && mem (nth i ys g) subs
    | Eprim_val _ _ k => dec_spine f i x subs k
    | Eprim _ _ _ _ => false
    | Ehalt _ => true
    end.

  Fixpoint find_dec (f : var) (i : nat) (e : exp) (rest : list var) : bool :=
    match rest with
    | [] => false
    | x :: rest' => dec_spine f i x [] e || find_dec f (S i) e rest'
    end.

  (* Every recursive call of [f] is on a strict part of one of its parameters, and its
     body calls nothing else: [f] cannot run forever *)
  Definition bounded_fun (f : var) (xs : list var) (e : exp) : bool := find_dec f 0 e xs.

  Definition is_self (self : option var) (g : var) : bool :=
    match self with
    | Some s => Pos.eqb g s
    | None => false
    end.

  (* A call that is delayed: its function, tag and arguments *)
  Definition delayed : Type := var * fun_tag * list var.

  (* [self]: the enclosing function, if it cannot run forever.
     [d]: the calls that are delayed until their result is called. *)
  Fixpoint sink (self : option var) (d : M.t delayed) (e : exp) {struct e} : exp :=
    match e with
    | Econstr x c ys k => Econstr x c ys (sink self d k)
    | Ecase x bs => Ecase x (List.map (fun b => (fst b, sink self d (snd b))) bs)
    | Eproj x c n y k => Eproj x c n y (sink self d k)
    | Eletapp x g ft ys k =>
      match M.get g d with
      | Some (f, ft', zs) => Eletapp g f ft' zs (Eletapp x g ft ys (sink self d k))
      | None =>
        if is_self self g && Nat.eqb (occ x k) 1 && Nat.eqb (top_occ x k) 0 && only_called x k
        then sink self (M.set x (g, ft, ys) d) k
        else Eletapp x g ft ys (sink self d k)
      end
    | Efun fds k => Efun (sink_fds d fds) (sink self d k)
    | Eapp g ft ys =>
      match M.get g d with
      | Some (f, ft', zs) => Eletapp g f ft' zs (Eapp g ft ys)
      | None => Eapp g ft ys
      end
    | Eprim_val x p k => Eprim_val x p (sink self d k)
    | Eprim x p ys k => Eprim x p ys (sink self d k)
    | Ehalt x => Ehalt x
    end
  with sink_fds (d : M.t delayed) (fds : fundefs) {struct fds} : fundefs :=
    match fds with
    | Fcons f t xs e fds' =>
      Fcons f t xs (sink (if bounded_fun f xs e then Some f else None) d e) (sink_fds d fds')
    | Fnil => Fnil
    end.

End Sink.

Section Eta.

  Local Notation "x <- m ;; k" := (bind m (fun x => k))
                                    (at level 100, m at next level, right associativity).

  (* The functions in scope, with their tag and number of parameters *)
  Definition fun_map := M.t (fun_tag * nat).

  Fixpoint add_funs (fds : fundefs) (m : fun_map) : fun_map :=
    match fds with
    | Fcons f t xs _ fds' => add_funs fds' (M.set f (t, length xs) m)
    | Fnil => m
    end.

  (* The tag of the one-parameter functions that [e] returns in every branch, if [e]
     only projects, branches and defines functions. The boolean tells if it branches. *)
  Fixpoint returned_tag (m : fun_map) (e : exp) {struct e} : option (fun_tag * bool) :=
    match e with
    | Eproj _ _ _ _ k => returned_tag m k
    | Econstr _ _ [] k => returned_tag m k
    | Efun fds k => returned_tag (add_funs fds m) k
    | Ecase _ bs =>
      (fix go (bs : list (ctor_tag * exp)) (acc : option fun_tag) : option (fun_tag * bool) :=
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
         end) bs None
    | Ehalt h =>
      match M.get h m with
      | Some (t, 1) => Some (t, false)
      | _ => None
      end
    | _ => None
    end.

  (* Every returned function is called with [x] *)
  Fixpoint apply_result (t : fun_tag) (x : var) (e : exp) {struct e} : exp :=
    match e with
    | Eproj y c n z k => Eproj y c n z (apply_result t x k)
    | Econstr y c ys k => Econstr y c ys (apply_result t x k)
    | Efun fds k => Efun fds (apply_result t x k)
    | Ecase y bs => Ecase y (List.map (fun b => (fst b, apply_result t x (snd b))) bs)
    | Ehalt h => Eapp h t [x]
    | _ => e
    end.

  Fixpoint eta (m : fun_map) (e : exp) {struct e} : St exp :=
    match e with
    | Econstr x c ys k => k' <- eta m k ;; ret (Econstr x c ys k')
    | Ecase x bs =>
      bs' <- (fix go (bs : list (ctor_tag * exp)) : St (list (ctor_tag * exp)) :=
                match bs with
                | [] => ret []
                | (c, e') :: bs' =>
                  e'' <- eta m e' ;;
                  bs'' <- go bs' ;;
                  ret ((c, e'') :: bs'')
                end) bs ;;
      ret (Ecase x bs')
    | Eproj x c n y k => k' <- eta m k ;; ret (Eproj x c n y k')
    | Eletapp x f ft ys k => k' <- eta m k ;; ret (Eletapp x f ft ys k')
    | Efun fds k =>
      let m' := add_funs fds m in
      fds' <- eta_fds m' fds ;;
      k' <- eta m' k ;;
      ret (Efun fds' k')
    | Eapp f ft ys => ret (Eapp f ft ys)
    | Eprim_val x p k => k' <- eta m k ;; ret (Eprim_val x p k')
    | Eprim x p ys k => k' <- eta m k ;; ret (Eprim x p ys k')
    | Ehalt x => ret (Ehalt x)
    end
  with eta_fds (m : fun_map) (fds : fundefs) {struct fds} : St fundefs :=
    match fds with
    | Fcons f t xs e fds' =>
      e' <- eta m e ;;
      fds'' <- eta_fds m fds' ;;
      match returned_tag m e' with
      | Some (t', true) =>
        g <- fresh "eta" ;;
        x <- fresh "x" ;;
        ret (Fcons f t xs (Efun (Fcons g t' [x] (apply_result t' x e') Fnil) (Ehalt g)) fds'')
      | _ => ret (Fcons f t xs e' fds'')
      end
    | Fnil => ret Fnil
    end.

End Eta.
