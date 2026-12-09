(* Replaces the function that the ANF conversion makes for a [match] in tail position
   by the case. *)

From Stdlib Require Import Lists.List PArith.BinPos Arith.PeanoNat Bool.Bool.
Require Import LambdaANF.term LambdaANF.term_util LambdaANF.state LambdaANF.merge_dup_funs.
Require Import MetaRocq.Utils.bytestring.

Import ListNotations.

Section Occurrences.

  Definition occ_list (y : var) (xs : list var) : nat :=
    length (List.filter (Pos.eqb y) xs).

  (* The number of uses of [y] in [e] *)
  Fixpoint occ (y : var) (e : exp) {struct e} : nat :=
    match e with
    | Econstr _ _ ys k => occ_list y ys + occ y k
    | Ecase x bs =>
      occ_list y [x] +
      (fix go (bs : list (ctor_tag * exp)) : nat :=
         match bs with
         | [] => 0
         | (_, e') :: bs' => occ y e' + go bs'
         end) bs
    | Eproj _ _ _ z k => occ_list y [z] + occ y k
    | Eletapp _ f _ ys k => occ_list y (f :: ys) + occ y k
    | Efun fds k => occ_fds y fds + occ y k
    | Eapp f _ ys => occ_list y (f :: ys)
    | Eprim_val _ _ k => occ y k
    | Eprim _ _ ys k => occ_list y ys + occ y k
    | Ehalt x => occ_list y [x]
    end
  with occ_fds (y : var) (fds : fundefs) {struct fds} : nat :=
    match fds with
    | Fcons _ _ _ e fds' => occ y e + occ_fds y fds'
    | Fnil => 0
    end.

End Occurrences.

(* The state of the passes that draw names *)
Section State.

  Definition St (A : Type) : Type := comp_data -> A * comp_data.
  Definition ret {A} (a : A) : St A := fun c => (a, c).
  Definition bind {A B} (m : St A) (f : A -> St B) : St B :=
    fun c => let (a, c') := m c in f a c'.

  Definition fresh (name : string) : St var :=
    fun c =>
      match c with
      | mkCompData n ct it ft cenv fenv names imap log =>
        (n, mkCompData (Pos.succ n) ct it ft cenv fenv (add_entry_str names n name) imap log)
      end.

  (** A fresh variable named after [x], followed by [suff] *)
  Definition fresh_from (x : var) (suff : string) : St var :=
    fun c =>
      match c with
      | mkCompData n ct it ft cenv fenv names imap log =>
        (n, mkCompData (Pos.succ n) ct it ft cenv fenv (add_entry names n x suff) imap log)
      end.

End State.

Section CaseInline.

  (* Finds [Eletapp r f [x] (Ehalt r)] on the spine of [e] and replaces it by the case.
     [None] if it is not there. *)
  Fixpoint replace_call (f s : var) (brs : list (ctor_tag * exp)) (e : exp) {struct e} : option exp :=
    match e with
    | Econstr x c ys k => option_map (Econstr x c ys) (replace_call f s brs k)
    | Eproj x c n y k => option_map (Eproj x c n y) (replace_call f s brs k)
    | Eprim_val x p k => option_map (Eprim_val x p) (replace_call f s brs k)
    | Eprim x p ys k => option_map (Eprim x p ys) (replace_call f s brs k)
    | Efun fds k => option_map (Efun fds) (replace_call f s brs k)
    | Eletapp r g gt ys k =>
      if Pos.eqb g f then
        match ys with
        | [x] =>
          match k with
          | Ehalt r' =>
            if Pos.eqb r r' then
              Some (Ecase x (List.map (fun b => (fst b, rename_exp (M.set s x (M.empty var)) (snd b))) brs))
            else None
          | _ => None
          end
        | _ => None
        end
      else option_map (Eletapp r g gt ys) (replace_call f s brs k)
    | Ecase _ _ | Eapp _ _ _ | Ehalt _ => None
    end.

  Fixpoint inline_case (e : exp) {struct e} : exp :=
    match e with
    | Econstr x c ys k => Econstr x c ys (inline_case k)
    | Ecase x bs => Ecase x (List.map (fun b => (fst b, inline_case (snd b))) bs)
    | Eproj x c n y k => Eproj x c n y (inline_case k)
    | Eletapp x f ft ys k => Eletapp x f ft ys (inline_case k)
    | Efun fds k =>
      let fds' := inline_case_fds fds in
      let k' := inline_case k in
      match fds' with
      | Fcons f t [s] (Ecase s' brs) Fnil =>
        if Pos.eqb s s' && Nat.eqb (occ f (Ecase s' brs)) 0 && Nat.eqb (occ f k') 1 then
          match replace_call f s brs k' with
          | Some e' => e'
          | None => Efun fds' k'
          end
        else Efun fds' k'
      | _ => Efun fds' k'
      end
    | Eapp f ft ys => Eapp f ft ys
    | Eprim_val x p k => Eprim_val x p (inline_case k)
    | Eprim x p ys k => Eprim x p ys (inline_case k)
    | Ehalt x => Ehalt x
    end
  with inline_case_fds (fds : fundefs) {struct fds} : fundefs :=
    match fds with
    | Fcons f t xs e fds' => Fcons f t xs (inline_case e) (inline_case_fds fds')
    | Fnil => Fnil
    end.

End CaseInline.

(* [Eletapp y f ys (Ehalt y)] becomes [Eapp f ys], which the inliner can replace by
   any function body *)
Fixpoint tail_calls (e : exp) {struct e} : exp :=
  match e with
  | Econstr x c ys k => Econstr x c ys (tail_calls k)
  | Ecase x bs => Ecase x (List.map (fun b => (fst b, tail_calls (snd b))) bs)
  | Eproj x c n y k => Eproj x c n y (tail_calls k)
  | Eletapp y f t ys k =>
    match k with
    | Ehalt y' => if Pos.eqb y y' then Eapp f t ys else Eletapp y f t ys k
    | _ => Eletapp y f t ys (tail_calls k)
    end
  | Efun fds k => Efun (tail_calls_fds fds) (tail_calls k)
  | Eapp f t ys => Eapp f t ys
  | Eprim_val x p k => Eprim_val x p (tail_calls k)
  | Eprim x p ys k => Eprim x p ys (tail_calls k)
  | Ehalt x => Ehalt x
  end
with tail_calls_fds (fds : fundefs) {struct fds} : fundefs :=
  match fds with
  | Fcons f t xs e fds' => Fcons f t xs (tail_calls e) (tail_calls_fds fds')
  | Fnil => Fnil
  end.
