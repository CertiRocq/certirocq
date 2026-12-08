From Stdlib Require Import ZArith.
Require Import Common.
From CertiRocq Require Import
     LambdaANF.term LambdaANF.term_util LambdaANF.state LambdaANF.eval LambdaANF.shrink_cps
     LambdaANF.inline LambdaANF.uncurry LambdaANF.closure_conversion
     LambdaANF.closure_conversion LambdaANF.hoisting LambdaANF.dead_param_elim LambdaANF.lambda_lifting
     LambdaANF.merge_dup_funs LambdaANF.case_inline LambdaANF.eta_rec LambdaANF.apply_n
     LambdaANF.specialize LambdaANF.unthunk LambdaANF.lift_literals.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common anf_convert_env.
From CertiRocq.LambdaBox_to_LambdaANF Require anf cps.
(* From CertiRocq.Codegen Require Import LambdaANF_to_Clight. *)

Require Import Common.Common Common.compM Common.Pipeline_utils.
Require Import ExtLib.Structures.Monad.

Import Monads.

Import MonadNotation.

Definition prim_env := M.t primitive.

Definition LambdaANFenv : Type := eval.prims * prim_env * ctor_env * ctor_tag * ind_tag * name_env * fun_env * eval.env.

Definition LambdaANFterm : Type := term.exp.
Definition LambdaANFval : Type := term.val.
Definition LambdaANF_FullTerm : Type := LambdaANFenv * LambdaANFterm.
Definition LambdaBoxEAstTerm : Type := EAst.global_declarations * EAst.term.

Section IDENT.

  Context (next_var : positive).

  Instance LambdaANF_Lang : Lang LambdaANF_FullTerm :=
    { Value := LambdaANFval;
      TermWf := fun p =>
                  let '(_, e) := p in
                  identifiers.closed_exp e /\
                  identifiers.unique_bindings e ;
      BigStep := fun p v =>
                   let '(pr, prims, cenv, ctag, itag, nenv, fenv, rho, e) := p in
                   exists c, bstep_cost pr cenv rho e v c
    }.


  (* starting tags for L5_to_LambdaANF, anything under default is reserved for special
   constructors/types *)
  Definition default_ctor_tag := 99%positive.
  Definition default_ind_tag := 99%positive.
  (* assigned for the constructor and the type of closures *)
  Definition clo_tag := 15%positive.
  Definition clo_ind_tag := 16%positive.
  (* the constructor of closures with a second entry *)
  Definition clo2_tag := 17%positive.
  (* [array_ctor_tag] (LambdaANF/term.v), the constructor of primitive arrays, is 18 *)
  (* tags for functions and continuations *)
  Definition fun_fun_tag := 3%positive.
  Definition kon_fun_tag := 2%positive.
  (* tags for the second entries and for the selectors of the apply pass *)
  Definition apply_fun_tag := 4%positive.
  Definition sel_fun_tag := 5%positive.


  Definition make_prim_env (prims : list (primitive * positive)) : prim_env :=
    List.fold_left (fun map '(p, pos) => M.set pos p map) prims (M.empty _).

  Definition compile_LambdaANF_CPS prims : CertiRocqTrans LambdaBoxEAstTerm LambdaANF_FullTerm :=
    fun src =>
      debug_msg "Translating from LambdaBox (EAst) to LambdaANF (CPS)" ;;
      LiftErrorCertiRocqTrans "LambdaANF CPS"
                             (fun (p : LambdaBoxEAstTerm) =>
                                let prim_env := make_prim_env prims in
                                let ie := inductive_env_east (fst p) in
                                match cps.convert_top_cps prim_env fun_fun_tag kon_fun_tag default_ctor_tag default_ind_tag next_var
                                                          prims (fun _ => None) ie (List.rev (fst p)) (snd p) with
                                | (compM.Ret e, data) =>
                                  let (_, ctag, itag, ftag, cenv, fenv, nenv, _, _) := data in
                                  Ret (M.empty _, prim_env, cenv, ctag, itag, nenv, fenv, M.empty _, e)
                                | (compM.Err s, _) => Err s
                                end) src.

  Definition compile_LambdaANF_ANF prims : CertiRocqTrans LambdaBoxEAstTerm LambdaANF_FullTerm :=
    fun src =>
      debug_msg "Translating from LambdaBox (EAst) to LambdaANF (ANF)" ;;
      LiftErrorCertiRocqTrans "LambdaANF ANF"
                             (fun (p : LambdaBoxEAstTerm) =>
                                let prim_env := make_prim_env prims in
                                let ie := inductive_env_east (fst p) in
                                match CertiRocq.LambdaBox_to_LambdaANF.anf.convert_top_anf
                                        fun_fun_tag default_ctor_tag prim_env
                                        default_ind_tag next_var
                                        prims (fun _ => None) ie (List.rev (fst p)) (snd p) with
                                | (compM.Ret e, data) =>
                                  let (_, ctag, itag, ftag, cenv, fenv, nenv, _, _) := data in
                                  Ret (M.empty _, prim_env, cenv, ctag, itag, nenv, fenv, M.empty _, e)
                                | (compM.Err s, _) => Err s
                                end) src.

  (** * Definition of LambdaANF backend pipelines *)

  (* Add all names to name env *)
  Definition update_var (names : term_util.name_env) (x : var)
    : term_util.name_env :=
    match M.get x names with
    | Some (nNamed _) => names
    | Some nAnon => M.set x (nNamed "x") names
    | None => M.set x (nNamed "x") names
    end.

  Definition update_vars names xs :=
    List.fold_left update_var xs names.

  (** Adds missing names to name environment for the C translation *)
  Fixpoint add_binders_exp (names : term_util.name_env) (e : exp)
    : name_env :=
    match e with
    | Econstr x _ _ e
    | Eprim_val x _ e
    | Eprim x _ _ e
    | Eletapp x _ _ _ e
    | Eproj x _ _ _ e => add_binders_exp (update_var names x) e
    | Ecase _ pats =>
      List.fold_left (fun names p => add_binders_exp names (snd p)) pats names
    | Eapp _ _ _
    | Ehalt _ => names
    | Efun B e => add_binders_exp (add_binders_fundefs names B) e
    end
  with add_binders_fundefs (names : term_util.name_env) (B : fundefs) : term_util.name_env :=
         match B with
         | Fcons f _ xs e1 B1 =>
           add_binders_fundefs (add_binders_exp (update_vars (update_var names f) xs) e1) B1
         | Fnil => names
         end.

  Definition log_prog (e : exp) (c_data : comp_data) : comp_data :=
    match c_data with
    | mkCompData nv nc ni nf cenv fenv nenv imap log =>
      let msg := cps_show.show_exp nenv cenv false e in
      mkCompData nv nc ni nf cenv fenv nenv imap ("term" :: msg :: log)
    end.


  Record anf_options :=
    { time            : bool;    (* Keep ANF per phase timing *)
      cps             : bool;    (* CPS *)
      do_lambda_lift  : bool;    (* Optimize closure allocation with lambda lifting *)
      args            : nat;     (* Arg threshold for lambda lifting *)
      no_push         : nat;     (* *)
      inl_wrappers    : bool;    (* If true, all known calls to lambda lifted functions are inlined *)
      inl_known       : bool;    (* If true, lambda lifting inlines known calls inside wrappers *)
      inl_before      : bool;    (* Perform shrink/inline loop before closure conversion *)
      inl_after       : bool;    (* Perform shrink/inline loop after closure conversion *)
      dpe             : bool;    (* Turn it off for the top-level theorm because it does not have a proof yet *)
      opt_unthunk     : bool;    (* Evaluate constants once *)
      opt_literals    : bool;    (* Build the literal data of functions once *)
      opt_case        : bool;    (* Replace the function of a [match] in tail position by the case *)
      opt_eta         : bool;    (* Uncurry functions defined with an induction principle *)
      opt_spec        : bool;    (* Specialize recursive functions for a known function argument *)
      opt_apply       : bool;    (* Unknown calls with two arguments without a closure in between *)
    }.


  Definition anf_state (A : Type) := comp_data -> error A * comp_data.


  Definition anf_trans : Type := exp -> anf_state exp.


  Global Instance MonadState : Monad anf_state :=
    { ret A x := (fun c_data  => (Ret x, c_data));
      bind A B m f :=
        (fun c_data =>
           let (a_err, c_data') := m c_data in
           match a_err with
           | Ret a => f a c_data'
           | Err s => (Err s, c_data')
           end)
    }.


  Definition id_trans : anf_trans := fun e c => (Ret e, c).

  Definition merge_dup_funs_trans : anf_trans :=
    fun e c => (Ret (merge_dup_funs 10 e), c).

  Definition unthunk_trans : anf_trans :=
    fun e c => (Ret (unthunk true (M.empty _) (M.empty _) e), c).

  Definition lift_literals_trans : anf_trans :=
    fun e c => let (e', c') := lift_literals e c in (Ret e', c').

  Definition inline_case_trans : anf_trans :=
    fun e c => (Ret (inline_case e), c).

  Definition sink_trans : anf_trans :=
    fun e c => (Ret (sink None (M.empty _) e), c).

  Definition eta_trans : anf_trans :=
    fun e c => let (e', c') := eta (M.empty _) e c in (Ret e', c').

  Definition tail_calls_trans : anf_trans :=
    fun e c => (Ret (tail_calls e), c).

  Definition specialize_trans : anf_trans :=
    fun e c => let (e', c') := specialize 40 e c in (Ret e', c').

  Definition apply_n_trans : anf_trans :=
    fun e c => let (e', c') := apply_n clo_tag clo2_tag apply_fun_tag sel_fun_tag e c in (Ret e', c').

  (* Inlines the helpers of the apply pass, and the calls in its second entries *)
  Definition inline_apply (max_var : var) (d : nat) (e : exp) (c : comp_data) :=
    inline_top _ (InlineApply clo_tag clo2_tag apply_fun_tag 30) max_var d ap_init e c.

  Section Pipeline.

    Context (anf_opts : anf_options).

    Definition time_anf {A B} (name : string) (f : A -> anf_state B) : A -> anf_state B :=
      fun x s => if time anf_opts then timePhase name (f x) s else f x s.

    (* Optimizing λANF pipeline *)

    (* Inlining fuel per round of [inline_shrink_loop]: the number of calls
       that can be inlined along one chain of [Eletapp]s in one round (see
       [split_fuel]). Every round is a full inline+shrink pass over the
       program, so a small fuel makes long chains cost a quadratic number of
       passes. *)
    Definition inline_loop_fuel : nat := 50 * 100.

    Definition anf_pipeline (e : exp) : anf_state exp :=
      e <- time_anf "Shrink" shrink_err e;;
      e <- (if opt_unthunk anf_opts then time_anf "Unthunk constants" unthunk_trans e else id_trans e) ;;
      e <- (if opt_literals anf_opts then time_anf "Lift literals" lift_literals_trans e else id_trans e) ;;
      e <- (if opt_case anf_opts then time_anf "Inline case functions" inline_case_trans e else id_trans e) ;;
      e <- (if opt_eta anf_opts then time_anf "Sink recursive calls" sink_trans e else id_trans e) ;;
      e <- (if opt_eta anf_opts then time_anf "Eta expand" eta_trans e else id_trans e) ;;
      e <- (if opt_case anf_opts then time_anf "Tail calls" tail_calls_trans e else id_trans e) ;;
      e <- (if opt_case anf_opts then time_anf "Shrink" shrink_err e else id_trans e) ;;
      e <- time_anf "Uncurry" (uncurry_top (cps anf_opts)) e ;;
      e <- time_anf "Inline uncurry wrappers" (inline_uncurry next_var 10 100) e ;;
      e <- (if inl_before anf_opts then
              time_anf "Inline/shrink loop" (inline_shrink_loop next_var 10 inline_loop_fuel) e
            else id_trans e) ;;
      e <- (if opt_spec anf_opts then time_anf "Specialize" specialize_trans e else id_trans e) ;;
      e <- (if opt_spec anf_opts then
              time_anf "Inline/shrink loop" (inline_shrink_loop next_var 10 inline_loop_fuel) e
            else id_trans e) ;;
      e <- (if (do_lambda_lift anf_opts) then
              time_anf "Lambda lift" (lambda_lift (args anf_opts) (no_push anf_opts) (inl_wrappers anf_opts)) e
            else id_trans e) ;;
      e <- time_anf "Shrink" shrink_err e;;
      e <- time_anf "Closure conversion and hoisting" (closure_conversion_hoist clo_tag clo_ind_tag) e ;;
      e <- time_anf "Shrink" shrink_err e;;
      e <- (if inl_after anf_opts then
              time_anf "Inline/shrink loop" (inline_shrink_loop next_var 10 inline_loop_fuel) e
            else id_trans e) ;;
      e <- (if dpe anf_opts then
              time_anf "Dead param elim" dead_param_elim.DPE e
            else id_trans e) ;;
      e <- time_anf "Shrink" shrink_err e;;
      e <- (if inl_known anf_opts then
              time_anf "Inline known functions inside wrappers" (inline_lifted next_var 10 1000) e
            else id_trans e) ;;
      e <- time_anf "Merge duplicate functions" merge_dup_funs_trans e ;;
      e <- (if andb (opt_apply anf_opts) (negb (cps anf_opts)) then
              time_anf "Apply" apply_n_trans e
            else id_trans e) ;;
      e <- (if andb (opt_apply anf_opts) (negb (cps anf_opts)) then
              time_anf "Inline apply helpers" (inline_apply next_var 10) e
            else id_trans e) ;;
      e <- (if andb (opt_apply anf_opts) (negb (cps anf_opts)) then
              time_anf "Shrink" shrink_err e
            else id_trans e) ;;
      e <- (if andb (opt_apply anf_opts) (negb (cps anf_opts)) then
              time_anf "Inline apply helpers" (inline_apply next_var 10) e
            else id_trans e) ;;
      e <- (if andb (opt_apply anf_opts) (negb (cps anf_opts)) then
              time_anf "Shrink" shrink_err e
            else id_trans e) ;;
      e <- (if andb (opt_apply anf_opts) (negb (cps anf_opts)) then
              time_anf "Merge duplicate functions" merge_dup_funs_trans e
            else id_trans e) ;;
      ret e.

      Print LambdaANFenv.


    Definition run_anf_pipeline (t : LambdaANF_FullTerm) : error LambdaANF_FullTerm * string :=
      let '(prims, cenv, ctag, itag, nenv, fenv, _, e0) := t in
      (* make compilation state *)
      let c_data :=
          let next_var :=
              ((identifiers.max_var e0 1) + 1)%positive in
          let next_fun_tag := (M.fold (fun cm => fun ft => fun _ => Pos.max cm ft) fenv sel_fun_tag + 1)%positive in
          pack_data next_var ctag itag next_fun_tag cenv fenv nenv (M.empty nat) nil
      in
      let (res, c_data') := anf_pipeline e0 c_data in
      match res with
      | compM.Err s =>
        (Err ("Failed compiling LambdaANF program: " ++ s)%bs, "")
      | compM.Ret e =>
        let (_, ctag, itag, ftag, cenv, fenv, nenv, _, log) := c_data' in
        (Ret (prims, cenv, ctag, itag, nenv, fenv, M.empty _, e), log_to_string log)
      end%positive.

  End Pipeline.


  (* ANF/Lambda-lifting variants for measuring performance. Passed through the ANF variant option.

0: (DEFAULT)
   - LL: agressive inlining of wrappers at known call cites (always the known function is called)
   - do not inline  wrappers
   - fvs live across 0 calls
1: Like 0, but conservative inlining
2: Like 0, but inline known calls inside wrappers
3: Like 0, but like across 0 call
4: Like 0, but like across 2 calls
5: Like 0, but like across 10 calls
6: Like 0, but do not perform inline/shrink loop before CC
7: Like 0, but do not perform inline/shrink loop after CC
8: Like 0, but do not perform inline/shrink at all
9: Like 0, but non-selective lambda lifting
   *)

  Open Scope nat.

  Definition make_anf_options (opts : Options) : anf_options :=
    let o2 := (2 <=? o_level opts) in
    let '(inl_wrappers, inl_known, no_push, inl_before, inl_after) :=
        let default := (true, false, 1, true, true) in
        match anf_variant opts with
        | 0 => default
        | 1 => (false, false, 1, true, true)
        | 2 => (true, true, 1, true, true)
        | 3 => (true, false, 0, true, true)
        | 4 => (true, false, 2, true, true)
        | 5 => (true, false, 10, true, true)
        | 6 => (true, false, 1, false, true)
        | 7 => (true, false, 1, true, false)
        | 8 => (true, false, 1, false, false)
        | 9 => (true, false, 1000, true, true)
        | _ => default
        end
    in
    (* The overrides of [--anf-opt], applied after the defaults *)
    let flag := anf_flag (anf_overrides opts) in
    {| time := Pipeline_utils.time_anf opts;
       cps  := negb (Pipeline_utils.direct opts);
       do_lambda_lift := flag AnfLambdaLift (1 <=? o_level opts);
       args := if anf_variant opts =? 9 then 1000 else Pipeline_utils.c_args opts;
       no_push := no_push;
       inl_wrappers := flag AnfInlWrappers inl_wrappers;
       inl_known    := flag AnfInlKnown inl_known;
       inl_before   := flag AnfInlineBefore inl_before;
       inl_after    := flag AnfInlineAfter inl_after;
       dpe          := flag AnfDpe true;
       opt_unthunk  := flag AnfUnthunk o2;
       opt_literals := flag AnfLiterals o2;
       opt_case     := flag AnfCase o2;
       opt_eta      := flag AnfEta o2;
       opt_spec     := flag AnfSpec o2;
       opt_apply    := flag AnfApply o2;
    |}.


  Definition compile_LambdaANF : CertiRocqTrans LambdaANF_FullTerm LambdaANF_FullTerm :=
    fun src =>
      debug_msg "Compiling LambdaANF" ;;
      opts <- get_options ;;
      (* Make anf_options *)
      let anf_opts := make_anf_options opts in
      LiftErrorLogCertiRocqTrans "LambdaANF Pipeline" (run_anf_pipeline anf_opts) src.


  Definition compile_LambdaANF_debug : CertiRocqTrans LambdaANF_FullTerm LambdaANF_FullTerm :=
    fun src =>
      debug_msg "Compiling LambdaANF" ;;
      opts <- get_options ;;
      (* Make anf_options *)
      let anf_opts := make_anf_options opts in
      LiftErrorLogCertiRocqTrans "LambdaANF Pipeline" (run_anf_pipeline anf_opts) src.

End IDENT.
