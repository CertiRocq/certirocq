(* C harness for [fun s => show (f (read s))]: reads stdin with [getchar] into a reversed
   string, then prints as [Harness]. *)

From Stdlib Require Import ZArith.ZArith Lia Lists.List.
From Stdlib Require Strings.String.
From compcert Require Import lib.Coqlib lib.Maps lib.Integers common.AST common.Values common.Memory
     common.Events common.Globalenvs common.Behaviors cfrontend.Ctypes cfrontend.Cop
     cfrontend.Clight Clightdefs.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require term.
From CertiRocq.Codegen Require Import LambdaANF_to_C LambdaANF_to_C_rel Harness.

Import ListNotations.
Local Open Scope bs_scope.

Local Notation ident := AST.ident.
Local Notation "s1 ;;; s2" := (seq s1 s2) (at level 61, right associativity).

(* Below 100, after those of [Harness] (22 to 41). [main] also uses [tinfoId] and [allocId]
   as temporaries, so that the code of [LambdaANF_to_C] for allocation applies. *)
Definition getcharId : ident := 42%positive.
Definition hCharId   : ident := 43%positive.
Definition hAccId    : ident := 44%positive.
Definition hBlockId  : ident := 45%positive.
Definition hByteId   : ident := 46%positive.

Definition harness_input_names : list (ident * string) :=
  [(getcharId, "getchar"); (hCharId, "c"); (hAccId, "acc"); (hBlockId, "cell"); (hByteId, "byte")].

Definition getchar_params : list type := [].
Definition getchar_ty : type := Tfunction getchar_params tint cc_default.
Definition getchar_ef : external_function := extern "getchar" getchar_params tint.

(* The body with one import, a C argument: [fun_ty nparam 1] for [0 < nparam] *)
Definition body_input_ty : type := Tfunction [tptr tinfoT; tvalue] tvalue cc_default.

Lemma fun_ty_input nparam : (0 < nparam)%nat -> fun_ty nparam 1 = body_input_ty.
Proof. intros H. unfold fun_ty. destruct nparam; [lia|]. reflexivity. Qed.

(* [(unsigned) c > 255]: [c] is EOF ([-1]) or not a byte *)
Definition char_bad : expr :=
  Ebinop Ogt (Ecast (Etempvar hCharId tint) tuint) (Econst_int (Int.repr 255) tuint) tint.

(* The byte constant of [c]: [(value) (((unsigned long) c << 1) + 1)] *)
Definition byte_word : expr :=
  Ecast (Ebinop Oadd
           (Ebinop Oshl (Ecast (Etempvar hCharId tint) tulong) (Econst_long (Int64.repr 1) tulong) tulong)
           (Econst_long (Int64.repr 1) tulong) tulong)
        tvalue.

(* [check_room] for 3 words with [acc] live, which goes through [tinfo->args[0]] *)
Definition reader_check : statement :=
  Sset allocId tinfo_alloc ;;;
  Sifthenelse
    (Ebinop Olt (Ebinop Osub tinfo_limit alloc tintnat) (const 3 tintnat) tint)
    (Sassign (arg 0) (Etempvar hAccId tvalue) ;;;
     Scall None (Evar gcRootsId gc_roots_ty) [tinfo; const 1 tvalue; const 3 tvalue] ;;;
     Sset hAccId (arg 0) ;;;
     Sset allocId tinfo_alloc)
    Sskip.

Lemma reader_check_eq nroots :
  check_room nroots init_state [hAccId] 3 = Ret reader_check.
Proof. reflexivity. Qed.

(* [byte = <byte_word>; cell = String(byte, acc)], with header [block_header 0 2]. The
   fields are [map (var_expr nparam (M.empty _)) [hByteId; hAccId]], for [runs_store_fields]. *)
Definition reader_cons : statement :=
  Sset hByteId byte_word ;;;
  new_block hBlockId (block_header 0 2) 2 ;;;
  store_fields hBlockId 0 [Etempvar hByteId tvalue; Etempvar hAccId tvalue] ;;;
  Sassign tinfo_alloc alloc ;;;
  Sset hAccId (Etempvar hBlockId tvalue).

(* for (;;) { c = getchar(); if ((unsigned) c > 255) break;
              <room for 3 words>; acc = String(c, acc); } *)
Definition reader_body : statement :=
  Ssequence (Scall (Some hCharId) (Evar getcharId getchar_ty) [])
  (Ssequence (Sifthenelse char_bad Sbreak Sskip)
  (Ssequence reader_check reader_cons)).

Definition reader_loop : statement := Sloop reader_body Sskip.

(* if (!certirocq_is_ptr(s)) return 1; -- empty result: malformed input *)
Definition empty_check : statement :=
  Ssequence (Scall (Some hBoxedId) (Evar isPtrId is_ptr_ty) [Etempvar hStrId tvalue])
            (Sifthenelse (Etempvar hBoxedId tbool) Sskip (Sreturn (Some (Econst_int Int.one tint)))).

(* tinfo = make_tinfo(); acc = EmptyString; <reader_loop>; s = body(tinfo, acc);
   <empty_check>; <main_loop>; return 0; *)
Definition main_input_body : statement :=
  Ssequence (Scall (Some tinfoId) (Evar makeTinfoId make_tinfo_ty) [])
  (Ssequence (Sset hAccId (const 1 tvalue))
  (Ssequence reader_loop
  (Ssequence (Scall (Some hStrId) (Evar bodyId body_input_ty) [tinfo; Etempvar hAccId tvalue])
  (Ssequence empty_check
  (Ssequence main_loop
             (Sreturn (Some (Econst_int Int.zero tint)))))))).

Definition main_input_fn : function :=
  {| fn_return := type_int32s;
     fn_callconv := cc_default;
     fn_params := [];
     fn_vars := [];
     fn_temps := [(tinfoId, tptr tinfoT); (allocId, tptr tvalue); (hCharId, tint);
                  (hAccId, tvalue); (hBlockId, tvalue); (hByteId, tvalue); (hStrId, tvalue); (hBoxedId, tbool)];
     fn_body := main_input_body |}.

Lemma main_input_fn_type : type_of_function main_input_fn = Tfunction [] type_int32s cc_default.
Proof. reflexivity. Qed.

(* The [extra] of [compile_extra_ok] *)
Definition harness_input_defs : list (ident * globdef fundef type) :=
  helper_defs ++
  [ (makeTinfoId, external "make_tinfo" make_tinfo_params (tptr tinfoT));
    (putcharId, external "putchar" putchar_params tint);
    (getcharId, external "getchar" getchar_params tint);
    (mainId, Gfun (Internal main_input_fn)) ].

Lemma harness_input_defs_ok :
  list_norepet (map fst harness_input_defs) /\
  (forall id, In id (map fst harness_input_defs) ->
              (id < 100)%positive /\ id <> gcRootsId /\ id <> isPtrId /\ id <> bodyId).
Proof.
  split.
  - vm_compute. repeat constructor; simpl; intuition discriminate.
  - intros id Hin. vm_compute in Hin.
    repeat (destruct Hin as [<- | Hin]; [vm_compute; intuition discriminate|]).
    destruct Hin.
Qed.

Definition make_harness_input_program (defs : list (ident * globdef fundef type))
  : error Clight.program :=
  make_program bodyId composites (defs ++ harness_input_defs).

(** * Observable events *)

Definition getchar_event (r : int) : event := Event_syscall "getchar" [] (EVint r).

Definition getchar_trace (l : list int) : trace := map getchar_event l.

(* The results of [getchar] for the bytes [bs] and then EOF *)
Definition in_ints (bs : list Z) : list int := (map Int.repr bs ++ [Int.mone])%list.

Definition in_trace (bs : list Z) : trace := getchar_trace (in_ints bs).

Definition getchar_results (t : trace) : list int :=
  flat_map (fun ev => match ev with
                      | Event_syscall name [] (EVint r) =>
                        if String.string_dec name "getchar" then [r] else []
                      | _ => []
                      end) t.

Lemma getchar_results_trace l : getchar_results (getchar_trace l) = l.
Proof. induction l as [|r l IH]; [reflexivity|]. simpl. rewrite IH. reflexivity. Qed.

(* The program reads at most the results [l]: the results of [getchar] in every prefix of
   the trace of [beh] are a prefix of [l] *)
Definition reads (l : list int) (beh : program_behavior) : Prop :=
  forall t, behavior_prefix t beh -> exists l', (getchar_results t ++ l')%list = l.

(** * The runtime *)

(* [runtime_spec] and [getchar], returning any [r]. *)
Record runtime_input_spec (cenv : term.ctor_env) (unboxed : term.M.t unit) (ge : genv)
       (gc_inv : heap -> mem -> block -> Z -> Prop) : Prop :=
  { rs_base : runtime_spec cenv unboxed ge gc_inv;
    rs_get : forall m, exists r, external_call getchar_ef ge [] m [getchar_event r] (Vint r) m;
    rs_get_inv : forall m t v m',
        external_call getchar_ef ge [] m t v m' ->
        exists r, t = [getchar_event r] /\ v = Vint r /\ m' = m }.

(** * Evaluation of the reader's expressions *)

Lemma eval_char_bad (ge : genv) e le m r :
  PTree.get hCharId le = Some (Vint r) ->
  eval_expr ge e le m char_bad (Val.of_bool (255 <? Int.unsigned r)%Z).
Proof.
  intros Hc. unfold char_bad.
  eapply eval_Ebinop.
  - eapply eval_Ecast; [apply eval_Etempvar, Hc|]. reflexivity.
  - apply eval_Econst_int.
  - unfold sem_binary_operation, sem_cmp. simpl.
    unfold sem_binarith. simpl. unfold sem_cast. simpl. change Archi.ptr64 with true. simpl.
    unfold Int.ltu. change (Int.unsigned (Int.repr 255)) with 255.
    destruct (zlt 255 (Int.unsigned r)), (Z.ltb_spec 255 (Int.unsigned r));
      try reflexivity; lia.
Qed.

(* A byte passes the test, EOF does not *)
Lemma char_bad_byte b : 0 <= b < 256 -> (255 <? Int.unsigned (Int.repr b))%Z = false.
Proof.
  intros Hb. assert (Int.max_unsigned = 4294967295) by reflexivity.
  rewrite Int.unsigned_repr by lia. apply Z.ltb_ge. lia.
Qed.

Lemma char_bad_eof : (255 <? Int.unsigned Int.mone)%Z = true.
Proof. reflexivity. Qed.

Lemma bool_val_of_bool b m : bool_val (Val.of_bool b) tint m = Some b.
Proof. destruct b; reflexivity. Qed.

(* The byte constant of [c] is [2 * c + 1] *)
Lemma eval_byte_word (ge : genv) e le m b :
  0 <= b < 256 ->
  PTree.get hCharId le = Some (Vint (Int.repr b)) ->
  eval_expr ge e le m byte_word (Vlong (Int64.repr (2 * b + 1))).
Proof.
  intros Hb Hc.
  assert (Hi : Int.max_unsigned = 4294967295) by reflexivity.
  assert (Hl : Int64.max_unsigned = 18446744073709551615) by reflexivity.
  assert (Hs : Int.signed (Int.repr b) = b) by (rewrite Int.signed_repr; unfold Int.min_signed, Int.max_signed; simpl; lia).
  assert (Hv : Int64.add (Int64.shl (Int64.repr b) (Int64.repr 1)) (Int64.repr 1)
                = Int64.repr (2 * b + 1)).
  { unfold Int64.shl. rewrite !Int64.unsigned_repr by lia.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    unfold Int64.add. rewrite !Int64.unsigned_repr by lia. f_equal. lia. }
  unfold byte_word.
  eapply eval_Ecast with (v1 := Vlong (Int64.repr (2 * b + 1))).
  - eapply eval_Ebinop; [| apply eval_Econst_long |].
    + eapply eval_Ebinop; [| apply eval_Econst_long |].
      * eapply eval_Ecast; [apply eval_Etempvar, Hc|]. reflexivity.
      * reflexivity.
    + rewrite <- Hv. simpl. unfold sem_add, sem_shl, sem_shift. simpl. rewrite Hs.
      unfold sem_binarith, sem_cast. simpl. change Archi.ptr64 with true. reflexivity.
  - unfold sem_cast. simpl. change Archi.ptr64 with true. reflexivity.
Qed.

(* The empty string *)
Lemma eval_acc_init (ge : genv) e le m :
  eval_expr ge e le m (const 1 tvalue) (Vlong (Int64.repr 1)).
Proof. apply eval_Econst_long. Qed.
