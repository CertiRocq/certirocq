(* C harness for [fun x => show (f x)]: [main] prints the returned bytestring with [putchar]. *)

From Stdlib Require Import ZArith.ZArith Lia Lists.List.
From Stdlib Require Strings.Byte.
From compcert Require Import lib.Coqlib lib.Integers common.AST common.Values common.Memory
     common.Events common.Globalenvs cfrontend.Ctypes cfrontend.Cop cfrontend.Clight Clightdefs.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.Common Require Import compM.
From CertiRocq.LambdaANF Require term.
From CertiRocq.Codegen Require Import LambdaANF_to_C LambdaANF_to_C_rel.

Import ListNotations.
Local Open Scope bs_scope.

Local Notation ident := AST.ident.

(* Below 100 and disjoint from the identifiers of [LambdaANF_to_C] (1 to 21). The
   helpers of [helper_defs] are 27 to 41. *)
Definition makeTinfoId : ident := 22%positive.
Definition putcharId   : ident := 23%positive.
(* The variables of [main] *)
Definition hTinfoId    : ident := 24%positive.
Definition hStrId      : ident := 25%positive.
Definition hBoxedId    : ident := 26%positive.

Definition harness_names : list (ident * string) :=
  [ (makeTinfoId, "make_tinfo"); (putcharId, "putchar");
    (hTinfoId, "ti"); (hStrId, "s"); (hBoxedId, "is_boxed") ].

(* [struct thread_info *make_tinfo(void)] of [gc_stack.h] and [int putchar(int)] *)
Definition make_tinfo_params : list type := [].
Definition make_tinfo_ty : type := Tfunction make_tinfo_params (tptr tinfoT) cc_default.
Definition putchar_params : list type := [tint].
Definition putchar_ty : type := Tfunction putchar_params tint cc_default.

Definition make_tinfo_ef : external_function := extern "make_tinfo" make_tinfo_params (tptr tinfoT).
Definition putchar_ef : external_function := extern "putchar" putchar_params tint.
Definition gc_ef : external_function := extern "garbage_collect_with_roots" gc_roots_params tvoid.
Definition is_ptr_ef : external_function := extern "certirocq_is_ptr" is_ptr_params tbool.

(* The body of a program that is compiled alone: [value body(struct thread_info *ti)] *)
Definition body_ty : type := Tfunction [tptr tinfoT] tvalue cc_default.

(* The byte [ord] is the constant [2 * ord + 1]: [(int) (((unsigned long) x) >> 1)] *)
Definition byte_of (x : expr) : expr :=
  Ecast (Ebinop Oshr (Ecast x tulong) (Econst_long (Int64.repr 1) tulong) tulong) tint.

(* ti = make_tinfo(); s = body(ti);
   while (certirocq_is_ptr(s)) { putchar(s[0] >> 1); s = s[1]; } return 0; *)
Definition main_loop : statement :=
  let s := Etempvar hStrId tvalue in
  Sloop (Ssequence (Scall (Some hBoxedId) (Evar isPtrId is_ptr_ty) [s])
        (Ssequence (Sifthenelse (Etempvar hBoxedId tbool) Sskip Sbreak)
        (Ssequence (Scall None (Evar putcharId putchar_ty) [byte_of (field s 0)])
                   (Sset hStrId (field s 1)))))
        Sskip.

Definition main_body : statement :=
  Ssequence (Scall (Some hTinfoId) (Evar makeTinfoId make_tinfo_ty) [])
  (Ssequence (Scall (Some hStrId) (Evar bodyId body_ty) [Etempvar hTinfoId (tptr tinfoT)])
  (Ssequence main_loop
             (Sreturn (Some (Econst_int Int.zero tint))))).

Definition main_fn : function :=
  {| fn_return := type_int32s;
     fn_callconv := cc_default;
     fn_params := [];
     fn_vars := [];
     fn_temps := [(hTinfoId, tptr tinfoT); (hStrId, tvalue); (hBoxedId, tbool)];
     fn_body := main_body |}.

Lemma main_fn_type : type_of_function main_fn = Tfunction [] type_int32s cc_default.
Proof. reflexivity. Qed.

(* CompCert's 64-bit runtime helpers, required by [Selection.get_helpers]; never called. *)
Definition runtime_helper (name : string) (params : list type) (res : type)
  : globdef fundef type :=
  Gfun (External (EF_runtime (String.to_string name) (signature_of_type params res cc_default))
                 params res cc_default).

Definition helper_defs : list (ident * globdef fundef type) :=
  [ (27%positive, runtime_helper "__compcert_i64_dtos" [tdouble] tlong);
    (28%positive, runtime_helper "__compcert_i64_dtou" [tdouble] tulong);
    (29%positive, runtime_helper "__compcert_i64_stod" [tlong] tdouble);
    (30%positive, runtime_helper "__compcert_i64_utod" [tulong] tdouble);
    (31%positive, runtime_helper "__compcert_i64_stof" [tlong] tfloat);
    (32%positive, runtime_helper "__compcert_i64_utof" [tulong] tfloat);
    (33%positive, runtime_helper "__compcert_i64_sdiv" [tlong; tlong] tlong);
    (34%positive, runtime_helper "__compcert_i64_udiv" [tulong; tulong] tulong);
    (35%positive, runtime_helper "__compcert_i64_smod" [tlong; tlong] tlong);
    (36%positive, runtime_helper "__compcert_i64_umod" [tulong; tulong] tulong);
    (37%positive, runtime_helper "__compcert_i64_shl" [tlong; tint] tlong);
    (38%positive, runtime_helper "__compcert_i64_shr" [tulong; tint] tulong);
    (39%positive, runtime_helper "__compcert_i64_sar" [tlong; tint] tlong);
    (40%positive, runtime_helper "__compcert_i64_umulh" [tulong; tulong] tulong);
    (41%positive, runtime_helper "__compcert_i64_smulh" [tlong; tlong] tlong) ].

Definition harness_defs : list (ident * globdef fundef type) :=
  helper_defs ++
  [ (makeTinfoId, external "make_tinfo" make_tinfo_params (tptr tinfoT));
    (putcharId, external "putchar" putchar_params tint);
    (mainId, Gfun (Internal main_fn)) ].

(* [defs] are the definitions of [translate_program] for [bodyId]; they include
   [runtime_defs]. The program has [composites], as [compile_correct] assumes. *)
Definition make_harness_program (defs : list (ident * globdef fundef type))
  : error Clight.program :=
  make_program bodyId composites (defs ++ harness_defs).

(** * Observable events *)

Definition putchar_event (b : Z) (n : int) : event :=
  Event_syscall "putchar" [EVint (Int.repr b)] (EVint n).

(* Printing the bytes [bs], where [putchar] returns [rs]. Receptiveness ([ec_receptive])
   forces the results to be arbitrary. *)
Definition putchar_trace (bs : list Z) (rs : list int) : trace :=
  map (fun '(b, n) => putchar_event b n) (combine bs rs).

Definition string_bytes (s : String.t) : list Z :=
  map (fun b => Z.of_N (Byte.to_N b)) (String.print s).

(* The collector reports that memory ran out *)
Definition oom_name : String.string := "certirocq_out_of_memory".
Definition oom_event (ev : event) : Prop := exists n, ev = Event_syscall oom_name [] (EVint n).

(* About to call an external function that emits an out-of-memory event. *)
Definition gc_oom (ge : genv) (s : Clight.state) : Prop :=
  exists ef tys ty cc args k m,
    s = Callstate (External ef tys ty cc) args k m /\
    (exists t v m', external_call ef ge args m t v m') /\
    (forall t v m', external_call ef ge args m t v m' -> exists ev, t = [ev] /\ oom_event ev).

(** * The runtime *)

(* Assumed behaviour of the external functions; each has an [extcall_properties] model. *)
Record runtime_spec (cenv : term.ctor_env) (unboxed : term.M.t unit) (ge : genv) (gc_inv : heap -> mem -> block -> Z -> Prop)
  : Prop :=
  { rs_gc : collector_ok cenv unboxed ge gc_inv (gc_oom ge);
    rs_isptr : is_ptr_spec ge;
    rs_init : forall m0, exists tb tofs h m,
        external_call make_tinfo_ef ge [] m0 E0 (Vptr tb (Ptrofs.repr tofs)) m /\
        tinfo_ok cenv unboxed ge gc_inv h [] m tb tofs;
    rs_put : forall b m, exists n,
        external_call putchar_ef ge [Vint (Int.repr b)] m [putchar_event b n] (Vint n) m;
    rs_put_inv : forall b m t v m',
        external_call putchar_ef ge [Vint (Int.repr b)] m t v m' ->
        exists n, t = [putchar_event b n] /\ v = Vint n /\ m' = m }.

(** * The byte of a character *)

(* [byte_of] on the word [2 * ord + 1] of a byte constant gives [ord] *)
Lemma byte_of_value (ord : Z) (m : mem) :
  0 <= ord < 256 ->
  sem_cast (Vlong (Int64.repr (2 * ord + 1))) tvalue tulong m = Some (Vlong (Int64.repr (2 * ord + 1))) /\
  sem_shr (Vlong (Int64.repr (2 * ord + 1))) tulong (Vlong (Int64.repr 1)) tulong = Some (Vlong (Int64.repr ord)) /\
  sem_cast (Vlong (Int64.repr ord)) tulong tint m = Some (Vint (Int.repr ord)).
Proof.
  intros Hord.
  assert (Hm : Int64.max_unsigned = 18446744073709551615) by reflexivity.
  assert (Hshr : Int64.shru (Int64.repr (2 * ord + 1)) (Int64.repr 1) = Int64.repr ord).
  { unfold Int64.shru. f_equal.
    rewrite Int64.unsigned_repr by lia.
    change (Int64.unsigned (Int64.repr 1)) with 1.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
    rewrite Z.add_comm, Z.mul_comm, Z.div_add by lia. reflexivity. }
  remember (2 * ord + 1) as x eqn:Ex.
  split; [reflexivity|]. split.
  - unfold sem_shr, sem_shift. simpl. rewrite Hshr. reflexivity.
  - unfold sem_cast. simpl.
    rewrite Int64.unsigned_repr by lia. reflexivity.
Qed.

(* [field x i] loads the word [i] of the block that [x] points to *)
Lemma eval_field (ge : genv) e le m x b ofs i w :
  typeof x = tvalue ->
  eval_expr ge e le m x (Vptr b ofs) ->
  Mem.loadv Mptr m (Vptr b (Ptrofs.add ofs (Ptrofs.repr (8 * i)))) = Some w ->
  eval_expr ge e le m (field x i) w.
Proof.
  intros Hty Hx Hload.
  assert (Hoff : Ptrofs.mul (Ptrofs.repr (sizeof ge tvalue)) (Ptrofs.of_int64 (Int64.repr i))
                 = Ptrofs.repr (8 * i)).
  { change (sizeof ge tvalue) with 8. unfold Ptrofs.of_int64, Ptrofs.mul.
    apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_mult.
    - apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
    - eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
      unfold Ptrofs.eqm. change Ptrofs.modulus with Int64.modulus.
      apply Int64.eqm_sym, Int64.eqm_unsigned_repr. }
  unfold field, index, const, tintnat. change Archi.ptr64 with true. cbv iota.
  eapply eval_Elvalue.
  - eapply eval_Ederef. eapply eval_Ebinop.
    + eapply eval_Ecast; [exact Hx|]. rewrite Hty. reflexivity.
    + apply eval_Econst_long.
    + simpl. unfold sem_add. simpl. unfold sem_add_ptr_long.
      match goal with |- context [Ptrofs.mul ?a ?c] =>
        change (Ptrofs.mul a c) with
          (Ptrofs.mul (Ptrofs.repr (sizeof ge tvalue)) (Ptrofs.of_int64 (Int64.repr i))) end.
      rewrite Hoff. reflexivity.
  - eapply deref_loc_value; [reflexivity|exact Hload].
Qed.

(* [byte_of a] is [ord] when [a] is the byte constant of [ord] *)
Lemma eval_byte_of (ge : genv) e le m a ord :
  0 <= ord < 256 ->
  typeof a = tvalue ->
  eval_expr ge e le m a (Vlong (Int64.repr (2 * ord + 1))) ->
  eval_expr ge e le m (byte_of a) (Vint (Int.repr ord)).
Proof.
  intros Hord Hty Ha.
  destruct (byte_of_value ord m Hord) as (H1 & H2 & H3).
  eapply eval_Ecast; [|exact H3].
  eapply eval_Ebinop; [| apply eval_Econst_long | exact H2].
  eapply eval_Ecast; [exact Ha|]. rewrite Hty. exact H1.
Qed.
