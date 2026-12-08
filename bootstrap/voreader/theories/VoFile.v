(** * The container format of .vo files

    See lib/objFile.ml in Rocq: a .vo file is

    - a header: the magic number "Coq!" (4 bytes), the version of the format (4 bytes),
      and the position of the summary of the segments (8 bytes);
    - the segments: each is a marshalled value followed by its MD5 digest;
    - the summary: the number of segments (4 bytes), then for each its name (length on
      4 bytes, then the bytes), its position and its length without the digest (8 bytes
      each), and its digest (16 bytes).

    All integers are big-endian. The digests are read but not checked: they protect
    against corruption, not against forgery. *)

From Stdlib Require Import Bool ZArith List Uint63 PrimString.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal.
Import ListNotations.

Local Open Scope uint63_scope.

Definition vo_magic : int := 0x436F7121.

(** The version of the format of Rocq 9.1 (Coq_config.vo_version) *)
Definition vo_version : int := 90100.

Record segment := mkSegment {
  seg_name : string;
  seg_pos : int;
  seg_len : int;
  seg_hash : string }.

Definition read_segment_summary (c : cursor) : option (segment * cursor) :=
  match read_be 4 0 c with None => None | Some (nlen, c) =>
  match take nlen c with None => None | Some (name, c) =>
  match read_u64 c with None => None | Some (pos, c) =>
  match read_u64 c with None => None | Some (len, c) =>
  match take 16 c with None => None | Some (hash, c) =>
    Some (mkSegment name pos len hash, c) end end end end end.

Fixpoint read_summaries (k : nat) (c : cursor) : option (list segment) :=
  match k with
  | O => Some []
  | S k =>
    match read_segment_summary c with
    | None => None
    | Some (s, c) =>
      match read_summaries k c with
      | None => None
      | Some l => Some (s :: l)
      end
    end
  end.

(** The version and the segments of a .vo file, given its whole contents *)
Definition read_vo (file : cursor) : option (int * list segment) :=
  match read_be 4 0 file with None => None | Some (magic, c) =>
  if negb (magic =? vo_magic) then None else
  match read_be 4 0 c with None => None | Some (version, c) =>
  match read_u64 c with None => None | Some (spos, _) =>
  match split spos file with None => None | Some (_, c) =>
  match read_be 4 0 c with None => None | Some (nseg, c) =>
  (* there are a handful of segments: the conversion to [nat] is cheap *)
  if 256 <? nseg then None else
  match read_summaries (Z.to_nat (to_Z nseg)) c with None => None | Some segs =>
    Some (version, segs) end end end end end end.

(** The bytes of a segment, without its digest *)
Definition segment_body (file : cursor) (s : segment) : option cursor :=
  match split (seg_pos s) file with None => None | Some (_, c) =>
  match split (seg_len s) c with None => None | Some (body, _) =>
    Some body end end.

Fixpoint find_segment (name : string) (segs : list segment) : option segment :=
  match segs with
  | [] => None
  | s :: segs => if match PrimString.compare (seg_name s) name with Eq => true | _ => false end then Some s else find_segment name segs
  end.

(** The marshalled value of a segment *)
Definition read_segment (file : cursor) (s : segment) : option (data * heap * int) :=
  match segment_body file s with
  | None => None
  | Some body => parse body
  end.

(** ** Loops over primitive integers *)

Section Loop.
  Context {A : Type} (n : int) (f : A -> int -> A).

  Definition loop_step (s : int * A) : (int * A) + A :=
    let '(i, a) := s in
    if i <? n then inl (i + 1, f a i) else inr a.

  Definition loop_measure (s : int * A) : nat := Z.to_nat (to_Z n - to_Z (fst s)).

  Lemma loop_step_decreases s s' : loop_step s = inl s' -> (loop_measure s' < loop_measure s)%nat.
  Proof.
    destruct s as [i a]. unfold loop_step. destruct (ltbP i n) as [H|H]; [|discriminate].
    intros E; injection E as <-. unfold loop_measure; simpl.
    pose proof (to_Z_bounded i); pose proof (to_Z_bounded n).
    rewrite add_spec, Z.mod_small; change (to_Z 1) with 1%Z; Lia.lia.
  Qed.

  (** [f (... (f a 0) ...) (n - 1)] *)
  Definition fold_int (a : A) : A := run loop_step loop_measure loop_step_decreases (0, a).

End Loop.

(** ** A digest of a heap, to compare the parser with Rocq's [Analyze.parse] *)

Definition mix (h x : int) : int := h * 31 + x.

Definition digest_data (h : int) (d : data) : int :=
  match d with
  | DInt i => mix (mix h 1) i
  | DPtr p => mix (mix h 2) p
  | DAtom t => mix (mix h 3) t
  end.

Definition digest_string (h : int) (s : string) : int :=
  fold_int (PrimString.length s) (fun h i => mix h (PrimString.get s i)) h.

(** The length of a string given by its chunks *)
Definition chunks_length (ss : list string) : int :=
  fold_left (fun n s => n + PrimString.length s) ss 0.

Definition digest_obj (h : int) (o : option hobj) : int :=
  match o with
  | None => mix h 0
  | Some (OBlock tag fs) =>
    fold_left digest_data fs (mix (mix (mix h 4) tag) (of_Z (Z.of_nat (List.length fs))))
  | Some (OString ss) => fold_left digest_string ss (mix (mix h 5) (chunks_length ss))
  | Some (ODouble _) => mix h 6
  | Some (OInt64 _) => mix h 7
  end.

(** The digest of the objects [0 .. n - 1] of [h], and of the root *)
Definition digest (root : data) (h : heap) (n : int) : int :=
  digest_data (fold_int n (fun acc i => digest_obj acc (get h i)) 0) root.
