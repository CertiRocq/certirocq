(** * The writer of .vo files

    The inverse of [read_vo] (VoFile.v): [write_vo version segs] is the .vo file of the
    segments [segs], each given by its name, its bytes (a marshalled value, as
    [MarshalWrite.write] writes it) and its digest, laid out as Rocq's lib/objFile.ml
    does: the header, the segments each followed by its digest, then the summary, in
    the order of the names. The digests are written as they are given: the writer does
    not compute them.

    [rewrite_vo] writes back the segments of a .vo file that the parser reads, to
    compare with the file ([first_diff]). Correctness: VoWriteCorrect.v. *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Run IntMap Cursor Marshal VoFile MarshalWrite.
Import ListNotations.

(** ** The writer *)

Section Writer.
  Local Open Scope uint63_scope.

  (** A segment to write: its name, its bytes and its digest (16 bytes) *)
  Record vo_segment := VoSegment { vs_name : string; vs_body : list string; vs_hash : string }.

  (** The summaries of the segments, from the position [pos] *)
  Fixpoint layout (pos : int) (segs : list vo_segment) : list segment :=
    match segs with
    | [] => []
    | s :: segs =>
      let len := chunks_length (vs_body s) in
      mkSegment (vs_name s) pos len (vs_hash s) :: layout (pos + len + 16) segs
    end.

  (** The position after the segments *)
  Fixpoint segments_end (pos : int) (segs : list vo_segment) : int :=
    match segs with
    | [] => pos
    | s :: segs => segments_end (pos + chunks_length (vs_body s) + 16) segs
    end.

  Definition segments_chunks (segs : list vo_segment) : list string :=
    flat_map (fun s => vs_body s ++ [vs_hash s]) segs.

  Definition summary_chunks (s : segment) : list string :=
    [of_list (be_bytes 4 (PrimString.length (seg_name s))); seg_name s;
     of_list (be_bytes 8 (seg_pos s) ++ be_bytes 8 (seg_len s)); seg_hash s].

  (** An insertion sort: there are a handful of segments *)
  Fixpoint insert_by {A} (le : A -> A -> bool) (x : A) (l : list A) : list A :=
    match l with
    | [] => [x]
    | y :: l' => if le x y then x :: l else y :: insert_by le x l'
    end.

  Definition sort_by {A} (le : A -> A -> bool) (l : list A) : list A :=
    fold_right (insert_by le) [] l.

  (** Rocq writes the summary in the order of the names (a [CString.Map]) *)
  Definition name_le (s s' : segment) : bool :=
    match PrimString.compare (seg_name s) (seg_name s') with Gt => false | _ => true end.

  (** The header: the magic number, the version and the position of the summary. It is 16
      bytes long: the segments start at 16. *)
  Definition vo_header (version spos : int) : list char63 :=
    be_bytes 4 vo_magic ++ be_bytes 4 version ++ be_bytes 8 spos.

  Definition write_vo (version : int) (segs : list vo_segment) : list string :=
    of_list (vo_header version (segments_end 16 segs)) ::
    segments_chunks segs ++
    of_list (be_bytes 4 (len_int segs)) ::
    flat_map summary_chunks (sort_by name_le (layout 16 segs)).

End Writer.

Local Open Scope uint63_scope.

(** ** Writing back a .vo file *)

(** The segments of [file], parsed and written back, with their digests *)
Definition rewrite_segment (file : cursor) (s : segment) : option vo_segment :=
  match read_segment file s with
  | None => None
  | Some (root, h, n) =>
    match write h root n with
    | None => None
    | Some body => Some (VoSegment (seg_name s) body (seg_hash s))
    end
  end.

Fixpoint rewrite_segments (file : cursor) (segs : list segment) : option (list vo_segment) :=
  match segs with
  | [] => Some []
  | s :: segs =>
    match rewrite_segment file s, rewrite_segments file segs with
    | Some v, Some vs => Some (v :: vs)
    | _, _ => None
    end
  end.

(** The segments are written in the order of their positions in [file] *)
Definition pos_le (s s' : segment) : bool := seg_pos s <=? seg_pos s'.

Definition rewrite_vo (file : cursor) : option (list string) :=
  match read_vo file with
  | None => None
  | Some (version, segs) =>
    match rewrite_segments file (sort_by pos_le segs) with
    | None => None
    | Some vs => Some (write_vo version vs)
    end
  end.

(** ** Comparing bytes *)

Definition diff_step (s : cursor * cursor * int) : (cursor * cursor * int) + option int :=
  let '(c1, c2, i) := s in
  match next c1, next c2 with
  | None, None => inr None
  | Some (b1, c1), Some (b2, c2) => if b1 =? b2 then inl (c1, c2, i + 1) else inr (Some i)
  | _, _ => inr (Some i)
  end.

Definition diff_measure (s : cursor * cursor * int) : nat :=
  let '(c1, _, _) := s in List.length (view c1).

Lemma diff_step_decreases s s' : diff_step s = inl s' -> (diff_measure s' < diff_measure s)%nat.
Proof.
  destruct s as [[c1 c2] i]. unfold diff_step.
  destruct (next c1) as [[b1 c1']|] eqn:N1; destruct (next c2) as [[b2 c2']|];
    try discriminate.
  destruct (b1 =? b2); [|discriminate]. intros E; injection E as <-.
  exact (next_length _ _ _ N1).
Qed.

(** The offset of the first byte where [c1] and [c2] differ, if they do *)
Definition first_diff (c1 c2 : cursor) : option int :=
  run diff_step diff_measure diff_step_decreases (c1, c2, 0).
