(** * Reading libraries

    The libraries of .vo files, read by a function [read_file] that gives the contents
    of a file, in chunks (the empty list when the file cannot be read, which is then
    not a .vo file):
    - [parse]: the library of a file and its table of opaque proofs;
    - [locate]: the files that a library can be in, from a load path;
    - [load]: the environment of a library and of its dependencies, as Rocq requires
      them: each one once, after its own dependencies. *)

From Stdlib Require Import List Uint63 PrimString.
From CertiRocq.VoReader Require Import Cursor VoFile Kernel Decode.
From CertiRocq.VoReader Require Run Translate Library.
Import ListNotations.

Local Open Scope pstring_scope.

(** A load path maps logical directories to physical ones, as Rocq's -Q and -R
    options: every directory of a -R or -Q has an entry. As Rocq's, dirpaths are
    reversed (Corelib.Init.Logic is ["Logic"; "Init"; "Corelib"]). *)
Definition loadpath := list (dirpath * string).

Section Read.
  Variable read_file : string -> list string.

  (** Whether the opaque proofs are read. MetaRocq's quotation does not quote them
      unless asked (bypass_qed): the compiler and the evaluator do without them, and
      only the checker needs them. Without them, the table of opaque proofs of each
      library is empty, and the opaque constants have no bodies. *)
  Variable with_opaques : bool.

  (** The library of the file [path] and its table of opaque proofs *)
  Definition parse (path : string) : option (compiled_library * opaque_table) :=
    let file := of_chunks (read_file path) in
    match read_vo file with
    | None => None
    | Some (_, segs) =>
      let opaques :=
        if negb with_opaques then Some [] else
        match find_segment "opaques" segs with
        | None => Some []
        | Some s =>
          match read_segment file s with
          | None => None
          | Some (root, h, n) => option_map fst (dec_opaque_table h (heap_fuel n) root empty_memo)
          end
        end in
      match find_segment "library" segs, opaques with
      | Some s, Some t =>
        match read_segment file s with
        | None => None
        | Some (root, h, n) =>
          match dec_library h (heap_fuel n) root empty_memo with
          | None => None
          | Some (c, _) => Some (c, t)
          end
        end
      | _, _ => None
      end
    end.

  (** The files that the library [dp] can be in: [D/X.vo] for each directory [D] of
      the load path whose logical name is that of [dp] without its last component
      [X], in the order of the load path *)
  Definition locate (lp : loadpath) (dp : dirpath) : list string :=
    match dp with
    | [] => []
    | x :: ldp =>
      map (fun '((_, dir) : dirpath * string) => cat dir (cat "/" (cat x ".vo")))
        (filter (fun '((l, _) : dirpath * string) => Translate.dirpath_eqb l ldp) lp)
    end.

  (** The library [dp], from the first of its files that holds one *)
  Fixpoint parse_first (paths : list string) : option (compiled_library * opaque_table) :=
    match paths with
    | [] => None
    | path :: paths =>
      match parse path with
      | Some r => Some r
      | None => parse_first paths
      end
    end.

  Definition read_library (lp : loadpath) (dp : dirpath)
    : option (compiled_library * opaque_table) :=
    parse_first (locate lp dp).

  (** [load_rec fuel lp (dp, (seen, e))] adds to [e] the library [dp] and those of its
      dependencies that are not in [seen] (the libraries of [e]), each after its own
      dependencies, as Rocq requires them. It fails with the library that cannot be
      read, or with [dp] if its dependencies go deeper than [fuel]. *)
  Definition load_rec (fuel : int) (lp : loadpath)
    : dirpath * (list dirpath * Library.env) -> (list dirpath * Library.env) + dirpath :=
    Run.ifix (fun '(dp, _) => inr dp) (fun load_rec '(dp, st) =>
      if existsb (Translate.dirpath_eqb dp) (fst st) then inl st else
      match read_library lp dp with
      | None => inr dp
      | Some (c, t) =>
        let deps :=
          fold_left (fun acc '(dp', _) =>
            match acc with
            | inl st => load_rec (dp', st)
            | inr _ => acc
            end) (comp_deps c) (inl st) in
        match deps with
        | inr d => inr d
        | inl (seen, e) => inl (dp :: seen, Library.add_library c t e)
        end
      end) fuel.

  (** The depth of the dependencies: Rocq's chains of libraries are much shorter *)
  Definition load_fuel : int := 4096%uint63.

  (** The environment of the library [dp] and of its dependencies, or the library
      that cannot be read *)
  Definition load (lp : loadpath) (dp : dirpath) : Library.env + dirpath :=
    match load_rec load_fuel lp (dp, ([], Library.empty_env)) with
    | inl (_, e) => inl e
    | inr d => inr d
    end.
End Read.
