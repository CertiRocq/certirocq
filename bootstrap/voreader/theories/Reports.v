(* The reports of the .vo reader (the program programs/voreader.v, and the subcommand
   check vo of the certirocq command, through the plugin of the reader), as lines of
   text, for a function [read_file] that reads the chunks of a file:
   - [FILE.vo]: for each segment of the file, the number of objects of its marshalled
     value, a digest of it and the segments whose schema it is valid for, to compare
     with analyze.ml and validate.ml of Rocq (see run.sh); then the failures to decode
     the opaque proofs and the library, and with -h their hashes, to compare with those
     of Rocq's kernel (ref/refterms.ml); with -v, also those of each proof and of each
     field of the library;
   - [-t A.vo ... Z.vo]: the translation of the libraries to MetaRocq, each in the
     environment of those before it, and the hashes of each declaration of the last
     one (AstHash.v), to compare with MetaRocq's quotation (ref/quoteref.sh);
   - [-d FILE.vo]: the logical names of the dependencies of the library;
   - [-w FILE.vo]: the file written back from what the parser reads (VoWrite.v), compared
     with the file in memory: each segment, then the whole file, is identical or differs
     from a byte on;
   - [-w FILE.vo -o OUT]: the file written back, written to the file OUT by a function
     [write_file], to compare with FILE.vo outside (cmp). *)

From Stdlib Require Import ZArith List Uint63 PrimString.
From CertiRocq.VoReader Require Import IntMap Cursor Marshal VoFile VoWrite Schema Schemas Kernel Decode
  Hashes.
From CertiRocq.VoReader Require Translate Library Libraries AstHash.
From MetaRocq.Utils Require bytestring.
Import ListNotations.

Local Open Scope uint63_scope.
Local Open Scope pstring_scope.

Fixpoint digits_aux (base : int) (fuel : nat) (i : int) (acc : string) : string :=
  match fuel with
  | O => acc
  | S fuel =>
    let d := PrimInt63.mod i base in
    let c := if d <? 10 then 48 + d else 87 + d in
    let acc := cat (make 1 c) acc in
    let i := i / base in
    if i =? 0 then acc else digits_aux base fuel i acc
  end.

Definition dec (i : int) : string := digits_aux 10 20 i "".
Definition hex (i : int) : string := digits_aux 16 16 i "".

Local Notation "a ++ b" := (cat a b) : pstring_scope.

(* The segments whose schema the value is valid for: validating against the schemas of
   the other segments tests the rejection of invalid values. *)
Fixpoint validity (root : data) (h : heap) (n : int) (l : list (string * int)) : string :=
  match l with
  | [] => ""
  | (name, v) :: l =>
    let rest := validity root h n l in
    match validate (get schema_table) nschemas (get h) n v root with
    | Valid => " " ++ name ++ rest
    | Invalid _ _ => rest
    end
  end.

Definition report_segment (file : cursor) (s : segment) : string :=
  match read_segment file s with
  | None => seg_name s ++ ": cannot be parsed"
  | Some (root, h, n) =>
    seg_name s ++ ": " ++ dec n ++ " objects, digest " ++ hex (digest root h n)
    ++ ", valid as" ++ validity root h n segment_schemas
  end.

Definition report_segments (file : cursor) (l : list segment) : list string :=
  map (report_segment file) l.

(* The hash of each opaque proof (with an option -v) *)
Fixpoint report_opaques (i : int) (t : opaque_table) : list string :=
  match t with
  | [] => []
  | o :: t =>
    let hh := match o with None => 0 | Some (c, u) => hdelayed (hc 1 c) u end in
    (dec i ++ ": " ++ hex hh) :: report_opaques (i + 1) t
  end.

(* Without [hashes], only the failures are reported *)
Definition report_terms (hashes verbose : bool) (file : cursor) (segs : list segment) :
  list string :=
  match find_segment "opaques" segs with
  | None => ["opaques terms: no segment"]
  | Some s =>
    match read_segment file s with
    | None => ["opaques terms: cannot be parsed"]
    | Some (root, h, n) =>
      match dec_opaque_table h (heap_fuel n) root empty_memo with
      | None => ["opaques terms: cannot be decoded"]
      | Some (t, _) =>
        if hashes then
          List.app (if verbose then report_opaques 0 t else [])
            ["opaques terms: " ++ hex (hopaques t)]
        else []
      end
    end
  end.

(* The hash of each field of the structure of the library (with an option -v) *)
Fixpoint report_fields (s : structure_body) : list string :=
  match s with
  | [] => []
  | (l, b) :: s => (l ++ ": " ++ hex (hsfb 0 b)) :: report_fields s
  end.

Definition report_library (hashes verbose : bool) (file : cursor) (segs : list segment) :
  list string :=
  match find_segment "library" segs with
  | None => ["library: no segment"]
  | Some s =>
    match read_segment file s with
    | None => ["library: cannot be parsed"]
    | Some (root, h, n) =>
      match dec_library h (heap_fuel n) root empty_memo with
      | None => ["library: cannot be decoded"]
      | Some (c, _) =>
        if hashes then
          let fields :=
            match comp_mod c with
            | ModBody _ (NoFunctor s) _ _ _ => if verbose then report_fields s else []
            | _ => []
            end in
          List.app fields ["library: " ++ hex (hlibrary c)]
        else []
      end
    end
  end.

(** The translation to MetaRocq: the hash of each declaration of the library (with an
    option -t), to compare with MetaRocq's quotation (see ref/quoteref.sh) *)

Fixpoint ps_of_bs (s : bytestring.String.t) : string :=
  match s with
  | bytestring.String.EmptyString => ""
  | bytestring.String.String b s =>
    make 1 (Uint63.of_Z (Z.of_N (Byte.to_N b))) ++ ps_of_bs s
  end.

Definition is_option (o s : string) : bool :=
  match PrimString.compare o s with Datatypes.Eq => true | _ => false end.

(* The logical names of the dependencies of a library *)
Definition logical_name (dp : dirpath) : string :=
  match rev dp with
  | [] => ""
  | x :: dp => fold_left (fun s x => s ++ "." ++ x) dp x
  end.

(* Whether the bytes of [c1] are those of [c2] *)
Definition compare_line (c1 c2 : cursor) : string :=
  match first_diff c1 c2 with
  | None => "identical"
  | Some i => "differs at byte " ++ dec i
  end.

Definition report_rewritten_segment (file : cursor) (s : segment) : string :=
  seg_name s ++ ": " ++
  match rewrite_segment file s, segment_body file s with
  | Some v, Some body => compare_line (of_chunks (vs_body v)) body
  | _, _ => "cannot be rewritten"
  end.

Definition report_rewrite (path : string) (file : cursor) : list string :=
  match read_vo file with
  | None => [path ++ ": not a .vo file"]
  | Some (_, segs) =>
    List.app (map (report_rewritten_segment file) segs)
      [path ++ ": " ++
       match rewrite_vo file with
       | None => "cannot be rewritten"
       | Some out => compare_line (of_chunks out) file
       end]
  end.

Section Reports.

Variable read_file : string -> list string.
(* [write_file path chunks] writes [chunks] to the file [path]: [[]] if it succeeds,
   otherwise the message of the error *)
Variable write_file : string -> list string -> list string.

(* The library and the table of opaque proofs of a .vo file *)
Definition read_library : string -> option (compiled_library * opaque_table) :=
  Libraries.parse read_file true.

(* The translation of the libraries of the files [paths], each in the environment of
   those before it: the hash of each declaration of the last one *)
Fixpoint report_translation (e : Library.env) (paths : list string) : list string :=
  match paths with
  | [] => []
  | path :: paths =>
    match read_library path with
    | None => [path ++ ": cannot be read"]
    | Some (c, t) =>
      let e' := Library.add_library c t e in
      match paths with
      | [] =>
        let n := List.length (Library.env_declarations e) in
        let decls := Library.env_declarations e' in
        map (fun '(kn, d) => ps_of_bs (AstHash.decl_line kn d))
          (firstn (List.length decls - n) decls)
      | _ => report_translation e' paths
      end
    end
  end.

Definition report_deps (path : string) : list string :=
  match read_library path with
  | None => [path ++ ": cannot be read"]
  | Some (c, _) => map (fun '(dp, _) => logical_name dp) (comp_deps c)
  end.

(* The file written back, written to [out] *)
Definition report_write (path out : string) (file : cursor) : list string :=
  [path ++ ": " ++
   match rewrite_vo file with
   | None => "cannot be rewritten"
   | Some chunks =>
     match write_file out chunks with
     | [] => "written to " ++ out
     | e :: _ => "cannot write " ++ out ++ ": " ++ e
     end
   end].

(** The lines of the report of the arguments [args] (see the top of this file) *)
Definition run (args : list string) : list string :=
  match args with
  | o :: paths =>
    if is_option o "-t" then report_translation Library.empty_env paths else
    if is_option o "-d" then match paths with [path] => report_deps path | _ => [] end else
    if is_option o "-w" then
      match paths with
      | [path] => report_rewrite path (of_chunks (read_file path))
      | [path; o; out] =>
        if is_option o "-o" then report_write path out (of_chunks (read_file path)) else []
      | _ => []
      end else
    let path := o in
    let opts := paths in
    let file := of_chunks (read_file path) in
    match read_vo file with
    | None => [path ++ ": not a .vo file"]
    | Some (version, segs) =>
      let verbose := existsb (fun o => is_option o "-v") opts in
      let hashes := orb verbose (existsb (fun o => is_option o "-h") opts) in
      ("version " ++ dec version)
        :: List.app (report_segments file segs)
             (List.app (report_terms hashes verbose file segs)
                (report_library hashes verbose file segs))
    end
  | _ => ["usage: voreader FILE.vo [-h | -v] | voreader -t FILE.vo ... | voreader -d FILE.vo | voreader -w FILE.vo [-o OUT]"]
  end.

End Reports.
