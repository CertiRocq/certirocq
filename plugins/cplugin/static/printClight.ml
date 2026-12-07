(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

(** Pretty-printer for Clight *)

open Format
open Camlrocq
open PrintAST
open Ctypes
open Cop
open PrintCsyntax
open Clight

(* Naming temporaries.
   Some temporaries are obtained by lifting variables in SimplLocals.
   For these we use a meaningful name "$var", as found in the table of
   atoms.  Other temporaries are generated during SimplExpr, and are
   not in the table of atoms.  We print them as "$NNN" (a unique
   integer).

   The names come from Rocq binders, which may be in UTF-8 ("Γ", "π1").
   gcc and clang accept such identifiers, CompCert does not: each byte
   that is not an ASCII letter, digit or underscore is printed as "_uXX",
   its value in hexadecimal. *)

let c_ident_of_name s =
  let is_ident_char = function
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true
    | _ -> false in
  if String.for_all is_ident_char s then s
  else begin
    let b = Buffer.create (String.length s + 8) in
    String.iter (fun c ->
        if is_ident_char c then Buffer.add_char b c
        else Printf.bprintf b "_u%02x" (Char.code c)) s;
    Buffer.contents b
  end

let temp_name (id: AST.ident) =
  try
    "$" ^ c_ident_of_name (Hashtbl.find string_of_atom (P.to_int id))
  with Not_found ->
    Printf.sprintf "$%d" (P.to_int id)

(* Declarator (identifier + type) -- reuse from PrintCsyntax *)

(* Precedences and associativity (H&S section 7.2) *)

let precedence = function
  | Evar _ -> (16, NA)
  | Etempvar _ -> (16, NA)
  | Ederef _ -> (15, RtoL)
  | Efield _ -> (16, LtoR)
  | Econst_int _ -> (16, NA)
  | Econst_float _ -> (16, NA)
  | Econst_single _ -> (16, NA)
  | Econst_long _ -> (16, NA)
  | Esizeof _ -> (15, RtoL)
  | Ealignof _ -> (15, RtoL)
  | Eunop _ -> (15, RtoL)
  | Eaddrof _ -> (15, RtoL)
  | Ecast _ -> (14, RtoL)
  | Ebinop((Omul|Odiv|Omod), _, _, _) -> (13, LtoR)
  | Ebinop((Oadd|Osub), _, _, _) -> (12, LtoR)
  | Ebinop((Oshl|Oshr), _, _, _) -> (11, LtoR)
  | Ebinop((Olt|Ogt|Ole|Oge), _, _, _) -> (10, LtoR)
  | Ebinop((Oeq|Cop.One), _, _, _) -> (9, LtoR)
  | Ebinop(Oand, _, _, _) -> (8, LtoR)
  | Ebinop(Oxor, _, _, _) -> (7, LtoR)
  | Ebinop(Oor, _, _, _) -> (6, LtoR)

(* Expressions *)

(* A C floating-point literal for [f]: C reads "8" and "-0" as integers
   (the latter as +0.), and has no literals for the infinities and NaNs:
   those are math.h's INFINITY and NAN. *)
let float_literal f suffix =
  match Float.classify_float f with
  | FP_nan -> "NAN"
  | FP_infinite -> if f > 0. then "INFINITY" else "(-INFINITY)"
  | _ ->
    let s = Printf.sprintf "%.17g" f in
    let s =
      if String.contains s '.' || String.contains s 'e' then s else s ^ ".0" in
    if Float.sign_bit f then "(" ^ s ^ suffix ^ ")" else s ^ suffix

let rec expr p (prec, e) =
  let (prec', assoc) = precedence e in
  let (prec1, prec2) =
    if assoc = LtoR
    then (prec', prec' + 1)
    else (prec' + 1, prec') in
  if prec' < prec
  then fprintf p "@[<hov 2>("
  else fprintf p "@[<hov 2>";
  begin match e with
  | Evar(id, _) ->
      fprintf p "%s" (extern_atom id)
  | Etempvar(id, _) ->
      fprintf p "%s" (temp_name id)
  | Ederef(a1, _) ->
      fprintf p "*%a" expr (prec', a1)
  | Efield(a1, f, _) ->
      fprintf p "%a.%s" expr (prec', a1) (extern_atom f)
  | Econst_int(n, Tint(I32, Unsigned, _)) ->
      fprintf p "%luU" (camlint_of_coqint n)
  | Econst_int(n, _) ->
      fprintf p "%ld" (camlint_of_coqint n)
  | Econst_float(f, _) ->
      fprintf p "%s" (float_literal (camlfloat_of_coqfloat f) "")
  | Econst_single(f, _) ->
      fprintf p "%s" (float_literal (camlfloat_of_coqfloat32 f) "f")
  | Econst_long(n, Tlong(Unsigned, _)) ->
      fprintf p "%LuLLU" (camlint64_of_coqint n)
  | Econst_long(n, _) ->
      fprintf p "%LdLL" (camlint64_of_coqint n)
  | Eunop(Oabsfloat, a1, _) ->
      fprintf p "__builtin_fabs(%a)" expr (2, a1)
  | Eunop(op, a1, _) ->
      fprintf p "%s%a" (name_unop op) expr (prec', a1)
  | Eaddrof(a1, _) ->
      fprintf p "&%a" expr (prec', a1)
  | Ebinop(op, a1, a2, _) ->
      fprintf p "%a@ %s %a"
                 expr (prec1, a1) (name_binop op) expr (prec2, a2)
  | Ecast(a1, ty) ->
      fprintf p "(%s) %a" (name_type ty) expr (prec', a1)
  | Esizeof(ty, _) ->
      fprintf p "sizeof(%s)" (name_type ty)
  | Ealignof(ty, _) ->
      fprintf p "__alignof__(%s)" (name_type ty)
  end;
  if prec' < prec then fprintf p ")@]" else fprintf p "@]"

let print_expr p e = expr p (0, e)

let rec print_expr_list p (first, rl) =
  match rl with
  | [] -> ()
  | r :: rl ->
      if not first then fprintf p ",@ ";
      expr p (2, r);
      print_expr_list p (false, rl)

(* Sharing the bodies of the cases of a switch.

   The cases of a switch often have the same body up to the names of the
   temporaries they assign: in the table of MetaRocq's ByteCompare.compare,
   256 x 256 cases are [$y_N = 3LL; return $y_N;] for three constants only.
   Such cases are printed once, with all their labels ([case 3: case 5: ...]),
   when no case of the switch falls through into the next one (each ends in
   a jump), so that their order does not matter.

   Two cases are the same when they are equal once the temporaries they assign
   are renamed in the order of their first assignment. Only the temporaries
   assigned once in the whole function are renamed: those are the variables of
   LambdaANF, which the case reads after it assigns them. The others ($alloc...)
   must have the same names. *)

(* The number of assignments of each temporary in the function being printed *)
let assignments : (int, int) Hashtbl.t = Hashtbl.create 64

let rec count_assignments = function
  | Sset (id, _) | Scall (Some id, _, _) | Sbuiltin (Some id, _, _, _) ->
      let k = P.to_int id in
      Hashtbl.replace assignments k
        (1 + Stdlib.Option.value ~default:0 (Hashtbl.find_opt assignments k))
  | Ssequence (s1, s2) | Sifthenelse (_, s1, s2) | Sloop (s1, s2) ->
      count_assignments s1; count_assignments s2
  | Sswitch (_, ls) -> count_assignments_ls ls
  | Slabel (_, s) -> count_assignments s
  | _ -> ()
and count_assignments_ls = function
  | LSnil -> ()
  | LScons (_, s, ls) -> count_assignments s; count_assignments_ls ls

let rec pos_of_int n =
  if n <= 1 then BinNums.Coq_xH
  else if n land 1 = 1 then BinNums.Coq_xI (pos_of_int (n lsr 1))
  else BinNums.Coq_xO (pos_of_int (n lsr 1))

(* Above all the identifiers of a program *)
let canonical_base = 1 lsl 40

(* The statement with its temporaries assigned once renamed canonically *)
let normalize s =
  let tbl = Hashtbl.create 8 in
  let rn id =
    let k = P.to_int id in
    match Hashtbl.find_opt tbl k with
    | Some id' -> id'
    | None -> id in
  let def id =
    let k = P.to_int id in
    if Hashtbl.find_opt assignments k = Some 1 && not (Hashtbl.mem tbl k) then
      Hashtbl.add tbl k (pos_of_int (canonical_base + Hashtbl.length tbl));
    rn id in
  let rec e = function
    | Etempvar (id, t) -> Etempvar (rn id, t)
    | Ederef (a, t) -> Ederef (e a, t)
    | Eaddrof (a, t) -> Eaddrof (e a, t)
    | Eunop (op, a, t) -> Eunop (op, e a, t)
    | Ebinop (op, a, b, t) -> let a = e a in Ebinop (op, a, e b, t)
    | Ecast (a, t) -> Ecast (e a, t)
    | Efield (a, f, t) -> Efield (e a, f, t)
    | x -> x in
  (* in the order of execution, so that a temporary is renamed from its assignment on *)
  let rec st = function
    | Sassign (a, b) -> let a = e a in Sassign (a, e b)
    | Sset (id, a) -> let a = e a in Sset (def id, a)
    | Scall (r, f, args) ->
        let f = e f in let args = List.map e args in
        Scall (Datatypes.option_map def r, f, args)
    | Sbuiltin (r, ef, ts, args) ->
        let args = List.map e args in Sbuiltin (Datatypes.option_map def r, ef, ts, args)
    | Ssequence (a, b) -> let a = st a in Ssequence (a, st b)
    | Sifthenelse (c, a, b) -> let c = e c in let a = st a in Sifthenelse (c, a, st b)
    | Sloop (a, b) -> let a = st a in Sloop (a, st b)
    | Sreturn r -> Sreturn (Datatypes.option_map e r)
    | Sswitch (c, ls) -> let c = e c in Sswitch (c, lst ls)
    | Slabel (l, a) -> Slabel (l, st a)
    | x -> x
  and lst = function
    | LSnil -> LSnil
    | LScons (l, a, r) -> let a = st a in LScons (l, a, lst r) in
  st s

(* The statement ends in a jump: it cannot fall through into what follows it. A break
   counts at the top level of a case ([brk]), not inside a nested switch or loop. *)
let rec ends_in_jump brk = function
  | Sreturn _ | Sgoto _ -> true
  | Sbreak | Scontinue -> brk
  | Ssequence (s1, Sskip) -> ends_in_jump brk s1
  | Ssequence (_, s2) -> ends_in_jump brk s2
  | Sifthenelse (_, s1, s2) -> ends_in_jump brk s1 && ends_in_jump brk s2
  | Sswitch (_, ls) -> has_default ls && cases_end_in_jumps false ls
  | _ -> false
and cases_end_in_jumps brk = function
  | LSnil -> true
  | LScons (_, s, ls) -> ends_in_jump brk s && cases_end_in_jumps brk ls
and has_default = function
  | LSnil -> false
  | LScons (None, _, _) -> true
  | LScons (Some _, _, ls) -> has_default ls

let rec has_label = function
  | Slabel _ -> true
  | Ssequence (s1, s2) | Sifthenelse (_, s1, s2) | Sloop (s1, s2) -> has_label s1 || has_label s2
  | Sswitch (_, ls) ->
      let rec go = function LSnil -> false | LScons (_, s, ls) -> has_label s || go ls in go ls
  | _ -> false

module StmtTbl = Hashtbl.Make (struct
  type t = statement
  let equal = (=)
  let hash = Hashtbl.hash_param 64 512
end)

(* The cases grouped by body, in the order of their first case; None when no two
   cases share a body or when the cases cannot be reordered *)
let shared_cases cases =
  let rec to_list = function
    | LSnil -> []
    | LScons (l, s, ls) -> (l, s) :: to_list ls in
  let cs = to_list cases in
  if List.compare_length_with cs 2 < 0
     || not (List.for_all (fun (_, s) -> ends_in_jump true s && not (has_label s)) cs)
  then None
  else
    try
      let classes = StmtTbl.create 16 and order = ref [] in
      List.iter (fun (l, s) ->
          let k = normalize s in
          match StmtTbl.find_opt classes k with
          | Some labels -> labels := l :: !labels
          | None ->
              let labels = ref [l] in
              StmtTbl.add classes k labels;
              order := (labels, s) :: !order) cs;
      if StmtTbl.length classes = List.length cs then None
      else Some (List.rev_map (fun (labels, s) -> (List.rev !labels, s)) !order)
    with Invalid_argument _ -> None (* a functional value in the statements *)

(* Statements *)

let rec print_stmt p s =
  match s with
  | Sskip ->
      fprintf p "/*skip*/;"
  | Sassign(e1, e2) ->
      fprintf p "@[<hv 2>%a =@ %a;@]" print_expr e1 print_expr e2
  | Sset(id, e2) ->
      fprintf p "@[<hv 2>%s =@ %a;@]" (temp_name id) print_expr e2
  | Scall(None, e1, el) ->
      fprintf p "@[<hv 2>%a@,(@[<hov 0>%a@]);@]"
                expr (15, e1)
                print_expr_list (true, el)
  | Scall(Some id, e1, el) ->
      fprintf p "@[<hv 2>%s =@ %a@,(@[<hov 0>%a@]);@]"
                (temp_name id)
                expr (15, e1)
                print_expr_list (true, el)
  | Sbuiltin(None, ef, tyargs, el) ->
      fprintf p "@[<hv 2>builtin %s@,(@[<hov 0>%a@]);@]"
                (name_of_external ef)
                print_expr_list (true, el)
  | Sbuiltin(Some id, ef, tyargs, el) ->
      fprintf p "@[<hv 2>%s =@ builtin %s@,(@[<hov 0>%a@]);@]"
                (temp_name id)
                (name_of_external ef)
                print_expr_list (true, el)
  | Ssequence(Sskip, s2) ->
      print_stmt p s2
  | Ssequence(s1, Sskip) ->
      print_stmt p s1
  | Ssequence(s1, s2) ->
      fprintf p "%a@ %a" print_stmt s1 print_stmt s2
  | Sifthenelse(e, s1, Sskip) ->
      fprintf p "@[<v 2>if (%a) {@ %a@;<0 -2>}@]"
              print_expr e
              print_stmt s1
  | Sifthenelse(e, Sskip, s2) ->
      fprintf p "@[<v 2>if (! %a) {@ %a@;<0 -2>}@]"
              expr (15, e)
              print_stmt s2
  | Sifthenelse(e, s1, s2) ->
      fprintf p "@[<v 2>if (%a) {@ %a@;<0 -2>} else {@ %a@;<0 -2>}@]"
              print_expr e
              print_stmt s1
              print_stmt s2
  | Sloop(s1, Sskip) ->
      fprintf p "@[<v 2>while (1) {@ %a@;<0 -2>}@]"
              print_stmt s1
  | Sloop(s1, s2) ->
      fprintf p "@[<v 2>for (@[<hv 0>;@ 1;@ %a) {@]@ %a@;<0 -2>}@]"
              print_stmt_for s2
              print_stmt s1
  | Sbreak ->
      fprintf p "break;"
  | Scontinue ->
      fprintf p "continue;"
  | Sswitch(e, cases) ->
      fprintf p "@[<v 2>switch (%a) {@ %a@;<0 -2>}@]"
              print_expr e
              print_switch_cases cases
  | Sreturn None ->
      fprintf p "return;"
  | Sreturn (Some e) ->
      fprintf p "return %a;" print_expr e
  | Slabel(lbl, s1) ->
      fprintf p "%s:@ %a" (extern_atom lbl) print_stmt s1
  | Sgoto lbl ->
      fprintf p "goto %s;" (extern_atom lbl)

and print_cases p cases =
  match cases with
  | LSnil ->
      ()
  | LScons(lbl, Sskip, rem) ->
      fprintf p "%a:@ %a"
              print_case_label lbl
              print_cases rem
  | LScons(lbl, s, rem) ->
      fprintf p "@[<v 2>%a:@ %a@]@ %a"
              print_case_label lbl
              print_stmt s
              print_cases rem

and print_switch_cases p cases =
  match shared_cases cases with
  | None -> print_cases p cases
  | Some groups ->
      List.iteri (fun i (labels, s) ->
          if i > 0 then fprintf p "@ ";
          (* the labels one per line, the body indented under the last one *)
          let rec go = function
            | [] -> ()
            | [l] -> fprintf p "@[<v 2>%a:@ %a@]" print_case_label l print_stmt s
            | l :: ls -> fprintf p "%a:@ " print_case_label l; go ls in
          go labels) groups

and print_case_label p = function
  | None -> fprintf p "default"
  | Some lbl -> fprintf p "case %s" (Z.to_string lbl)

and print_stmt_for p s =
  match s with
  | Sskip ->
      fprintf p "(void)0"
  | Sassign(e1, e2) ->
      fprintf p "%a = %a" print_expr e1 print_expr e2
  | Sset(id, e2) ->
      fprintf p "%s = %a" (temp_name id) print_expr e2
  | Ssequence(Sskip, s2) ->
      print_stmt_for p s2
  | Ssequence(s1, s2) ->
      fprintf p "%a, %a" print_stmt_for s1 print_stmt_for s2
  | Scall(None, e1, el) ->
      fprintf p "@[<hv 2>%a@,(@[<hov 0>%a@])@]"
                expr (15, e1)
                print_expr_list (true, el)
  | Scall(Some id, e1, el) ->
      fprintf p "@[<hv 2>%s =@ %a@,(@[<hov 0>%a@])@]"
                (temp_name id)
                expr (15, e1)
                print_expr_list (true, el)
  | Sbuiltin(None, ef, tyargs, el) ->
      fprintf p "@[<hv 2>builtin %s@,(@[<hov 0>%a@]);@]"
                (name_of_external ef)
                print_expr_list (true, el)
  | Sbuiltin(Some id, ef, tyargs, el) ->
      fprintf p "@[<hv 2>%s =@ builtin %s@,(@[<hov 0>%a@]);@]"
                (temp_name id)
                (name_of_external ef)
                print_expr_list (true, el)
  | _ ->
      fprintf p "({ %a })" print_stmt s

(* There are two versions of Clight, Clight1 and Clight2, that differ
   only in the meaning of function parameters:
 - in Clight1, function parameters are variables
 - in Clight2, function parameters are temporaries.
*)

type clight_version = Clight1 | Clight2

let name_param = function Clight1 -> extern_atom | Clight2 -> temp_name

let print_function ver p id f =
  fprintf p "%s@ "
            (name_cdecl (name_function_parameters (name_param ver)
                                 (extern_atom id) f.fn_params f.fn_callconv)
                        f.fn_return);
  fprintf p "@[<v 2>{@ ";
  List.iter
    (fun (id, ty) ->
      fprintf p "%s;@ " (name_cdecl (extern_atom id) ty))
    f.fn_vars;
  List.iter
    (fun (id, ty) ->
      fprintf p "register %s;@ " (name_cdecl (temp_name id) ty))
    f.fn_temps;
  Hashtbl.reset assignments;
  count_assignments f.fn_body;
  print_stmt p f.fn_body;
  fprintf p "@;<0 -2>}@]@ @ "

let print_fundef ver p id fd =
  match fd with
  | Ctypes.External(_, _, _, _) ->
      ()
  | Internal f ->
      print_function ver p id f

let print_fundecl p id fd =
  match fd with
  | Ctypes.External((AST.EF_external _ | AST.EF_runtime _ | AST.EF_malloc | AST.EF_free), args, res, cconv) ->
      fprintf p "extern %s;@ "
                (name_cdecl (extern_atom id) (Tfunction(args, res, cconv)))
  | Ctypes.External(_, _, _, _) ->
      ()
  | Internal f ->
      fprintf p "%s;@ "
                (name_cdecl (extern_atom id) (Clight.type_of_function f))

let print_globdef var p (id, gd) =
  match gd with
  | AST.Gfun f -> print_fundef var p id f
  | AST.Gvar v -> print_globvar p id v  (* from PrintCsyntax *)

let print_globdecl p (id, gd) =
  match gd with
  | AST.Gfun f -> print_fundecl p id f
  | AST.Gvar v -> ()

let print_program ver p prog =
  fprintf p "@[<v 0>";
  List.iter (declare_composite p) prog.prog_types;
  List.iter (define_composite p) prog.prog_types;
  List.iter (print_globdecl p) prog.prog_defs;
  List.iter (print_globdef ver p) prog.prog_defs;
  fprintf p "@]@."

let destination : string option ref = ref None

let print_if_gen ver prog =
  match !destination with
  | None -> ()
  | Some f ->
      let oc = open_out f in
      print_program ver (formatter_of_out_channel oc) prog;
      close_out oc

(* print_if is called from driver/Compiler.v between the SimplExpr
   and SimplLocals passes.  It receives Clight1 syntax. *)
let print_if prog = print_if_gen Clight1 prog

(* print_if_2 is called from clightgen/Clightgen.ml, after the
   SimplLocals pass.  It receives Clight2 syntax. *)
let print_if_2 prog = print_if_gen Clight2 prog

let add_name (a, n) =
  let i = P.to_int a in
  match n with
  | BasicAst.Coq_nAnon -> ()
  | BasicAst.Coq_nNamed s ->
      let cs = Caml_bytestring.caml_string_of_bytestring s in
      Hashtbl.add atom_of_string cs i;
      Hashtbl.add string_of_atom i cs;
      ()

let remove_primes (a, n) =
  match n with
  | BasicAst.Coq_nAnon -> (a,n)
  | BasicAst.Coq_nNamed s ->
    let s' = Str.global_replace (Str.regexp "'") "p" (Caml_bytestring.caml_string_of_bytestring s)  in
    let s'' = Str.global_replace (Str.regexp "\\.") "d" s' in
    (a, BasicAst.Coq_nNamed (Caml_bytestring.bytestring_of_caml_string s''))

let print_dest prog dest =
  let oc = open_out (implode dest) in
  print_program Clight2 (formatter_of_out_channel oc) prog;
  close_out oc

let print_dest_names prog names dest =
  let oc = open_out (Caml_bytestring.caml_string_of_bytestring dest) in
  List.iter (fun n -> add_name (remove_primes n))  names;
  print_program Clight2 (formatter_of_out_channel oc) prog;
  close_out oc

let guardify (s : string) : string =
  String.uppercase_ascii (Str.global_replace (Str.regexp "[^a-zA-Z0-9]") "_" s)

let print_dest_names_imports prog names (dest : string) (imports : string list) =
  let oc = open_out dest in
  List.iter (fun n -> add_name (remove_primes n))  names;
  let fm = formatter_of_out_channel oc in
  open_vbox 0;
  (* generating an include guard with C macros *)
  let guard_name = guardify (List.hd (List.rev (String.split_on_char '/' dest))) in
  fprintf fm "#ifndef %s" guard_name; pp_print_newline fm ();
  fprintf fm "#define %s" guard_name; pp_print_newline fm ();
  List.iter (fun s -> fprintf fm "%s" s ; pp_print_newline fm ()) imports;
  close_box ();
  open_box 0;
  print_program Clight2 fm prog;
  fprintf fm "#endif /* %s */" guard_name; pp_print_newline fm ();
  close_box ();
  close_out oc
