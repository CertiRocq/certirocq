(* Stand-in for CompCert's PrintXTL: only printed with -dalloc, which CompileIO never sets. *)

let short_name_of_type (t : AST.typ) =
  match t with
  | AST.Tint -> 'i'
  | AST.Tfloat -> 'f'
  | AST.Tlong -> 'l'
  | AST.Tsingle -> 's'
  | AST.Tany32 -> 'w'
  | AST.Tany64 -> 'd'

let var oc (v : XTL.var) =
  match v with
  | XTL.V (r, _) -> Printf.fprintf oc "x%s" (Int32.to_string (Camlcoq.P.to_int32 r))
  | XTL.L _ -> Printf.fprintf oc "loc"

let print_function (_ : out_channel) ?alloc ?live (_ : XTL.xfunction) =
  ignore alloc; ignore live
