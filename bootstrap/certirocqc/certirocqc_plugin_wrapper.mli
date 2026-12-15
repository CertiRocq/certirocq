open Pipeline_utils
open Toplevel0
open Bytestring

val compile : coq_Options -> Ast0.Env.program -> coq_Cprogram CompM.error * String.t

(** The pipeline to WebAssembly: the module, in the binary format *)
val compile_wasm : coq_Options -> Ast0.Env.program -> String.t CompM.error * String.t
