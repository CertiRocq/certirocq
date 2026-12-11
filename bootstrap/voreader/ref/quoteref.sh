#!/bin/sh
# The reference of the translation to MetaRocq: prints, for the library LIB (a logical
# name), the lines "name hash" of MetaRocq's quotation of its declarations (AstHash.v),
# with MetaRocq's quoter, from Rocq's environment. Only the declarations whose names
# are canonical are printed: the others (copied by Include, or aliases) are not
# declarations of MetaRocq's environments, whose terms refer to canonical names. Run
# from bootstrap/voreader, after theories/AstHash.v is built (dune build @bootstrap/voreader/deps).
set -e
B=$(cd "$(dirname "$0")/../../.." && pwd)/_build/default
LIB=$1
OUT=${2:-build/quoteref}
mkdir -p "$OUT"
F="$OUT/Q_$(echo "$LIB" | tr . _).v"
cat > "$F" <<EOV
From MetaRocq.Template Require Import All.
From MetaRocq.Utils Require Import bytestring.
From CertiRocq.VoReader Require Import AstHash.
Require $LIB.
Import MonadNotation.
Local Open Scope list_scope.
Open Scope bs_scope.

(* Each declaration is hashed as soon as it is quoted: retyping the quoted
   declarations (as tmDefinition does) is superlinear on large libraries *)
Definition print (kn : kername) (d : Env.global_decl) : TemplateMonad unit :=
  s <- tmEval all (decl_line kn d) ;; tmMsg s.

(* Whether the name [kn] is canonical: the name it locates is itself *)
Definition canonical (kn : kername) : TemplateMonad bool :=
  rs <- tmLocate (string_of_kername kn) ;;
  ret (match rs with
       | cons (ConstRef kn') _ => eq_kername kn kn'
       | cons (IndRef ind) _ => eq_kername kn (inductive_mind ind)
       | _ => true
       end).

Definition print_canonical (kn : kername) (d : TemplateMonad Env.global_decl) : TemplateMonad unit :=
  tmBind (canonical kn) (fun b : bool => if b then tmBind d (print kn) else ret tt).

MetaRocq Run (refs <- tmQuoteModule "$LIB" ;;
  monad_iter (fun r => match r with
     | ConstRef kn =>
       print_canonical kn (cb <- tmQuoteConstant kn true ;; ret (Env.ConstantDecl cb))
     | IndRef ind =>
       print_canonical (inductive_mind ind)
         (mib <- tmQuoteInductive (inductive_mind ind) ;; ret (Env.InductiveDecl mib))
     | _ => ret tt end) refs).
EOV
# The lines "name hash hash hash", or Rocq's output if it fails
rocq c -Q "$B/bootstrap/voreader/theories" CertiRocq.VoReader "$F" > "$F.log" 2>&1 || { cat "$F.log" >&2; exit 1; }
grep -E '^[^ ]+( [0-9a-f]+){3}$' "$F.log"
