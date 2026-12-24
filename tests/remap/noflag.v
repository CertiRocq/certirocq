(* CertiRocq.Plugin.RemapBig and RemapString without --allow-unverified-remappings: the
   types are not remapped, so neither are their operations, registered with CertiRocq
   Register Remapped, whose C functions expect the remapped values (#295) *)

From CertiRocq.Plugin Require Import CertiRocq RemapBig RemapString.
From Stdlib Require Import ZArith.
From MetaRocq.Utils Require Import bytestring.
Set CertiRocq Build Directory "_build".
Set Warnings "-primitive-turned-into-axiom".

Local Open Scope bs_scope.

Definition v := (2 + 3, (2 + 3)%Z, Z.eqb 2 2, N.shiftl 3 2, String.append "ab" "cd",
  String.length "abc", String.eqb "ab" "ab", String.compare "ab" "b").

(* CertiEval would pass the flag *)
Ltac eval_noflag c := certirocq_eval (let x := c in x) (fun v => exact v).
Notation "'EvalNoFlag' c" := ltac:(eval_noflag c) (at level 0, c at level 200, only parsing).
Ltac eval_noflag_typed c := certirocq_eval --typed-erasure (let x := c in x) (fun v => exact v).
Notation "'EvalNoFlagTyped' c" := ltac:(eval_noflag_typed c) (at level 0, c at level 200, only parsing).

Example eval_v : (EvalNoFlag v) = v := eq_refl.
Example eval_v_typed : (EvalNoFlagTyped v) = v := eq_refl.

(* The same imports with the flag: the types and their operations are remapped *)
Example eval_v_flag : (CertiEval v) = v := eq_refl.

(* PrimBytes registers the comparisons of bytestrings without Remapped: its C functions
   take both representations, and are used with and without the flag *)
From CertiRocq.Plugin Require Import PrimBytes.

Definition w := (String.compare "ab" "b", String.eqb "ab" "ab", String.length "abc").

Example eval_w : (EvalNoFlag w) = w := eq_refl.
Example eval_w_flag : (CertiEval w) = w := eq_refl.
