(** * Template, erased and LambdaANF representations of closed bytestrings *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import NArith List.
From Stdlib Require Strings.Byte.
Require Import Common.Common Common.compM Common.Pipeline_utils.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Transform.
From MetaRocq.Template Require Ast WcbvEval Typing TemplateProgram.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC.
From MetaRocq.Erasure Require Import EAst EWellformed EProgram.
From MetaRocq.Erasure Require EReorderCstrs.
From MetaRocq.ErasurePlugin Require ErasureCorrectness ErasureFirstorder.
From MetaRocq.ErasurePlugin Require Import Erasure.
From CertiRocq.LambdaBox_to_LambdaANF Require Import common fuel_sem anf_convert_env anf_correct
  anf_toplevel anf_scoping anf_cenv.
Require Import LambdaANF.term LambdaANF.state LambdaANF.eval LambdaANF.identifiers
  LambdaANF.term_util LambdaANF.rel_comp LambdaANF.bounds.
From CertiRocq.Compiler Require Import metarocq_pipeline pipeline correctness pipeline_correctness.
From CertiRocq.Compiler Require Export string_repr.

Import ListNotations.
Open Scope nat_scope.
Open Scope bs_scope.

(** [byte_ind], [string_ind], [tm_of_byte], [tm_of_string], [e_of_byte], [e_of_string],
    [byte_val], [string_val]: see [string_repr.v] *)

(** ** Template to erased *)

(** Both inductives are declared in [p] without parameters. Decidable; [vm_compute] per program. *)
Definition string_env (p : Ast.Env.program) : Prop :=
  ErasureCorrectness.pcuic_lookup_inductive_pars (pcuic_env p) byte_ind = Some 0 /\
  ErasureCorrectness.pcuic_lookup_inductive_pars (pcuic_env p) string_ind = Some 0.

Lemma pcuic_lookup_inductive_pars_template (p : Ast.Env.program) ind mib :
  Ast.Env.lookup_env p.1 (inductive_mind ind) = Some (Ast.Env.InductiveDecl mib) ->
  ErasureCorrectness.pcuic_lookup_inductive_pars (pcuic_env p) ind =
    Some mib.(Ast.Env.ind_npars).
Proof.
  move=> hl. move: (ErasureFirstorder.trans_global_env_lookup p.1 (inductive_mind ind)).
  rewrite hl => -[Σ' hl'].
  by rewrite /ErasureCorrectness.pcuic_lookup_inductive_pars /pcuic_env hl'.
Qed.

Lemma string_env_template (p : Ast.Env.program) mb ms :
  Ast.Env.lookup_env p.1 (inductive_mind byte_ind) = Some (Ast.Env.InductiveDecl mb) ->
  mb.(Ast.Env.ind_npars) = 0 ->
  Ast.Env.lookup_env p.1 (inductive_mind string_ind) = Some (Ast.Env.InductiveDecl ms) ->
  ms.(Ast.Env.ind_npars) = 0 ->
  string_env p.
Proof.
  move=> hb hnb hs hns. split.
  - by rewrite (pcuic_lookup_inductive_pars_template _ _ _ hb) hnb.
  - by rewrite (pcuic_lookup_inductive_pars_template _ _ _ hs) hns.
Qed.

(** The term of the conclusion of [CertiRocq_pipeline_firstorder] on a string value. *)
Lemma compile_value_box_string p s :
  string_env p ->
  ErasureCorrectness.compile_value_box (pcuic_env p) (pcuic_term p (tm_of_string s)) [] =
    e_of_string s.
Proof.
  move=> [hb hs]. induction s as [|b s IH]; rewrite /pcuic_term /=.
  - by rewrite hs.
  - by rewrite hs hb -IH.
Qed.

(** The inductive mapping keeps the constructors of bytestrings in place: then it does
    not change their erased values. *)
Definition string_mapping_id (m : inductives_mapping) : Prop :=
  (forall c, EReorderCstrs.lookup_constructor_ordinal m byte_ind c = c) /\
  (forall c, EReorderCstrs.lookup_constructor_ordinal m string_ind c = c).

Lemma string_mapping_id_none m :
  EReorderCstrs.lookup_inductive_assoc m byte_ind = None ->
  EReorderCstrs.lookup_inductive_assoc m string_ind = None ->
  string_mapping_id m.
Proof.
  rewrite /string_mapping_id /EReorderCstrs.lookup_constructor_ordinal
    /EReorderCstrs.lookup_constructor_mapping => hb hs.
  by rewrite hb hs.
Qed.

Lemma reorder_e_of_string m s :
  string_mapping_id m -> EReorderCstrs.reorder m (e_of_string s) = e_of_string s.
Proof.
  move=> [hb hs]. elim: s => [|b s IH] /=.
  - by rewrite /EReorderCstrs.reorder /= hs.
  - rewrite /EReorderCstrs.reorder /= -/(EReorderCstrs.reorder m) IH hs hb. reflexivity.
Qed.

(** The term of the conclusion of [CertiRocq_pipeline_firstorder] on a string value. *)
Lemma compile_value_box_mapping_string p m s :
  string_env p -> string_mapping_id m ->
  ErasureFirstorder.compile_value_box_mapping m (pcuic_env p) (pcuic_term p (tm_of_string s)) =
    e_of_string s.
Proof.
  move=> henv hm. rewrite /ErasureFirstorder.compile_value_box_mapping compile_value_box_string //.
  exact: reorder_e_of_string.
Qed.

(** ** Erased to LambdaANF *)

(** Tags of the constructors in the tag map (to be discharged by the tag-layout proof). *)
Record string_tags (tgm : conId_map) (tE tS : ctor_tag) (tb : nat -> ctor_tag) : Prop :=
  { st_empty : dcon_to_tag (dcon_of_con string_ind 0) tgm = Some tE;
    st_cons : dcon_to_tag (dcon_of_con string_ind 1) tgm = Some tS;
    st_byte : forall n, n < 256 -> dcon_to_tag (dcon_of_con byte_ind n) tgm = Some (tb n) }.

Lemma fo_value_ref_byte Σ tgm tE tS tb b v :
  string_tags tgm tE tS tb ->
  fo_value_ref Σ tgm (e_of_byte b) v -> v = byte_val tb b.
Proof.
  move=> ht h. inversion h as [|? ? ? tag vs _ htag hvs]; subst.
  inversion hvs; subst.
  have hlt : Byte.to_nat b < 256 by have := Byte.to_nat_bounded b; lia.
  rewrite (st_byte _ _ _ _ ht _ hlt) in htag. rewrite /byte_val. congruence.
Qed.

Lemma fo_value_ref_string Σ tgm tE tS tb s v :
  string_tags tgm tE tS tb ->
  fo_value_ref Σ tgm (e_of_string s) v -> v = string_val tE tS tb s.
Proof.
  move=> ht. elim: s v => [|b s IH] v /= h;
    inversion h as [|? ? ? tag vs _ htag hvs]; subst.
  - inversion hvs; subst. rewrite (st_empty _ _ _ _ ht) in htag. congruence.
  - inversion hvs as [|? vb ? ? hb hvs']; subst. inversion hvs' as [|? vs' ? ? hs hnil]; subst.
    inversion hnil; subst.
    rewrite (st_cons _ _ _ _ ht) in htag. case: htag => <-.
    by rewrite (fo_value_ref_byte _ _ _ _ _ _ _ ht hb) (IH _ hs).
Qed.

(** Conversely, [string_val] is related to [e_of_string]: no unboxing applies (arities 0, 2). *)
Lemma fo_value_ref_string_val Σ tgm tE tS tb s :
  string_tags tgm tE tS tb ->
  fo_value_ref Σ tgm (e_of_string s) (string_val tE tS tb s).
Proof.
  move=> ht. elim: s => [|b s IH] /=.
  - apply fo_ref_constr; [by rewrite andbF|exact (st_empty _ _ _ _ ht)|constructor].
  - apply fo_ref_constr; [by rewrite andbF|exact (st_cons _ _ _ _ ht)|].
    constructor; [|by constructor].
    apply fo_ref_constr; [by rewrite andbF| |constructor].
    apply (st_byte _ _ _ _ ht). have := Byte.to_nat_bounded b; lia.
Qed.

(** ** End to end, up to LambdaANF *)

Corollary CertiRocq_pipeline_string (next_id : positive) (dbg : bool) (o : Options)
  (p : Ast.Env.program) w u tE tS tb
  (hmap : wf_template_inductives_mapping p.1 (Pipeline_utils.inductives_mapping o))
  (hwt : ∥ @TemplateProgram.wt_template_program config.extraction_checker_flags p ∥) :
  direct o = true ->
  wf_eprogram (certirocq_flags env_flags) (erased_program o p hwt hmap) ->
  enable_typed_erasure (erasure_config o) = false ->
  inductives_extraction (enable_unsafe (erasure_config o)) = false ->
  string_mapping_id (Pipeline_utils.inductives_mapping o) ->
  ErasureFirstorder.axiom_free p.1 ->
  ∥ @Typing.typing config.extraction_checker_flags (Ast.Env.empty_ext p.1) [] p.2
      (Ast.tInd string_ind u) ∥ ->
  ErasureFirstorder.firstorder_ind p.1 (ErasureFirstorder.firstorder_env p.1) string_ind ->
  string_env p ->
  string_tags (erased_tag_map o p hwt hmap) tE tS tb ->
  exists r w',
    runState (CertiRocq_pipeline next_id [] dbg o p hwt hmap) o w = (compM.Ret r, w') /\
    forall s,
      Erasure.eval_template_program_mapping (Pipeline_utils.inductives_mapping o, p)
        (tm_of_string s) ->
      exists c t,
        @bstep_fuel (anf_cenv r) nat fuel_res (nat * nat) trace_res (anf_env r) (anf_exp r) c
          (Res (string_val tE tS tb s)) t.
Proof.
  move=> hdirect hwf htyped hunsafe hsm hax hty hfo henv htags.
  have [r [w' [hrun hcorr]]] := CertiRocq_pipeline_firstorder next_id dbg o p w string_ind u [] hwt hmap
    hdirect hwf htyped hunsafe hax hty hfo.
  exists r, w'. split => // s hev.
  have [v_tgt [c [t [hbs hv]]]] := hcorr _ hev.
  rewrite compile_value_box_mapping_string // in hv.
  rewrite -(fo_value_ref_string _ _ _ _ _ _ _ htags hv). by exists c, t.
Qed.

(** ** [tm_of_string s] is a Template value *)

(** A WCBV value, hence evaluates to itself. *)
Lemma tm_of_string_value (Σ : Ast.Env.global_env) mdecl idecl cdecl s :
  Ast.declared_constructor Σ (string_ind, 1) mdecl idecl cdecl ->
  2 <= WcbvEval.cstr_arity mdecl cdecl ->
  WcbvEval.value Σ (tm_of_string s).
Proof.
  move=> hdecl har. elim: s => [|b s IH] /=.
  - by do 2 constructor.
  - change (Ast.tApp (Ast.tConstruct string_ind 1 []) [tm_of_byte b; tm_of_string s])
      with (Ast.mkApps (Ast.tConstruct string_ind 1 []) [tm_of_byte b; tm_of_string s]).
    apply WcbvEval.value_app => //.
    + by econstructor; eauto.
    + constructor; [by do 2 constructor|by constructor].
Qed.

Corollary eval_tm_of_string (Σ : Ast.Env.global_env) mdecl idecl cdecl s :
  Ast.declared_constructor Σ (string_ind, 1) mdecl idecl cdecl ->
  2 <= WcbvEval.cstr_arity mdecl cdecl ->
  WcbvEval.eval Σ (tm_of_string s) (tm_of_string s).
Proof. move=> hd ha. exact (WcbvEval.value_final _ _ (tm_of_string_value _ _ _ _ s hd ha)). Qed.
