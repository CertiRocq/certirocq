(** * Tables of first-order types reordered by an inductive mapping

    With an inductive mapping [m], the erased environment has the constructors of the mapped
    inductives in their new order ([EReorderCstrs.reorder_env]), and the values are the trees
    reordered by [m] ([EReorderCstrs.reorder]). [reorder_sig m sig] is the table of the
    reordered environment: the reordered trees are sorted in it ([fo_sorted_gen_reorder]). *)

From Stdlib Require Import ssreflect ssrbool List Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames BasicAst.
From MetaRocq.Template Require Ast Typing.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require TemplateToPCUIC TemplateToPCUICCorrectness.
From MetaRocq.Erasure Require EAst EProgram EReorderCstrs.
From MetaRocq.ErasurePlugin Require Erasure.
From CertiRocq.Compiler Require Import fo_sig fo_table template_reorder.
From CertiRocq.Compiler Require pipeline_defs.

Import ListNotations.

(** The tags of [m] are well-formed for the entries of [sig] *)
Definition sig_mapping_wf (m : EProgram.inductives_mapping) (sig : fo_sig) : Prop :=
  forall k cs na tags, In (k, cs) sig ->
    EReorderCstrs.lookup_inductive_assoc m (key_ind k) = Some (na, tags) ->
    EReorderCstrs.wf_tags_list tags #|cs|.

Lemma sig_lookup_reorder m sig k :
  sig_lookup (reorder_sig m sig) k = option_map (reorder_ctors m k) (sig_lookup sig k).
Proof.
  elim: sig => [|[J cs] sig IH] //=.
  case: (eqb_specT J k) => [<-|_] //.
Qed.

Lemma isSome_sig_lookup_reorder m sig k :
  isSome (sig_lookup (reorder_sig m sig) k) = isSome (sig_lookup sig k).
Proof. rewrite sig_lookup_reorder. by case: sig_lookup. Qed.

Lemma lookup_constructor_ordinal_assoc m i c :
  EReorderCstrs.lookup_constructor_ordinal m i c =
  match EReorderCstrs.lookup_inductive_assoc m i with
  | Some (_, tags) =>
    match EReorderCstrs.new_tag tags c with Some c' => c' | None => c end
  | None => c
  end.
Proof.
  rewrite /EReorderCstrs.lookup_constructor_ordinal /EReorderCstrs.lookup_constructor_mapping.
  by case: EReorderCstrs.lookup_inductive_assoc => [[na tags]|].
Qed.

(** The constructor [c] is found at its new position in the reordered table. *)
Lemma sig_ctor_reorder m sig k c :
  sig_mapping_wf m sig ->
  sig_ctor (reorder_sig m sig) k (EReorderCstrs.lookup_constructor_ordinal m (key_ind k) c) =
    sig_ctor sig k c.
Proof.
  move=> hwf. rewrite /sig_ctor sig_lookup_reorder.
  case hl: (sig_lookup sig k) => [cs|] //=.
  rewrite /reorder_ctors lookup_constructor_ordinal_assoc.
  case ha: EReorderCstrs.lookup_inductive_assoc => [[na tags]|] //.
  apply: nth_error_reorder_ordinal.
  exact: hwf (sig_lookup_In _ _ _ hl) ha.
Qed.

Lemma reorder_construct m i c args :
  EReorderCstrs.reorder m (EAst.tConstruct i c args) =
    EAst.tConstruct i (EReorderCstrs.lookup_constructor_ordinal m i c)
      (map (EReorderCstrs.reorder m) args).
Proof. reflexivity. Qed.

(** The reordered trees are sorted in the reordered table. *)
Lemma fo_sorted_gen_reorder m sig k t :
  sig_mapping_wf m sig -> fo_sorted_gen sig k t ->
  fo_sorted_gen (reorder_sig m sig) k (EReorderCstrs.reorder m t).
Proof.
  move=> hwf. move: k t. apply: fo_sorted_gen_elim.
  - constructor.
  - move=> ind c args fc hc _ hP. rewrite reorder_construct.
    apply: (fo_sorted_gen_con _ _ _ _ fc); first by rewrite sig_ctor_reorder.
    elim: hP => [|J a l l' hJ _ IH] /=; constructor => //.
Qed.

(** With well-formed tags, the reordered constructors are those of the table. *)
Lemma In_reorder_ctors m sig k cs fc :
  sig_mapping_wf m sig -> In (k, cs) sig -> In fc cs -> In fc (reorder_ctors m k cs).
Proof.
  move=> hwf hin hfc. rewrite /reorder_ctors.
  case ha: EReorderCstrs.lookup_inductive_assoc => [[na tags]|] //.
  have [c hc] := In_nth_error _ _ hfc.
  apply: (nth_error_In _ (match EReorderCstrs.new_tag tags c with Some c' => c' | None => c end)).
  by rewrite (nth_error_reorder_ordinal _ _ _ (hwf _ _ _ _ hin ha)).
Qed.

Lemma sig_closed_gen_reorder m sig :
  sig_mapping_wf m sig -> sig_closed_gen (reorder_sig m sig) -> sig_closed_gen sig.
Proof.
  move=> hwf /forallb_forall hcl. apply/forallb_forall => -[k cs] hin.
  have hin' : In (k, reorder_ctors m k cs) (reorder_sig m sig).
  { exact: (in_map (fun e => (e.1, reorder_ctors m e.1 e.2)) _ _ hin). }
  move/forallb_forall: (hcl _ hin') => /= hfc.
  apply/forallb_forall => fc hfcin.
  move/forallb_forall: (hfc _ (In_reorder_ctors _ _ _ _ _ hwf hin hfcin)) => hJ.
  apply/forallb_forall => J hJin. move: (hJ _ hJin).
  by rewrite isSome_sig_lookup_reorder.
Qed.

(** The tags of a well-formed mapping are well-formed for the entries computed by
    [entry_of] in the PCUIC translation. *)
Lemma sig_mapping_wf_template {cf : checker_flags} (p : Ast.Env.program) m sig :
  Typing.wf p.1 -> PCUICTyping.wf (pipeline_defs.pcuic_env p) ->
  Erasure.wf_template_inductives_mapping p.1 m ->
  (forall k cs, In (k, cs) sig -> entry_of (pipeline_defs.pcuic_env p) k = Some cs) ->
  sig_mapping_wf m sig.
Proof.
  move=> wf wf' hmap hsig k cs na tags hin ha.
  move: (hsig _ _ hin). case: k hin ha => [i pars| |] //= _ ha.
  rewrite /entry_of /pipeline_defs.pcuic_env.
  rewrite (TemplateToPCUICCorrectness.trans_lookup _ _ wf wf').
  case hl: Ast.Env.lookup_env => [[cb|mib]|] //=.
  rewrite nth_error_map. case ho: nth_error => [oib|] //=. case: forallb => //= -[<-].
  rewrite !length_map.
  apply: (lookup_inductive_assoc_wf_template p.1 m i na tags mib oib hmap ha).
  by rewrite /Ast.lookup_inductive /Ast.lookup_inductive_gen /Ast.lookup_minductive_gen hl ho.
Qed.
