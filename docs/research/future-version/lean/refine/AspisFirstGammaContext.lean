import AspisDigPreparedAlignment
import AspisGeomDigReaders
import AspisDigFactReaders

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
attribute [local irreducible] Messages.causalState Messages.causalBlock Relation.preparedSampleEnd
  R0C.ModuloField.gamma step

theorem first_end_gamma (H : Oracle) (v : verifier.View) (t : transcript.Transcript Unit)
    (row : U8) (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v t row gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    out.gamma = gamma := by
  unfold Relation.preparedSampleEnd at h
  obtain ⟨⟨r,t'⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok qs =>
    obtain ⟨⟨rho,t''⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    cases he
    rfl

/-- Project the first actual sampler call, retaining its returned gamma. -/
theorem first_samples_gamma (H : Oracle) (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (out : Relation.PreparedSamples) (initial : transcript.Transcript Unit)
    (h : Relation.preparedSamples (dig H) sem v () = .ok (.Ok out))
    (start : transcript.Transcript.new (dig H) () sem.transcript.state v.variant = .ok initial) :
    ∃ t, transcript.Transcript.scalar (dig H) initial 27#u8 v.y1 true = .ok (out.gamma,t) := by
  unfold Relation.preparedSamples at h
  simp only [r1_wire.SemanticTranscript.impl.state,bind_ok] at h
  rw [start,bind_ok] at h
  obtain ⟨⟨gamma,t1⟩,hg,h⟩ := Relation.bind_ok_inv _ _ _ h
  simp only [uncurry] at h
  obtain ⟨bytes,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  obtain ⟨⟨kappa,t2⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  simp only [uncurry] at h
  obtain ⟨⟨alpha0,t3⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  simp only [uncurry] at h
  obtain ⟨⟨alpha1,t4⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  simp only [uncurry] at h
  obtain ⟨v2,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  have eq : out.gamma = gamma := by
    split at h <;> exact first_end_gamma H v t4 _ gamma kappa alpha0 alpha1 out h
  exact ⟨t1,by simpa only [eq] using hg⟩

/-- Native gamma and its power array are actual Prepared producer outputs. -/
theorem first_prepared_gamma (H : Oracle) (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (scratch g : G) (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    ∃ out, Relation.preparedSamples (dig H) sem v () = .ok (.Ok out) ∧
      p.gamma = out.gamma ∧ weights.powers 29#usize out.gamma = .ok g := by
  rw [Relation.prepared_new_split] at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok out =>
    unfold Relation.preparedFinish at h
    obtain ⟨powers,hpowers,h⟩ := Relation.bind_ok_inv _ _ _ h
    obtain ⟨r,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e => have he := Result.ok_injective h; cases he
    | Ok claim =>
      have he := Result.ok_injective h
      cases he
      exact ⟨out,hr,rfl,hpowers⟩

theorem first_matching_gamma (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData) (h : LiteralMatchingData.read rs = some d) :
    LiteralChallengeRead.ordinaryAt rs 27 = some d.gamma := by
  obtain ⟨common,staged,row31,word,gamma,kappa,alpha0,alpha1,
    _,_,_,_,hg,_,_,_,hd⟩ := LiteralMatchingFacts.read_success_components rs d h
  rw [hd]
  exact hg

/-- The gamma producer is aligned with Context's existing gamma reader. -/
theorem first_context_gamma
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) :
    CanonE p.gamma ∧ absE p.gamma = i.data.gamma ∧ weights.powers 29#usize p.gamma = .ok g := by
  obtain ⟨source,sem,hsource,ha,hsem,hp⟩ := Messages.context_prepared_source ContractNe D X pub proof H mpub parsed p g q i ctx
  obtain ⟨out,hs,ep,hpowers⟩ := first_prepared_gamma H sem source.1 _ g p hp
  have canon := Relation.SamplerFact_gamma (dig H) sem source.1 () out hs
  have start := Messages.packed_semantic_opening_state ContractNe D X H pub mpub proof source sem ctx.1 hsource hsem
  have parsedSource := Messages.packed_parsed ContractNe proof source hsource
  rw [Messages.transcript_causal_state D X mpub _ _ H (Messages.parsed_row_bounds _ _ parsedSource) 27 (by omega)] at start
  obtain ⟨t,ht⟩ := first_samples_gamma H sem source.1 out _ hs start
  have value := Transcript.scalar_gamma_model H
    (Messages.causalState H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) 27)
    27#u8 (by decide) source.1.y1
  rw [ht] at value
  simp only [bind_tc_eq,bind_ok,Result.ok.injEq,Prod.mk.injEq] at value
  have supply := Messages.packed_viewSupplier_bytes ContractNe D X mpub proof source H hsource 27 (by omega) (by omega)
  have framed : FinalRows.framed source.1.y1 = Messages.viewSupplier source.1 27 := by
    simp only [Messages.native_frame,Messages.viewSupplier,ite_true]
  have native : absE out.gamma = R0C.ModuloField.gamma
      (Messages.causalBlock H mpub (codecModelBytes proof) parsed 27) := by
    have vg := value.1
    change absE out.gamma = R0C.ModuloField.gamma
      (step H (H (RawTranscriptFrameBytes.absorb
        (Messages.causalState H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) 27)
        27 (FinalRows.framed source.1.y1)))).1 at vg
    rw [framed,supply,ha] at vg
    unfold Messages.causalBlock
    exact vg
  have read := weights_context_read D X pub proof H mpub parsed p g q i ctx
  rw [Messages.typedRows_take33] at read
  have gm := first_matching_gamma _ _ read
  have challenge := Messages.readRows_challenge D X mpub (codecModelBytes proof) parsed H q
    (Messages.parsed_row_bounds _ _ ctx.2.1) 27 (by omega) (by omega)
  simp only [SelectedChallengeMap.sigma,ite_true] at challenge
  have equal : R0C.ModuloField.gamma (Messages.causalBlock H mpub (codecModelBytes proof) parsed 27) = i.data.gamma :=
    Option.some.inj (challenge.symm.trans gm)
  rw [ep]
  exact ⟨canon,native.trans equal,hpowers⟩

#print axioms first_end_gamma
#print axioms first_samples_gamma
#print axioms first_prepared_gamma
#print axioms first_matching_gamma
#print axioms first_context_gamma
end AspisRefine.Join
end
