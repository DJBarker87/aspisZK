import AspisFinalContextState

/-! Strict final-message reader projection. This extracts a component of the
existing Context reader; no native message/data equality is a premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

/-- A successful matching-data read uses the actual strict row-31 decoder for
its f field. This is a generic model-reader projection, independent of source. -/
theorem matching_read_final
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData)
    (h : LiteralMatchingData.read rs = some d) :
    LiteralOpeningStages.readAt rs 31 (OpeningRecordCodec.decode .final) = some d.f := by
  unfold LiteralMatchingData.read at h
  obtain ⟨common,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨staged,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨word,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gamma,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨kappa,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨alpha0,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨alpha1,_,h⟩ := Option.bind_eq_some_iff.mp h
  have he := Option.some.inj h
  subst d
  exact hf

/-- Context's final message is decoded strictly at row 31, on exactly its
first-33 typed transcript. Caller/native byte alignment is a separate step. -/
theorem context_matching_read_final
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    LiteralOpeningStages.readAt (typedRows parsed q
      (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)))
      31 (OpeningRecordCodec.decode .final) = some i.data.f :=
  matching_read_final _ _ (input_fields _ _ _ _ ctx.2.2.2.2).2

#print axioms matching_read_final
#print axioms context_matching_read_final
end AspisRefine.FinalRows
end
