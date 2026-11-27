import AspisFinalTranscriptRows

/-! Context's model-side saved-state and legal-query projections. These do not
identify the native Prepared fields with the causal sampler. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

/-- Last-state access is proved with an abstract protocol, so the kernel never
normalizes the concrete sampler or its 33-row prefix. -/
theorem transcript_state32_of_entry (pr : AspisR33.ProtocolR33) (b : Bytes) (H : Oracle)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (m : RawCutTranscriptRun.ErasedMessage) (c : LiteralTranscript.Challenge)
    (h : (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr b H pub pf 33)).rounds[32]? =
      some (m,c)) :
    UnifiedSampler.stateOf FinalRows.p
      (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr b H pub pf 33)) = c.2 := by
  have he := transcript_entry_exact pr b H pub pf 33 32 (by omega)
  have he' := congrArg (Option.map (fun mc : LiteralTranscript.Message × LiteralTranscript.Challenge =>
    (LiteralTranscript.erase mc.1,mc.2))) he
  rw [← List.getElem?_map] at he'
  change (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr b H pub pf 33)).rounds[32]? = _ at he'
  rw [he'] at h
  have hc := congrArg (fun x : RawCutTranscriptRun.ErasedMessage × LiteralTranscript.Challenge => x.2.2)
    (Option.some.inj h)
  exact (state32_saved pr b H pub pf).trans hc

/-- The exact Context input reader fixes the state after row 32. Thus the
pending native saved-state equation can use i.state32 without a new model state. -/
theorem context_model_saved_state
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    UnifiedSampler.stateOf FinalRows.p (Messages.transcript D X mpub (codecModelBytes proof) parsed H 33) =
      i.state32 := by
  have hf := (input_fields _ _ _ _ ctx.2.2.2.2).1
  have h32 := hf.2.2.1
  rw [Messages.take33_transcript40] at h32
  exact transcript_state32_of_entry (AspisR33.protocolR33 D X) (codecModelBytes proof) H mpub
    (Messages.msgsOf D X mpub (codecModelBytes proof) parsed H) _ _ h32

/-- Successful Context queries are distinct in addition to being bounded.
Duplicate parents remain possible after division by four. -/
theorem context_queries_injective
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) : Function.Injective q := by
  have hf := (input_fields _ _ _ _ ctx.2.2.2.2).1
  have hq := ctx.2.2.2.1
  unfold OraclePortSelectedDraft.queries at hq
  rw [hf.2.1] at hq
  simp only [Option.bind_some] at hq
  exact (LiteralQueryRead.decode_success _ _ hq).2

#print axioms transcript_state32_of_entry
#print axioms context_model_saved_state
#print axioms context_queries_injective
end AspisRefine.FinalRows
end
