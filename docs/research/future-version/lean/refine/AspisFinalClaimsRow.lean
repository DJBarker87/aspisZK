import AspisFinalClaimsContext

/-! The complete row-33 message/codec/sampler bridge at the model's saved
state. The native Prepared.state identification remains outside this theorem. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

/-- The actual canonical claims writer supplies the exact model row-33
payload and pair decode, and sampling from i.state32 supplies its full recorded
challenge/state. No additional native/model alignment is assumed. -/
theorem context_claims_row
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (claim rhs : aspis_core.field.wide_exact.WideExact) (cc : CanonE claim) (cr : CanonE rhs)
    (ec : absE claim = i.data.p1.eval i.data.alpha1)
    (er : absE rhs = rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
      (QueryResidualBridge.values i.data q)) :
    ∃ (raw : Array U8 64#usize) (m : SelectedTranscriptParams.Message) (c : LiteralTranscript.Challenge),
      verifier.candidate.one_tx.claims_bytes claim rhs = .ok raw ∧
      (typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))[33]? =
        some (.payload m,c) ∧
      AspisOneTx.decodePairS (.payload m) = some (absE claim,absE rhs) ∧
      observed H (bytesOf i.state32) 33#u8 (Array.to_slice raw) = .ok c := by
  have hm := context_claims_message D X pub proof H mpub parsed p g q i ctx claim rhs ec er
  obtain ⟨raw,hraw,hmraw,_⟩ := Messages.claims_supplier claim rhs cc cr
  let m : SelectedTranscriptParams.Message := AspisRows40.Protocol.finalMessage
    (codecModelBytes (Array.to_slice raw))
    (by have := raw.property; simp [codecModelBytes,Array.to_slice])
  have hmsg : (AspisR33.protocolR33 D X).msg (codecModelBytes proof)
      (Messages.msgsOf D X mpub (codecModelBytes proof) parsed H) 33
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) (codecModelBytes proof) H mpub
        (Messages.msgsOf D X mpub (codecModelBytes proof) parsed H) 33) = .payload m := by
    rw [AspisR33.message_33,← Messages.row33_consistent,hm]
    apply congrArg LiteralTranscript.Message.payload
    exact TranscriptView.Message.payload.inj hmraw
  have he := final_entry_exact D X mpub (codecModelBytes proof) parsed H q 33
    (by omega) (by omega) m hmsg
  have hframe : m.val = framed (Array.to_slice raw) := by
    rw [Messages.native_frame]
    have hl : (codecModelBytes (Array.to_slice raw)).length = 64 := by
      have := raw.property
      simp [codecModelBytes,Array.to_slice]
    simp only [m,AspisRows40.Protocol.finalMessage,OraclePortCompactDraft.framed,hl,Messages.le32_public]
  have ho := observed_model H 33 (by omega) (by omega) 33#u8 rfl
    (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) (codecModelBytes proof) H mpub
      (Messages.msgsOf D X mpub (codecModelBytes proof) parsed H) 33)
    (Array.to_slice raw) m hframe
  rw [context_model_saved_state D X pub proof H mpub parsed p g q i ctx] at ho
  exact ⟨raw,m,_,hraw,he,claims_payload_decode claim rhs cc cr raw hraw,ho⟩

#print axioms context_claims_row
end AspisRefine.FinalRows
end
