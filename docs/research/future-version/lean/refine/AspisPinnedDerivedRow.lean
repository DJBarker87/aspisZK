import AspisPinnedSourceRead
import AspisHonestCausalTranscript

/-! Successful causal row-33 read and message, using the decision's own input.
The right operand is the actual rhs2Of expression, not a supplied fixture word. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

theorem pinned_derived_row_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let P := pinnedTranscript D E H 40
    let tr := LiteralTranscript.erasePrefix P
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      LiteralMatchingData.read (typedRows pinnedParsed pinnedQueries (AspisOneTx.take33 tr)) =
        some i.data ∧
      AspisR33.read33 proofBytes (pinnedTranscript D E H 33) =
        some (i.data.p1.eval i.data.alpha1,
          AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data pinnedQueries)) ∧
      ∃ ch : LiteralTranscript.Challenge,
        P.rounds[33]? = some (AspisR33.claimsMessage (i.data.p1.eval i.data.alpha1)
          (AspisFuture.StageD.rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data pinnedQueries)),ch) := by
  dsimp only
  obtain ⟨i,hq,hi,hm,_,_⟩ := pinned_source_input_of_recorded D E H hrecord
  have hr := AspisR33.read33Bytes_of_input proofBytes
    (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)) pinnedParsed pinnedQueries i
    (pinned_parse_reached D E H) hq hi
  change AspisR33.read33 proofBytes (pinnedTranscript D E H 40) = _ at hr
  have hpref := (AspisR33.read33_end (AspisR33.protocolR33 D E) proofBytes H
    pinnedPublic pinnedInput.proof).symm.trans hr
  have he := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    proofBytes H pinnedPublic pinnedInput.proof 40 33 (by omega)
  dsimp only at he
  rw [AspisR33.message_33,AspisR33.derived33_success _ _ _ _ hpref] at he
  exact ⟨i,hq,hi,hm,hpref,_,he⟩

#print axioms pinned_derived_row_of_recorded
end AspisRefine.Pinned
