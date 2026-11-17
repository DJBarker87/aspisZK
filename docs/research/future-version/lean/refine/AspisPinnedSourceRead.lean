import AspisPinnedParserAttachment
import AspisPinnedQueryAttachment
import AspisDigInputWitness

/-! The strict matching and source-input readers on the reached pinned rows.
No semantic equation, residual equation or acceptance is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4

/-- The completed causal query tail is the recorded ordered query list. -/
theorem pinned_query_tail_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    (Messages.queryTail H pinnedPublic proofBytes pinnedParsed).1 = .ok queryNumbers := by
  have hs := Messages.query_sampler_value D E pinnedPublic proofBytes pinnedParsed H
    (Messages.parsed_row_bounds _ _ pinned_parse_summed)
  dsimp only at hs
  rw [Messages.prefix_msgsOf D E pinnedPublic proofBytes pinnedParsed H 31 (by omega),
    Messages.msgsOf_off33 D E pinnedPublic proofBytes pinnedParsed H 31 (by omega)] at hs
  change (eval H (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31)
    (pinnedInput.proof 31)).toProgram).2 = _ at hs
  rw [actual_query_challenge_of_recorded D E H hrecord] at hs
  exact (TranscriptView.Value.queries.inj (congrArg (fun x => x.1) hs)).symm

/-- Successful input construction, strict matching read, query decode and rho
projection, all on the same first-33 reached transcript. -/
theorem pinned_source_input_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    let tr := LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)
    ∃ i : RecordedBinaryExperimentBin.SourceInputs,
      queries (AspisOneTx.take33 tr) = some pinnedQueries ∧
      input pinnedParsed pinnedQueries (AspisOneTx.take33 tr) = some i ∧
      LiteralMatchingData.read (typedRows pinnedParsed pinnedQueries (AspisOneTx.take33 tr)) =
        some i.data ∧
      LiteralQueryRead.decode i.queryBytes = some pinnedQueries ∧
      i.rho = (Messages.rhoTail H pinnedPublic proofBytes pinnedParsed).1 := by
  dsimp only
  rw [pinned_transcript_messages]
  obtain ⟨i,hq,hi,hr,hd,hρ⟩ := Messages.actual_input_exists D E pinnedPublic proofBytes
    pinnedParsed H pinned_parse_summed pinnedDecodedPublic pinned_public_parse queryNumbers
    (pinned_query_tail_of_recorded D E H hrecord) pinnedQueries query_numbers_decode
  exact ⟨i,hq,hi,(input_fields _ _ _ _ hi).2,hd,hρ⟩

/-- The admission guard is derived from parsing and the reached query answer. -/
theorem pinned_guard_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (hrecord : RecordedAgreement H) :
    OraclePortAdmission.Guard (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) := by
  rw [pinned_transcript_messages]
  exact Messages.transcript_guard D E pinnedPublic proofBytes pinnedParsed H pinned_parse_summed
    pinnedDecodedPublic pinned_public_parse rfl queryNumbers
    (pinned_query_tail_of_recorded D E H hrecord)

#print axioms pinned_query_tail_of_recorded
#print axioms pinned_source_input_of_recorded
#print axioms pinned_guard_of_recorded
end AspisRefine.Pinned
