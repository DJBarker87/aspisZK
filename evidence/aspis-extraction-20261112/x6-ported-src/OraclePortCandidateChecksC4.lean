import OraclePortStoredDecisionDraftC4

/-! Acceptance gives HCHECKS on the byte-derived candidate rows. The compiler
uses commitment-cut words; equating its selected reader components with
these rows is a separate, explicitly unproved transport step. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.OraclePortCandidateChecksC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open RawCutTranscriptRun (ErasedPrefix ErasedMessage)
open RecordedBinaryExperimentBin (SourceInputs)

theorem restore_late (w : CanonicalCutEnrichedTranscript.Words) (row : Nat)
    (h0 : row ≠ 0) (h2 : row ≠ 2) (h30 : row ≠ 30)
    (m : LiteralTranscript.Message) (valid : LiteralTranscript.valid row m) :
    restore w row (LiteralTranscript.erase m) = m := by
  cases m <;> simp_all [LiteralTranscript.valid,LiteralTranscript.erase,restore]



#print axioms restore_late
end AspisR1.OraclePortCandidateChecksC4
end
