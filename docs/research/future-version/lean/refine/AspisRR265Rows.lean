import AspisRR224First

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round265
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33

/-- A replay's charged row log is the selected input's raw row log, pointwise. -/
theorem replay_rows (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (before : List (Bytes × State)) (inp : Input) (hp : eval H P = (before, inp)) :
    (eval H (rowsR33 (pr D) (eval H (canon P)).2.stored
      (eval H (ChargePrefix.charged D P)).2.1.2 40 0
      ⟨(eval H (ChargePrefix.charged D P)).2.1.1, []⟩)).1 =
    (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0 ⟨inp.statement, []⟩)).1 := by
  rw [ChargePrefix.charged_eval, ChargePrefix.base_eval, canon_eval, hp]
  simp only [canonInput]
  apply AspisRR.Round224.rows_log_erase_congr
  intro j _
  simp only [RawCutTranscriptRun.proof, CanonicalCutEnrichedTranscript.erase_enrichMessage]
  exact R16CanonReduction.erase_proof _ j

#print axioms replay_rows
end AspisRR.Round265
end
