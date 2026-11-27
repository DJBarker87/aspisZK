import AspisRRKS22Clean

/-! The arithmetic portion of accepted parameterised runs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS22
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

/-- Acceptance exposes the same arithmetic check as the old decision. -/
theorem accepted_details (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    ∃ p q i, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (eval H (mergedAll node p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D P H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D P H)) i = true := by
  obtain ⟨p, q, _, _, hp, hq, hm, ha⟩ := accepted_parts node D P H ha
  unfold arithmeticSR33 at ha
  cases hi : AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D P H)) with
  | none => simp [hi] at ha
  | some i =>
    simp only [hi] at ha
    exact ⟨p, q, i, hp, hq, hm, hi, ha⟩

#print axioms accepted_details
end AspisRR.RoundKS22
end
