import AspisRRKS21Rows

/-! Acceptance facts for the parameterised decision; model only. -/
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
attribute [local instance] Classical.propDecidable

/-- Acceptance forces the parser, query decoder and arithmetic checks to succeed. -/
theorem accepted_parts (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    ∃ p q, OraclePortAdmission.Guard (take33 (reached40 D P H)) ∧
      (reached40 D P H).rounds.length = 40 ∧
      parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (eval H (mergedAll node p q)).2 = true ∧
      arithmeticSR33 p q (reached40 D P H) = true := by
  have h := RoundKS20.accepted_decision D (decision node) P H ha
  unfold AspisRR.RoundKS14.decision at h
  split at h
  · rename_i hg
    split at h
    · rename_i p q hp hq
      simp only [eval_bind, eval, Bool.and_eq_true] at h
      exact ⟨p, q, hg.1, hg.2, hp, hq, h.1, h.2⟩
    · simp [eval] at h
  · simp [eval] at h

#print axioms accepted_parts
end AspisRR.RoundKS22
end
