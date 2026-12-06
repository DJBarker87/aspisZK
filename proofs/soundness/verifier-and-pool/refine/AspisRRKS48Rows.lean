import AspisRRKS22Details

/-! Accepted canonical nodeC runs expose arithmetic checks on aligned rows. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS48
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortReaderPlumbingC6
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Checks AspisR33.Run AspisR33.Checked
open AspisRR.RoundKS14

theorem accepted_aligned (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (eval H (mergedAll separatedNode p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      reword (BinCompiledRunWordStability.wordsFromRun D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) =
          rows40 D (decision separatedNode) (canon P) H := by
  obtain ⟨p,q,i,hp,hq,hm,hi,hv⟩ := AspisRR.RoundKS22.accepted_details separatedNode D (canon P) H ha
  exact ⟨p,q,i,hp,hq,hm,hi,hv,AspisRR.RoundKS21.rows_eq separatedNode D P H ha p q⟩

#print axioms accepted_aligned
end AspisRR.RoundKS48
end
