import AspisRRKS27Merged

/-! Accepted terminal runs reach the committed root for all three nodeC trees. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS27
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisRR.RoundKS14 AspisR33 AspisR33.Run

theorem accepted_nodeC_terminal (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∃ live nodes,
        (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 = some live ∧
        (eval H (levels separatedNode 18 live nodes)).2 =
          some ([(0,committedRoot p kind)],[]) := by
  obtain ⟨p,q,hp,hq,hm⟩ := AspisRR.RoundKS25.accepted_merged separatedNode D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk
  exact merged_success separatedNode H p q kind (hm kind hk).1

#print axioms accepted_nodeC_terminal
end AspisRR.RoundKS27
end
