import AspisRRKS27Terminal

/-! The accepted merged tree reaches its root in the parameterised level program. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS27
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OracleDecisionMultiTree AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisOneTx AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem merged_success (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat)
    (accepted : (eval H (merged node p q kind)).2 = true) :
    ∃ live nodes, (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 = some live ∧
      (eval H (levels node 18 live nodes)).2 = some ([(0,committedRoot p kind)],[]) := by
  simp only [merged,eval_bind] at accepted
  cases out : (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 with
  | none => simp [out,eval] at accepted
  | some live =>
    simp only [out] at accepted
    unfold tail at accepted
    dsimp only at accepted
    split at accepted
    · split at accepted
      · exact ⟨live,_,rfl,inPlace_success node 22 H _ _ _ accepted⟩
      · simp [eval] at accepted
    · simp [eval] at accepted

#print axioms merged_success
end AspisRR.RoundKS27
end
