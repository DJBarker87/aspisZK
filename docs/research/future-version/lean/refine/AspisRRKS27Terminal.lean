import AspisRRKS25Terminal
import AspisRRKS23Auth

/-! Terminal success of the parameterised merged verifier. -/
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

theorem inPlace_success (node : Node) (n : Nat) (H : Bytes → State)
    (root : State) (live : Live) (nodes : Bytes)
    (accepted : (eval H (inPlace node n root live nodes)).2 = true) :
    (eval H (levels node 18 live nodes)).2 = some ([(0,root)],[]) := by
  unfold inPlace at accepted
  split at accepted
  · simp only [eval_bind,eval] at accepted
    split at accepted
    · rename_i i d remaining out
      have ok : i = 0 ∧ d = root ∧ remaining = [] := of_decide_eq_true accepted
      rcases ok with ⟨rfl,rfl,rfl⟩
      exact out
    · contradiction
  · contradiction

#print axioms inPlace_success
end AspisRR.RoundKS27
end
