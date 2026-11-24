import AspisRRKS109Prequery
import AspisRR158Roots

/-! The existing honest oracle distinguishes the old and separated zero nodes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS110
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine AspisRR.RoundKS14

 theorem separated_zero_answer :
    HonestCausalSchedule.H (AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0) =
      HonestOracle.code 0xFF := by
  simp [HonestCausalSchedule.H, HonestOracle.oracle, AspisRR.RoundKS9.nodeC,
    bytes, HonestOracle.absorbed, List.ofFn_succ]

theorem honest_oracle_node_mismatch :
    HonestCausalSchedule.H (AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0) ≠
      HonestCausalSchedule.H (AspisRR.Fixed.nodeAddress 0 0) := by
  rw [separated_zero_answer, AspisRR.Round158.node_zero]
  intro h
  have h0 := congrFun h 0
  simp [HonestOracle.code] at h0

#print axioms separated_zero_answer
#print axioms honest_oracle_node_mismatch
end AspisRR.RoundKS110
end
