import AspisRRKSP2Frames
import AspisRRKSW3Statement

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP3
open AspisRR.RoundKSW3
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisCharge40
attribute [local instance] Classical.propDecidable

theorem single_pass_iff : AspisRR.RoundKSP2.SinglePassNodeC ↔ ∀ iv, SinglePassNodeCAt iv := by
  constructor
  · intro h iv D P H Q
    exact h D P H iv Q
  · intro h D P H iv Q
    exact h iv D P H Q

#print axioms single_pass_iff
end AspisRR.RoundKSP3
end
