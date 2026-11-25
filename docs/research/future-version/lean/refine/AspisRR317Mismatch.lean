import AspisRR317Count
import AspisRRKS110Fixture

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




/-- The two node formats cannot be substituted as replay answers. -/
theorem replay_node_prefix_mismatch :
    let H := AspisRefine.HonestCausalSchedule.H
    let old := AspisRR.Fixed.nodeAddress 0 0
    let sep := AspisRR.RoundKS9.nodeC 0xFF (0 : State) 0
    let p : OriginProgram State := .ask old (fun v => .done v)
    originEval H (replayOrigin [(sep,H sep)] p) ≠
      originEval H (replayOrigin [(old,H old)] p) := by
  dsimp [replayOrigin, originEval]
  intro he
  exact AspisRR.RoundKS110.honest_oracle_node_mismatch (congrArg Prod.snd he)

#print axioms replay_node_prefix_mismatch
end AspisRR.Round317
end
