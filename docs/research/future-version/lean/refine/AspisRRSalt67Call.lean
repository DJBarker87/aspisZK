import AspisRRSalt67Replay

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt67
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt66

/-- The single-call replay also preserves its public reply projection. -/
theorem call_reply_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    let a := eval K (installedCall node D tape x h height k y)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.reply = b.2.reply := by
  have e := installedCall_replay node D tape x h K height k y
  exact ⟨e.1, congrArg (fun r => r.reply) e.2⟩

#print axioms call_reply_replay
end AspisRR.RoundSalt67
end
