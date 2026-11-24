import AspisRRSalt70Chain
import AspisRRSalt68Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt70
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt66

theorem installed_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) :
    (eval K (installedCall nodeC D tape x h height k y)).2.privateRun.events =
      (stageLists D tape h K height k y).flatten := by
  simp only [installedCall, eval_bind, eval, List.append_nil]
  simpa using instrumented_events D tape x h K height k y []

#print axioms installed_events
end AspisRR.RoundSalt70
end
