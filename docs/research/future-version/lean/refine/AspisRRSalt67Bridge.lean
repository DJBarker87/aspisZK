import AspisRRSalt67Call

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

def replyOnly (p : Program Bytes State (JointCall SRun)) : Program Bytes State Reply :=
  bind p (fun r => .done r.reply)

theorem replyOnly_eval (p : Program Bytes State (JointCall SRun)) (K : Bytes → State) :
    eval K (replyOnly p) = ((eval K p).1, (eval K p).2.reply) := by
  simp only [replyOnly, eval_bind, eval, List.append_nil]

theorem installed_reply (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    eval K (replyOnly (installedCall node D tape x h height k y)) =
    eval K (replyOnly (plain node D tape x h height k y)) := by
  rw [replyOnly_eval, replyOnly_eval]
  exact Prod.ext (call_reply_replay node D tape x h K height k y).1
    (call_reply_replay node D tape x h K height k y).2

#print axioms replyOnly_eval
#print axioms installed_reply
end AspisRR.RoundSalt67
end
