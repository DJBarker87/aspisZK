import AspisRRSalt62Online

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt63
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt62
open AspisRR.Round89 (cellCount)

/-- The online indexed tree has exactly the uninstrumented reads and root,
without requiring its leaf templates to predict oracle answers. -/
theorem online_observation (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    let actual := eval K (online node family id leaf n i off)
    let plain := eval K (program node (fun j => (leaf j).address) n i)
    actual.1 = plain.1 ∧ actual.2.2 = plain.2 := by
  induction n generalizing i off with
  | zero => simp [online, program, eval]
  | succ n ih =>
    simp only [online, program, eval_bind]
    have l := ih (2*i) off
    have r := ih (2*i+1) (off+cellCount n)
    dsimp only at l r
    simp only [l.1, l.2, r.1, r.2, eval, and_self]

#print axioms online_observation
end AspisRR.RoundSalt63
end
