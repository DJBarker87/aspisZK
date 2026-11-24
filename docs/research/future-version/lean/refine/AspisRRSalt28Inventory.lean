import AspisRRSalt28Bridge

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt28
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- A call chain saves exactly the leaves of its evaluated stages. -/
theorem chain_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (k : Nat) (y : Yc) (es : List SEvent) :
    (eval K (chain D tape x h k y es)).2.privateRun.events =
      es ++ (RoundSalt27.stages (step D tape h) K k y).flatMap
        (RoundSalt26.saves D tape h h.replies.length) := by
  simp only [chain, eval_bind, finC, eval]
  exact execute_events _ _ _ _ _ _

/-- Every saved commit in an initially empty call chain has its actual stage and address. -/
theorem chain_saved_exact (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (k : Nat) (y : Yc) (t : Tree) (l : Leaf) (v : State)
    (p q : Bool) (o : State × List Bytes)
    (mem : SEvent.commit t l v p q o ∈ (eval K (chain D tape x h k y [])).2.privateRun.events) :
    ∃ s ∈ RoundSalt27.stages (step D tape h) K k y, ∃ u < 262144,
      l = stageLeaf D tape h h.replies.length s.y s.challenge s.root s.log u ∧
      t = AspisRR.RoundSalt8.famT (s.y.s % 3) ∧
      l.address = addrC D tape h h.replies.length s.y s.challenge u := by
  rw [chain_events] at mem
  exact RoundSalt26.stage_list_exact D tape h h.replies.length _ t l v p q o (by simpa using mem)

#print axioms chain_events
#print axioms chain_saved_exact
end AspisRR.RoundSalt28
end
