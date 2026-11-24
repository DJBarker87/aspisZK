import AspisRRSalt43Received
import AspisRRSalt41StageReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt44
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt35 AspisRR.RoundSalt39 AspisRR.RoundSalt41

/-- Whenever every generalized event has a default projection, projection
    retains exactly the consumer's chronological read sequence. -/
theorem projected_reads (x : Public) (es : List TreeEvent)
    (projectable : ∀ e ∈ es, ∃ old, e.toDefault = some old) :
    allReads x ((es.filterMap TreeEvent.toDefault).flatMap SEvent.erase) =
      es.flatMap TreeEvent.reads := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨old, he⟩ := projectable e (by simp)
    have tail : ∀ e ∈ es, ∃ old, e.toDefault = some old := by
      intro e mem
      exact projectable e (by simp [mem])
    simp only [List.filterMap_cons, he, List.flatMap_cons, List.flatMap_append,
      show ∀ a b, allReads x (a ++ b) = allReads x a ++ allReads x b from
        fun a b => by simp only [allReads, List.flatMap_append], ih tail, ← default_reads x e old he]

/-- This bridge transfers the actual stage-read invariant to a structured
    consumer run whose events are precisely that stage's projections. -/
theorem projected_stage_consistent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) (r : SRun)
    (projectable : ∀ e ∈ treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off,
      ∃ old, e.toDefault = some old)
    (events : r.events = (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off).filterMap TreeEvent.toDefault) :
    ∀ av ∈ allReads x r.erase.events, av.2 = K av.1 := by
  change ∀ av ∈ allReads x (r.events.flatMap SEvent.erase), av.2 = K av.1
  rw [events, projected_reads x _ projectable]
  exact stage_reads_consistent D tape h m y c id root K n i off

#print axioms projected_reads
#print axioms projected_stage_consistent
end AspisRR.RoundSalt44
end
