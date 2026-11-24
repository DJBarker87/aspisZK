import AspisRRSalt55Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt56
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- The recursive tree event block contains no completion marker. -/
theorem events_no_marker (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat)
    (id' : CommitmentId) (family' : Tree) (n' j : Nat) (root : State) :
    SEvent.treeBuilt id' family' n' j root ∉ events node family id leaf K n i off := by
  induction n generalizing i off with
  | zero => simp [events]
  | succ n ih =>
    simp only [events, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨ih _ _, ih _ _⟩, by simp⟩

#print axioms events_no_marker
end AspisRR.RoundSalt56
end
