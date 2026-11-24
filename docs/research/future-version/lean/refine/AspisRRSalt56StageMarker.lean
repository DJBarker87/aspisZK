import AspisRRSalt56Unique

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

/-- Every completion marker in this stage has a valid indexed root when the
    advertised and computed roots agree. -/
theorem stage_all_markers_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (root_eq : value nodeC (stageLeaf D tape h m y c id root K) K n 0 = root)
    (done : Nat) (id' : CommitmentId) (t : Tree) (n' event : Nat) (root' : State)
    (hit : (stageRun D tape h m y c id root K n).eventAt done =
      some (.treeBuilt id' t n' event root')) :
    ∃ b : Round50.TreeBuild n', b.event = event ∧ b.root = root' ∧
      valid nodeC x start (stageRun D tape h m y c id root K n) id' t root' 0 b ∧
      event < done := by
  have unique := completed_marker_unique nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h m y c id root K) K n done id' t n' event root' hit
  obtain ⟨hd, hi, ht, hn, he, hr⟩ := unique
  subst done
  subst id'
  subst t
  subst n'
  subst event
  subst root'
  rw [root_eq]
  obtain ⟨b, be, br, bv, blt, _⟩ :=
    RoundSalt55.stage_marker_witness D tape h start m y c id root K n x agree root_eq
  exact ⟨b, be, br, bv, be ▸ blt⟩

#print axioms stage_all_markers_valid
end AspisRR.RoundSalt56
end
