import AspisRRSalt39StageLeaf
import AspisRR50TreeCoverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt40
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt34 AspisRR.RoundSalt35 AspisRR.RoundSalt39
open AspisRR.Round89 (cellCount)

/-- Consumer tree with absolute event references for a generalized stage. -/
def stageBuild (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State) :
    (n : Nat) → Nat → Nat → Round50.TreeBuild n
  | 0, i, off => .leaf off (leaf i)
  | n+1, i, off => .node (off + cellCount n + cellCount n)
      (stageBuild tag leaf K n (2*i) off)
      (stageBuild tag leaf K n (2*i+1) (off+cellCount n))
      (treeValue tag leaf K (n+1) i)

theorem stageBuild_event (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State)
    (n i off : Nat) : (stageBuild tag leaf K n i off).event = off + cellCount n - 1 := by
  cases n with
  | zero => simp [stageBuild, Round50.TreeBuild.event, cellCount]
  | succ n =>
    have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    simp only [stageBuild, Round50.TreeBuild.event, cellCount]
    omega

theorem stageBuild_root (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State)
    (labels : ∀ i, (leaf i).label = K (leaf i).address)
    (n i off : Nat) : (stageBuild tag leaf K n i off).root = treeValue tag leaf K n i := by
  cases n with
  | zero => simpa [stageBuild, Round50.TreeBuild.root, treeValue] using labels i
  | succ n => rfl

#print axioms stageBuild_event
#print axioms stageBuild_root
end AspisRR.RoundSalt40
end
