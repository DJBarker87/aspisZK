import AspisRRSalt46Stage
import AspisRRSalt40Build

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt47
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt9 AspisRR.RoundSalt34 AspisRR.RoundSalt35
open AspisRR.RoundSalt46
open AspisRR.Round89 (cellCount)

/-- Indexed candidate using the same address function as its stage program. -/
def build (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State) :
    (n : Nat) → Nat → Nat → Round50.TreeBuild n
  | 0, i, off => .leaf off (leaf i)
  | n+1, i, off => .node (off + cellCount n + cellCount n)
      (build node leaf K n (2*i) off)
      (build node leaf K n (2*i+1) (off+cellCount n))
      (value node leaf K (n+1) i)

theorem build_old (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State)
    (n i off : Nat) : build (nodeAddrT tag) leaf K n i off =
      RoundSalt40.stageBuild tag leaf K n i off := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [build, RoundSalt40.stageBuild, ih, old_value]

theorem build_event (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (n i off : Nat) : (build node leaf K n i off).event = off + cellCount n - 1 := by
  cases n with
  | zero => simp [build, Round50.TreeBuild.event, cellCount]
  | succ n =>
    have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    simp only [build, Round50.TreeBuild.event, cellCount]
    omega

theorem build_root (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (labels : ∀ i, (leaf i).label = K (leaf i).address)
    (n i off : Nat) : (build node leaf K n i off).root = value node leaf K n i := by
  cases n with
  | zero => simpa [build, Round50.TreeBuild.root, RoundSalt46.value] using labels i
  | succ n => rfl

#print axioms build_old
#print axioms build_event
#print axioms build_root
end AspisRR.RoundSalt47
end
